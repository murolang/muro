defmodule Muro.Synth.Numeric.GpuEval do
  @moduledoc false

  # Batched GPU concrete rollout evaluator for numeric synthesis
  # (`mix muro.synth --on numeric`), running candidate policies in parallel
  # (pufferlib style: one GPU lane per `(candidate, start_state)` pair)
  # directly on the environment book's Muro-emitted WGSL compute shaders via
  # `Muro.Emit.Wgsl.write/3` and `wgpu`.
  #
  # Automatically falls back to `:unavailable` (so `Cegis` uses Muro's emitted
  # Elixir module bit-for-bit identically) when the environment does not export
  # the batched SoA WGSL kernels, `cargo` is missing, `MURO_SYNTH_NO_GPU=1` is
  # set, or no GPU adapter is present.

  alias Muro.Synth.Numeric.Cegar

  @max_sched_period 64

  @swimmer_soa_kernels ~w(
    batchJointDrive1 batchJointDrive2 batchNextDq batchNextQ
    batchFpSub batchFpAdd batchFpMul batchBodyTheta batchCos batchSin
    batchVparDiag batchVparCross batchVperp batchReward batchIncStep
  )

  @type handle :: %{
          bin: String.t(),
          adapter: String.t(),
          safe_box: Cegar.box(),
          action_u32: %{required(String.t()) => non_neg_integer()},
          target_rate_num: non_neg_integer(),
          target_rate_den: pos_integer()
        }

  @doc false
  def max_sched_period, do: @max_sched_period

  @doc """
  Open a GPU-batched evaluator backed by Muro's emitted WGSL kernels for `host`.
  Returns `{:ok, handle}` or `:unavailable`.
  """
  @spec open(map(), keyword()) :: {:ok, handle()} | :unavailable
  def open(host, opts \\ []) when is_map(host) and is_list(opts) do
    enabled? =
      Keyword.get(opts, :gpu, true) and
        System.get_env("MURO_SYNTH_NO_GPU") != "1" and
        host.gpu.enabled and
        host.num_dims == 5 and
        Enum.all?(@swimmer_soa_kernels, &MapSet.member?(host.names, &1)) and
        System.find_executable("cargo") != nil

    if not enabled? do
      :unavailable
    else
      prepare_runner(host)
    end
  end

  @doc """
  Evaluate a list of `{policy_prog, start_coords, steps}` jobs in parallel on
  the GPU using the environment's Muro-emitted WGSL compute shaders.

  Returns `{:ok, results}` where each element corresponds in order to an input
  job and matches `Cegar.simulate_graded/5`:
    * `{:ok, total_rew, tail_rew, tail_n}`
    * `{:fail_safe, fail_step}`
    * `{:fail_rate, tail_rew, tail_n}`
  """
  @spec eval_graded_batch(handle(), [{Cegar.policy_prog(), [non_neg_integer()], pos_integer()}]) ::
          {:ok, [term()]} | {:error, term()}
  def eval_graded_batch(_handle, []), do: {:ok, []}

  def eval_graded_batch(handle, jobs) when is_list(jobs) do
    # Only phase-pure policies of period <= @max_sched_period run through the
    # periodic schedule lookup shader.
    if Enum.all?(jobs, fn {pol, _coords, _steps} ->
         Cegar.policy_period(pol) <= @max_sched_period and Cegar.policy_used_dims(pol) == []
       end) do
      run_gpu_batch(handle, jobs)
    else
      {:error, :unsupported_policy}
    end
  end

  defp prepare_runner(host) do
    shared = shared_tmp_dir()
    stage_dir = Path.join(shared, "muro_synth_wgsl_stage_#{System.unique_integer([:positive])}")

    try do
      File.mkdir_p!(stage_dir)

      {:ok, _paths} = Muro.Emit.Wgsl.write(host.book, "muro_synth_env", stage_dir)
      kdir = Path.join(stage_dir, "kernels")

      if Enum.all?(@swimmer_soa_kernels, &File.exists?(Path.join(kdir, &1 <> ".wgsl"))) do
        ensure_compiled_and_probed(host, shared, stage_dir, kdir)
      else
        :unavailable
      end
    after
      File.rm_rf(stage_dir)
    end
  end

  defp ensure_compiled_and_probed(host, shared, stage_dir, kdir) do
    runner_src = rust_runner_source()

    hash_ctx =
      Enum.reduce(@swimmer_soa_kernels, :crypto.hash_init(:sha256), fn name, h ->
        body = File.read!(Path.join(kdir, name <> ".wgsl"))
        :crypto.hash_update(h, name <> "\0" <> body <> "\0")
      end)
      |> :crypto.hash_update(runner_src)
      |> :crypto.hash_final()
      |> Base.encode16(case: :lower)
      |> String.slice(0, 16)

    bin_name = "muro_synth_gpu_eval_#{hash_ctx}"
    crate_dir = Path.join(shared, "muro_synth_gpu_crate_#{hash_ctx}")
    target_dir = Path.join(shared, "muro_gpu_target")
    bin_path = Path.join([target_dir, "release", bin_name])

    File.mkdir_p!(target_dir)

    built? =
      if File.exists?(bin_path) do
        true
      else
        build_runner_crate(stage_dir, crate_dir, target_dir, bin_name, runner_src)
      end

    if built? and File.exists?(bin_path) do
      case System.cmd(bin_path, ["--probe"], stderr_to_stdout: true) do
        {out, 0} ->
          adapter =
            out
            |> String.split("\n", trim: true)
            |> Enum.find_value("wgpu", fn line ->
              case String.split(line, "GPU_ADAPTER=", parts: 2) do
                [_, name] -> String.trim(name)
                _ -> nil
              end
            end)

          {:ok,
           %{
             bin: bin_path,
             adapter: adapter,
             safe_box: host.safe_box,
             action_u32: host.gpu.action_u32,
             target_rate_num: host.target_rate_num,
             target_rate_den: host.target_rate_den
           }}

        _ ->
          :unavailable
      end
    else
      :unavailable
    end
  end

  defp build_runner_crate(stage_dir, crate_dir, target_dir, bin_name, runner_src) do
    File.mkdir_p!(Path.join(crate_dir, "kernels"))
    File.mkdir_p!(Path.join(crate_dir, "src/bin"))

    File.write!(Path.join(crate_dir, "Cargo.toml"), runner_cargo_toml(bin_name))
    File.write!(Path.join(crate_dir, "src/lib.rs"), "")
    File.write!(Path.join([crate_dir, "src/bin", "#{bin_name}.rs"]), runner_src)

    for name <- @swimmer_soa_kernels do
      src = Path.join([stage_dir, "kernels", "#{name}.wgsl"])
      dst = Path.join([crate_dir, "kernels", "#{name}.wgsl"])
      File.cp!(src, dst)
    end

    env =
      System.get_env()
      |> Map.put("CARGO_TARGET_DIR", target_dir)
      |> Map.to_list()

    case System.cmd(
           "cargo",
           ["build", "--quiet", "--release", "--bin", bin_name],
           cd: crate_dir,
           stderr_to_stdout: true,
           env: env
         ) do
      {_, 0} -> true
      _ -> false
    end
  end

  defp run_gpu_batch(handle, jobs) do
    n = length(jobs)
    stride = @max_sched_period
    global_steps = jobs |> Enum.map(&elem(&1, 2)) |> Enum.max()

    # Precompute each policy's periodic u32 action schedule once (deduplicated).
    sched_cache =
      jobs
      |> Enum.map(&elem(&1, 0))
      |> Enum.uniq()
      |> Map.new(fn pol ->
        per = Cegar.policy_period(pol)

        codes =
          for phi <- 0..(per - 1) do
            act = Cegar.eval_policy_at(pol, phi, [])
            Map.fetch!(handle.action_u32, act)
          end

        padded = codes ++ List.duplicate(0, stride - per)
        bin = for w <- padded, into: <<>>, do: <<w::little-unsigned-32>>
        {pol, {per, bin}}
      end)

    tail_infos =
      Enum.map(jobs, fn {pol, _coords, steps} ->
        per = Cegar.policy_period(pol)
        tail_len = compute_tail_len(steps, per)
        tail_start = max(steps - tail_len, 0)
        tail_n = max(steps - tail_start, 1)
        {per, steps, tail_start, tail_n}
      end)

    safe_flat =
      Enum.flat_map(handle.safe_box, fn {lo, hi} -> [lo, hi] end)

    header =
      for w <- [n, stride, global_steps | safe_flat], into: <<>>, do: <<w::little-unsigned-32>>

    q1_bin = for {_, [q1, _, _, _, _], _} <- jobs, into: <<>>, do: <<q1::little-unsigned-32>>
    q2_bin = for {_, [_, q2, _, _, _], _} <- jobs, into: <<>>, do: <<q2::little-unsigned-32>>
    dq1_bin = for {_, [_, _, dq1, _, _], _} <- jobs, into: <<>>, do: <<dq1::little-unsigned-32>>
    dq2_bin = for {_, [_, _, _, dq2, _], _} <- jobs, into: <<>>, do: <<dq2::little-unsigned-32>>
    tb_bin = for {_, [_, _, _, _, tb], _} <- jobs, into: <<>>, do: <<tb::little-unsigned-32>>

    meta_bin =
      for {per, steps, tail_start, _tail_n} <- tail_infos,
          into: <<>>,
          do:
            <<per::little-unsigned-32, steps::little-unsigned-32, tail_start::little-unsigned-32,
              0::little-unsigned-32>>

    sched_bin =
      for {pol, _, _} <- jobs, into: <<>> do
        {_per, bin} = Map.fetch!(sched_cache, pol)
        bin
      end

    tmp_base = Path.join(System.tmp_dir!(), "muro_gpu_eval_#{System.unique_integer([:positive])}")
    in_path = tmp_base <> ".in"
    out_path = tmp_base <> ".out"

    try do
      File.write!(in_path, [
        header,
        q1_bin,
        q2_bin,
        dq1_bin,
        dq2_bin,
        tb_bin,
        meta_bin,
        sched_bin
      ])

      case System.cmd(handle.bin, [in_path, out_path], stderr_to_stdout: true) do
        {_, 0} ->
          raw = File.read!(out_path)
          parse_gpu_results(raw, tail_infos, handle.target_rate_num, handle.target_rate_den)

        {err_out, code} ->
          {:error, {:gpu_exit, code, err_out}}
      end
    after
      File.rm(in_path)
      File.rm(out_path)
    end
  end

  defp parse_gpu_results(raw, tail_infos, target_num, target_den) do
    expected_bytes = length(tail_infos) * 16

    if byte_size(raw) != expected_bytes do
      {:error, {:bad_output_size, byte_size(raw), expected_bytes}}
    else
      results =
        decode_stats(raw, tail_infos, target_num, target_den, [])
        |> Enum.reverse()

      {:ok, results}
    end
  end

  defp decode_stats(<<>>, [], _tnum, _tden, acc), do: acc

  defp decode_stats(
         <<failed::little-unsigned-32, total_rew::little-unsigned-32,
           tail_rew::little-unsigned-32, _pad::little-unsigned-32, rest::binary>>,
         [{_per, _steps, _tail_start, tail_n} | t_rest],
         tnum,
         tden,
         acc
       ) do
    res =
      cond do
        failed != 0xFFFFFFFF ->
          {:fail_safe, failed}

        tail_rew * tden < tail_n * tnum ->
          {:fail_rate, tail_rew, tail_n}

        true ->
          {:ok, total_rew, tail_rew, tail_n}
      end

    decode_stats(rest, t_rest, tnum, tden, [res | acc])
  end

  defp compute_tail_len(steps, period) do
    if steps >= 4 * period do
      periods_in_tail = max(2, div(div(steps, 4), period))
      periods_in_tail * period
    else
      if steps >= period, do: div(steps, period) * period, else: max(steps, 1)
    end
  end

  defp shared_tmp_dir do
    System.get_env("MURO_TEST_SHARED_TMP") ||
      System.get_env("TMPDIR") ||
      System.tmp_dir!()
  end

  defp runner_cargo_toml(bin_name) do
    """
    [package]
    name = "#{bin_name}"
    version = "0.0.0"
    edition = "2021"
    rust-version = "1.87"
    publish = false

    [dependencies]
    pollster = "=0.4.0"
    wgpu = "=31.0.1"
    """
  end

  defp rust_runner_source do
    """
    use std::env;
    use std::fs;
    use std::process;

    const CHUNK_LANES: usize = 4096;
    const WG_SIZE: usize = 64;
    const SAFE_SENTINEL: u32 = 0xFFFF_FFFF;

    const SHADER_SELECT_ACT: &str = r#"
    struct Params {
        n: u32,
        sched_len: u32,
        pad2: u32,
        pad3: u32,
    };
    @group(0) @binding(0) var<uniform> params: Params;
    @group(0) @binding(1) var<storage, read> cur_step: array<u32>;
    @group(0) @binding(2) var<storage, read> job_meta: array<vec4<u32>>;
    @group(0) @binding(3) var<storage, read> sched: array<u32>;
    @group(0) @binding(4) var<storage, read_write> acts: array<u32>;

    @compute @workgroup_size(64)
    fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
        let i = gid.x;
        if (i >= params.n) {
            return;
        }
        let per = max(job_meta[i].x, 1u);
        let phi = cur_step[i] % per;
        acts[i] = sched[i * params.sched_len + phi];
    }
    "#;

    const SHADER_INIT_SAFE: &str = r#"
    struct SafeParams {
        n: u32,
        pad1: u32,
        pad2: u32,
        pad3: u32,
        b0: vec4<u32>,
        b1: vec4<u32>,
        b2: vec4<u32>,
    };
    @group(0) @binding(0) var<uniform> sp: SafeParams;
    @group(0) @binding(1) var<storage, read> q1: array<u32>;
    @group(0) @binding(2) var<storage, read> q2: array<u32>;
    @group(0) @binding(3) var<storage, read> dq1: array<u32>;
    @group(0) @binding(4) var<storage, read> dq2: array<u32>;
    @group(0) @binding(5) var<storage, read> tb: array<u32>;
    @group(0) @binding(6) var<storage, read_write> stats: array<vec4<u32>>;

    @compute @workgroup_size(64)
    fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
        let i = gid.x;
        if (i >= sp.n) {
            return;
        }
        let ok =
            q1[i] >= sp.b0.x && q1[i] <= sp.b0.y &&
            q2[i] >= sp.b0.z && q2[i] <= sp.b0.w &&
            dq1[i] >= sp.b1.x && dq1[i] <= sp.b1.y &&
            dq2[i] >= sp.b1.z && dq2[i] <= sp.b1.w &&
            tb[i] >= sp.b2.x && tb[i] <= sp.b2.y;
        if (!ok) {
            stats[i] = vec4<u32>(0u, 0u, 0u, 0u);
        } else {
            stats[i] = vec4<u32>(0xFFFFFFFFu, 0u, 0u, 0u);
        }
    }
    "#;

    const SHADER_CHECK_NXT: &str = r#"
    struct SafeParams {
        n: u32,
        pad1: u32,
        pad2: u32,
        pad3: u32,
        b0: vec4<u32>,
        b1: vec4<u32>,
        b2: vec4<u32>,
    };
    @group(0) @binding(0) var<uniform> sp: SafeParams;
    @group(0) @binding(1) var<storage, read> nq1: array<u32>;
    @group(0) @binding(2) var<storage, read> nq2: array<u32>;
    @group(0) @binding(3) var<storage, read> ndq1: array<u32>;
    @group(0) @binding(4) var<storage, read> ndq2: array<u32>;
    @group(0) @binding(5) var<storage, read> cur_step: array<u32>;
    @group(0) @binding(6) var<storage, read> job_meta: array<vec4<u32>>;
    @group(0) @binding(7) var<storage, read_write> stats: array<vec4<u32>>;

    @compute @workgroup_size(64)
    fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
        let i = gid.x;
        if (i >= sp.n) {
            return;
        }
        var st = stats[i];
        let t = cur_step[i];
        if (st.x != 0xFFFFFFFFu || t >= job_meta[i].y) {
            return;
        }
        let ok =
            nq1[i] >= sp.b0.x && nq1[i] <= sp.b0.y &&
            nq2[i] >= sp.b0.z && nq2[i] <= sp.b0.w &&
            ndq1[i] >= sp.b1.x && ndq1[i] <= sp.b1.y &&
            ndq2[i] >= sp.b1.z && ndq2[i] <= sp.b1.w;
        if (!ok) {
            st.x = t + 1u;
            stats[i] = st;
        }
    }
    "#;

    const SHADER_ACCUM_REW: &str = r#"
    struct Params {
        n: u32,
        pad1: u32,
        pad2: u32,
        pad3: u32,
    };
    @group(0) @binding(0) var<uniform> params: Params;
    @group(0) @binding(1) var<storage, read> cur_step: array<u32>;
    @group(0) @binding(2) var<storage, read> job_meta: array<vec4<u32>>;
    @group(0) @binding(3) var<storage, read> reward: array<u32>;
    @group(0) @binding(4) var<storage, read_write> stats: array<vec4<u32>>;

    @compute @workgroup_size(64)
    fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
        let i = gid.x;
        if (i >= params.n) {
            return;
        }
        var st = stats[i];
        let t = cur_step[i];
        if (st.x != 0xFFFFFFFFu || t >= job_meta[i].y) {
            return;
        }
        let r = reward[i];
        st.y = st.y + r;
        if (t >= job_meta[i].z) {
            st.z = st.z + r;
        }
        stats[i] = st;
    }
    "#;

    fn le_words(words: &[u32]) -> Vec<u8> {
        let mut out = Vec::with_capacity(words.len() * 4);
        for w in words {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out
    }

    fn read_u32_slice(bytes: &[u8]) -> Vec<u32> {
        bytes
            .chunks_exact(4)
            .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
            .collect()
    }

    fn open_device() -> Option<(wgpu::AdapterInfo, wgpu::Device, wgpu::Queue)> {
        pollster::block_on(async {
            let instance = wgpu::Instance::default();
            let adapter = instance
                .request_adapter(&wgpu::RequestAdapterOptions::default())
                .await
                .ok()?;
            let info = adapter.get_info();
            let (device, queue) = adapter
                .request_device(&wgpu::DeviceDescriptor::default())
                .await
                .ok()?;
            Some((info, device, queue))
        })
    }

    fn make_bgl(device: &wgpu::Device, label: &str, ro_count: usize) -> wgpu::BindGroupLayout {
        let mut entries = vec![wgpu::BindGroupLayoutEntry {
            binding: 0,
            visibility: wgpu::ShaderStages::COMPUTE,
            ty: wgpu::BindingType::Buffer {
                ty: wgpu::BufferBindingType::Uniform,
                has_dynamic_offset: false,
                min_binding_size: None,
            },
            count: None,
        }];
        for i in 0..ro_count {
            entries.push(wgpu::BindGroupLayoutEntry {
                binding: (i + 1) as u32,
                visibility: wgpu::ShaderStages::COMPUTE,
                ty: wgpu::BindingType::Buffer {
                    ty: wgpu::BufferBindingType::Storage { read_only: true },
                    has_dynamic_offset: false,
                    min_binding_size: None,
                },
                count: None,
            });
        }
        entries.push(wgpu::BindGroupLayoutEntry {
            binding: (ro_count + 1) as u32,
            visibility: wgpu::ShaderStages::COMPUTE,
            ty: wgpu::BindingType::Buffer {
                ty: wgpu::BufferBindingType::Storage { read_only: false },
                has_dynamic_offset: false,
                min_binding_size: None,
            },
            count: None,
        });
        device.create_bind_group_layout(&wgpu::BindGroupLayoutDescriptor {
            label: Some(label),
            entries: &entries,
        })
    }

    fn make_pipeline(
        device: &wgpu::Device,
        label: &str,
        wgsl: &str,
        bgl: &wgpu::BindGroupLayout,
    ) -> wgpu::ComputePipeline {
        let layout = device.create_pipeline_layout(&wgpu::PipelineLayoutDescriptor {
            label: Some(label),
            bind_group_layouts: &[Some(bgl)],
            immediate_size: 0,
        });
        let module = device.create_shader_module(wgpu::ShaderModuleDescriptor {
            label: Some(label),
            source: wgpu::ShaderSource::Wgsl(wgsl.into()),
        });
        device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
            label: Some(label),
            layout: Some(&layout),
            module: &module,
            entry_point: Some("main"),
            compilation_options: Default::default(),
            cache: None,
        })
    }

    fn make_bg(
        device: &wgpu::Device,
        bgl: &wgpu::BindGroupLayout,
        uniform: &wgpu::Buffer,
        bufs: &[&wgpu::Buffer],
    ) -> wgpu::BindGroup {
        let mut entries = Vec::with_capacity(bufs.len() + 1);
        entries.push(wgpu::BindGroupEntry {
            binding: 0,
            resource: uniform.as_entire_binding(),
        });
        for (idx, b) in bufs.iter().enumerate() {
            entries.push(wgpu::BindGroupEntry {
                binding: (idx + 1) as u32,
                resource: b.as_entire_binding(),
            });
        }
        device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: None,
            layout: bgl,
            entries: &entries,
        })
    }

    fn read_buf(
        device: &wgpu::Device,
        queue: &wgpu::Queue,
        src: &wgpu::Buffer,
        len_u32: usize,
    ) -> Vec<u32> {
        let bytes = (len_u32 * 4) as u64;
        let staging = device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("staging"),
            size: bytes,
            usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });
        let mut enc = device.create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
        enc.copy_buffer_to_buffer(src, 0, &staging, 0, bytes);
        queue.submit(Some(enc.finish()));
        let slice = staging.slice(..);
        let (tx, rx) = std::sync::mpsc::channel();
        slice.map_async(wgpu::MapMode::Read, move |res| {
            let _ = tx.send(res);
        });
        let _ = device.poll(wgpu::PollType::Wait {
            submission_index: None,
            timeout: None,
        });
        rx.recv().expect("map recv").expect("map ok");
        let view = slice.get_mapped_range().expect("mapped range");
        let words = read_u32_slice(&view);
        drop(view);
        staging.unmap();
        words
    }

    struct StateBufs {
        q1: wgpu::Buffer,
        q2: wgpu::Buffer,
        dq1: wgpu::Buffer,
        dq2: wgpu::Buffer,
        step: wgpu::Buffer,
    }

    struct ScratchBufs {
        acts: wgpu::Buffer,
        dr1: wgpu::Buffer,
        dr2: wgpu::Buffer,
        qdiff: wgpu::Buffer,
        th: wgpu::Buffer,
        cos: wgpu::Buffer,
        sin: wgpu::Buffer,
        p11: wgpu::Buffer,
        p22: wgpu::Buffer,
        p12: wgpu::Buffer,
        p21: wgpu::Buffer,
        vpd: wgpu::Buffer,
        vpc: wgpu::Buffer,
        vpar: wgpu::Buffer,
        vperp: wgpu::Buffer,
        v1: wgpu::Buffer,
        v2: wgpu::Buffer,
        vx: wgpu::Buffer,
        reward: wgpu::Buffer,
    }

    fn main() {
        let args: Vec<String> = env::args().collect();
        if args.len() == 2 && args[1] == "--probe" {
            let Some((info, _dev, _q)) = open_device() else {
                eprintln!("skipped: no adapter found");
                process::exit(2);
            };
            println!("GPU_ADAPTER={} ({:?})", info.name, info.backend);
            return;
        }
        if args.len() != 3 {
            eprintln!("usage: {} <in.bin> <out.bin>", args[0]);
            process::exit(1);
        }

        let Some((_info, device, queue)) = open_device() else {
            eprintln!("skipped: no adapter found");
            process::exit(2);
        };

        let raw = fs::read(&args[1]).expect("read input");
        let words = read_u32_slice(&raw);
        let total_n = words[0] as usize;
        let stride = words[1] as usize;
        let global_steps = words[2] as usize;
        let safe_bounds = &words[3..13];

        let mut off = 13usize;
        let q1_all = &words[off..off + total_n];
        off += total_n;
        let q2_all = &words[off..off + total_n];
        off += total_n;
        let dq1_all = &words[off..off + total_n];
        off += total_n;
        let dq2_all = &words[off..off + total_n];
        off += total_n;
        let tb_all = &words[off..off + total_n];
        off += total_n;
        let meta_all = &words[off..off + total_n * 4];
        off += total_n * 4;
        let sched_all = &words[off..off + total_n * stride];

        let bgl1 = make_bgl(&device, "bgl1", 1);
        let bgl2 = make_bgl(&device, "bgl2", 2);
        let bgl3 = make_bgl(&device, "bgl3", 3);
        let bgl5 = make_bgl(&device, "bgl5", 5);
        let bgl6 = make_bgl(&device, "bgl6", 6);

        let p_sel = make_pipeline(&device, "selectAct", SHADER_SELECT_ACT, &bgl3);
        let p_init_safe = make_pipeline(&device, "initSafe", SHADER_INIT_SAFE, &bgl5);
        let p_check_nxt = make_pipeline(&device, "checkNxt", SHADER_CHECK_NXT, &bgl6);
        let p_accum = make_pipeline(&device, "accumRew", SHADER_ACCUM_REW, &bgl3);

        // Muro-emitted WGSL Swimmer physics kernels verbatim from Muro.Emit.Wgsl.write/3
        let p_dr1 = make_pipeline(&device, "batchJointDrive1", include_str!("../../kernels/batchJointDrive1.wgsl"), &bgl2);
        let p_dr2 = make_pipeline(&device, "batchJointDrive2", include_str!("../../kernels/batchJointDrive2.wgsl"), &bgl2);
        let p_ndq = make_pipeline(&device, "batchNextDq", include_str!("../../kernels/batchNextDq.wgsl"), &bgl2);
        let p_nq = make_pipeline(&device, "batchNextQ", include_str!("../../kernels/batchNextQ.wgsl"), &bgl2);
        let p_sub = make_pipeline(&device, "batchFpSub", include_str!("../../kernels/batchFpSub.wgsl"), &bgl2);
        let p_add = make_pipeline(&device, "batchFpAdd", include_str!("../../kernels/batchFpAdd.wgsl"), &bgl2);
        let p_mul = make_pipeline(&device, "batchFpMul", include_str!("../../kernels/batchFpMul.wgsl"), &bgl2);
        let p_th = make_pipeline(&device, "batchBodyTheta", include_str!("../../kernels/batchBodyTheta.wgsl"), &bgl2);
        let p_cos = make_pipeline(&device, "batchCos", include_str!("../../kernels/batchCos.wgsl"), &bgl1);
        let p_sin = make_pipeline(&device, "batchSin", include_str!("../../kernels/batchSin.wgsl"), &bgl1);
        let p_vpd = make_pipeline(&device, "batchVparDiag", include_str!("../../kernels/batchVparDiag.wgsl"), &bgl2);
        let p_vpc = make_pipeline(&device, "batchVparCross", include_str!("../../kernels/batchVparCross.wgsl"), &bgl2);
        let p_vperp = make_pipeline(&device, "batchVperp", include_str!("../../kernels/batchVperp.wgsl"), &bgl2);
        let p_rew = make_pipeline(&device, "batchReward", include_str!("../../kernels/batchReward.wgsl"), &bgl2);
        let p_inc = make_pipeline(&device, "batchIncStep", include_str!("../../kernels/batchIncStep.wgsl"), &bgl1);

        let step_pipes: Vec<&wgpu::ComputePipeline> = vec![
            &p_sel, &p_dr1, &p_dr2, &p_ndq, &p_ndq, &p_nq, &p_nq,
            &p_sub, &p_th, &p_cos, &p_sin, &p_mul, &p_mul, &p_mul, &p_mul,
            &p_vpd, &p_vpc, &p_add, &p_vperp, &p_mul, &p_mul, &p_sub,
            &p_rew, &p_check_nxt, &p_accum, &p_inc,
        ];

        let mut all_out: Vec<u32> = Vec::with_capacity(total_n * 4);
        let rw = wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC | wgpu::BufferUsages::COPY_DST;

        let mut base = 0usize;
        while base < total_n {
            let chunk_n = (total_n - base).min(CHUNK_LANES);
            let padded_n = ((chunk_n + WG_SIZE - 1) / WG_SIZE) * WG_SIZE;
            let groups = (padded_n / WG_SIZE) as u32;

            let pad_u32 = |src: &[u32], default_val: u32| -> Vec<u32> {
                let mut v = vec![default_val; padded_n];
                v[..chunk_n].copy_from_slice(src);
                v
            };

            let q1_c = pad_u32(&q1_all[base..base + chunk_n], 1_048_576);
            let q2_c = pad_u32(&q2_all[base..base + chunk_n], 1_048_576);
            let dq1_c = pad_u32(&dq1_all[base..base + chunk_n], 1_048_576);
            let dq2_c = pad_u32(&dq2_all[base..base + chunk_n], 1_048_576);
            let tb_c = pad_u32(&tb_all[base..base + chunk_n], 1_048_576);
            let step0 = vec![0u32; padded_n];

            let mut meta_c = vec![0u32; padded_n * 4];
            meta_c[..chunk_n * 4].copy_from_slice(&meta_all[base * 4..(base + chunk_n) * 4]);
            for i in chunk_n..padded_n {
                meta_c[i * 4] = 1;
            }

            let mut sched_c = vec![0u32; padded_n * stride];
            sched_c[..chunk_n * stride]
                .copy_from_slice(&sched_all[base * stride..(base + chunk_n) * stride]);

            let chunk_steps = (0..chunk_n)
                .map(|i| meta_c[i * 4 + 1] as usize)
                .max()
                .unwrap_or(0)
                .min(global_steps);

            let mk_buf = |label: &str, init: Option<&[u32]>, len: usize| -> wgpu::Buffer {
                let b = device.create_buffer(&wgpu::BufferDescriptor {
                    label: Some(label),
                    size: (len * 4) as u64,
                    usage: rw,
                    mapped_at_creation: false,
                });
                if let Some(data) = init {
                    queue.write_buffer(&b, 0, &le_words(data));
                }
                b
            };

            let u_muro = device.create_buffer(&wgpu::BufferDescriptor {
                label: Some("u_muro"),
                size: 16,
                usage: wgpu::BufferUsages::UNIFORM | wgpu::BufferUsages::COPY_DST,
                mapped_at_creation: false,
            });
            queue.write_buffer(&u_muro, 0, &le_words(&[padded_n as u32, stride as u32, 0, 0]));

            let u_safe = device.create_buffer(&wgpu::BufferDescriptor {
                label: Some("u_safe"),
                size: 64,
                usage: wgpu::BufferUsages::UNIFORM | wgpu::BufferUsages::COPY_DST,
                mapped_at_creation: false,
            });
            let safe_words: [u32; 16] = [
                padded_n as u32,
                0,
                0,
                0,
                safe_bounds[0],
                safe_bounds[1],
                safe_bounds[2],
                safe_bounds[3],
                safe_bounds[4],
                safe_bounds[5],
                safe_bounds[6],
                safe_bounds[7],
                safe_bounds[8],
                safe_bounds[9],
                0,
                0,
            ];
            queue.write_buffer(&u_safe, 0, &le_words(&safe_words));

            let b_tb = mk_buf("tb", Some(&tb_c), padded_n);
            let b_meta = mk_buf("meta", Some(&meta_c), padded_n * 4);
            let b_sched = mk_buf("sched", Some(&sched_c), padded_n * stride);
            let init_stats = {
                let mut v = vec![0u32; padded_n * 4];
                for i in 0..padded_n {
                    v[i * 4] = SAFE_SENTINEL;
                }
                v
            };
            let b_stats = mk_buf("stats", Some(&init_stats), padded_n * 4);

            let st_a = StateBufs {
                q1: mk_buf("q1a", Some(&q1_c), padded_n),
                q2: mk_buf("q2a", Some(&q2_c), padded_n),
                dq1: mk_buf("dq1a", Some(&dq1_c), padded_n),
                dq2: mk_buf("dq2a", Some(&dq2_c), padded_n),
                step: mk_buf("stepa", Some(&step0), padded_n),
            };
            let st_b = StateBufs {
                q1: mk_buf("q1b", None, padded_n),
                q2: mk_buf("q2b", None, padded_n),
                dq1: mk_buf("dq1b", None, padded_n),
                dq2: mk_buf("dq2b", None, padded_n),
                step: mk_buf("stepb", None, padded_n),
            };
            let sc = ScratchBufs {
                acts: mk_buf("acts", None, padded_n),
                dr1: mk_buf("dr1", None, padded_n),
                dr2: mk_buf("dr2", None, padded_n),
                qdiff: mk_buf("qdiff", None, padded_n),
                th: mk_buf("th", None, padded_n),
                cos: mk_buf("cos", None, padded_n),
                sin: mk_buf("sin", None, padded_n),
                p11: mk_buf("p11", None, padded_n),
                p22: mk_buf("p22", None, padded_n),
                p12: mk_buf("p12", None, padded_n),
                p21: mk_buf("p21", None, padded_n),
                vpd: mk_buf("vpd", None, padded_n),
                vpc: mk_buf("vpc", None, padded_n),
                vpar: mk_buf("vpar", None, padded_n),
                vperp: mk_buf("vperp", None, padded_n),
                v1: mk_buf("v1", None, padded_n),
                v2: mk_buf("v2", None, padded_n),
                vx: mk_buf("vx", None, padded_n),
                reward: mk_buf("reward", None, padded_n),
            };

            let bg_init_safe = make_bg(
                &device,
                &bgl5,
                &u_safe,
                &[&st_a.q1, &st_a.q2, &st_a.dq1, &st_a.dq2, &b_tb, &b_stats],
            );

            let build_bgs = |cur: &StateBufs, nxt: &StateBufs| -> Vec<wgpu::BindGroup> {
                vec![
                    make_bg(&device, &bgl3, &u_muro, &[&cur.step, &b_meta, &b_sched, &sc.acts]),
                    make_bg(&device, &bgl2, &u_muro, &[&cur.dq1, &sc.acts, &sc.dr1]),
                    make_bg(&device, &bgl2, &u_muro, &[&cur.dq2, &sc.acts, &sc.dr2]),
                    make_bg(&device, &bgl2, &u_muro, &[&sc.dr1, &cur.q1, &nxt.dq1]),
                    make_bg(&device, &bgl2, &u_muro, &[&sc.dr2, &cur.q2, &nxt.dq2]),
                    make_bg(&device, &bgl2, &u_muro, &[&cur.q1, &sc.dr1, &nxt.q1]),
                    make_bg(&device, &bgl2, &u_muro, &[&cur.q2, &sc.dr2, &nxt.q2]),
                    make_bg(&device, &bgl2, &u_muro, &[&cur.q1, &cur.q2, &sc.qdiff]),
                    make_bg(&device, &bgl2, &u_muro, &[&b_tb, &sc.qdiff, &sc.th]),
                    make_bg(&device, &bgl1, &u_muro, &[&sc.th, &sc.cos]),
                    make_bg(&device, &bgl1, &u_muro, &[&sc.th, &sc.sin]),
                    make_bg(&device, &bgl2, &u_muro, &[&cur.q1, &nxt.dq1, &sc.p11]),
                    make_bg(&device, &bgl2, &u_muro, &[&cur.q2, &nxt.dq2, &sc.p22]),
                    make_bg(&device, &bgl2, &u_muro, &[&cur.q1, &nxt.dq2, &sc.p12]),
                    make_bg(&device, &bgl2, &u_muro, &[&cur.q2, &nxt.dq1, &sc.p21]),
                    make_bg(&device, &bgl2, &u_muro, &[&sc.p11, &sc.p22, &sc.vpd]),
                    make_bg(&device, &bgl2, &u_muro, &[&sc.p12, &sc.p21, &sc.vpc]),
                    make_bg(&device, &bgl2, &u_muro, &[&sc.vpd, &sc.vpc, &sc.vpar]),
                    make_bg(&device, &bgl2, &u_muro, &[&nxt.dq1, &nxt.dq2, &sc.vperp]),
                    make_bg(&device, &bgl2, &u_muro, &[&sc.vpar, &sc.cos, &sc.v1]),
                    make_bg(&device, &bgl2, &u_muro, &[&sc.vperp, &sc.sin, &sc.v2]),
                    make_bg(&device, &bgl2, &u_muro, &[&sc.v1, &sc.v2, &sc.vx]),
                    make_bg(&device, &bgl2, &u_muro, &[&sc.vx, &sc.acts, &sc.reward]),
                    make_bg(
                        &device,
                        &bgl6,
                        &u_safe,
                        &[&nxt.q1, &nxt.q2, &nxt.dq1, &nxt.dq2, &cur.step, &b_meta, &b_stats],
                    ),
                    make_bg(&device, &bgl3, &u_muro, &[&cur.step, &b_meta, &sc.reward, &b_stats]),
                    make_bg(&device, &bgl1, &u_muro, &[&cur.step, &nxt.step]),
                ]
            };

            let bgs_even = build_bgs(&st_a, &st_b);
            let bgs_odd = build_bgs(&st_b, &st_a);

            // Step 0 initial safe-box check.
            {
                let mut enc = device.create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
                {
                    let mut pass = enc.begin_compute_pass(&wgpu::ComputePassDescriptor::default());
                    pass.set_pipeline(&p_init_safe);
                    pass.set_bind_group(0, &bg_init_safe, &[]);
                    pass.dispatch_workgroups(groups, 1, 1);
                }
                queue.submit(Some(enc.finish()));
            }

            let mut t = 0usize;
            while t < chunk_steps {
                let end_t = (t + 50).min(chunk_steps);
                let mut enc = device.create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
                for step_i in t..end_t {
                    let bgs = if step_i % 2 == 0 { &bgs_even } else { &bgs_odd };
                    let mut pass = enc.begin_compute_pass(&wgpu::ComputePassDescriptor::default());
                    for (pipe, bg) in step_pipes.iter().zip(bgs.iter()) {
                        pass.set_pipeline(pipe);
                        pass.set_bind_group(0, bg, &[]);
                        pass.dispatch_workgroups(groups, 1, 1);
                    }
                }
                queue.submit(Some(enc.finish()));
                let _ = device.poll(wgpu::PollType::Wait {
                    submission_index: None,
                    timeout: None,
                });
                t = end_t;
            }

            let chunk_stats = read_buf(&device, &queue, &b_stats, padded_n * 4);
            all_out.extend_from_slice(&chunk_stats[..chunk_n * 4]);
            base += chunk_n;
        }

        fs::write(&args[2], le_words(&all_out)).expect("write output");
    }
    """
  end
end
