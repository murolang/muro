defmodule Muro.SynthSwimmerGpuTest do
  @moduledoc """
  Runs the synthesized WGSL policy and phase kernels (`batchSynthPolicy.wgsl`,
  `batchNextPhase.wgsl`) emitted from `examples/rl_swimmer_synth_policy.muro`
  together with the 17 SoA Swimmer RFT physics kernels on a live wgpu adapter.

  Verifies bit-for-bit agreement with both the exact Q11 CPU reference and the
  Muro-emitted Elixir step across 4096 parallel environments for 1000 steps
  (4,096,000 environment-steps), checks that every lane stays inside `safe-box`
  and exceeds the formally proved horizon lower bound, and measures batched GPU
  rollout throughput. Skips cleanly when no GPU adapter is present.
  """

  use ExUnit.Case, async: false

  alias Muro.Synth.Numeric.{Cegar, Features, GpuEval, Host}

  @moduletag :gpu
  @moduletag timeout: 1_200_000

  @env_path "examples/rl_swimmer_numeric.muro"
  @policy_path "examples/rl_swimmer_synth_policy.muro"

  test "synthesized Swimmer WGSL kernels run 4096-lane 1000-step rollout bit-exact on GPU" do
    dir =
      Path.join(System.tmp_dir!(), "muro_synth_swimmer_gpu_#{System.unique_integer([:positive])}")

    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)

    assert {:ok, _} = Muro.emit_wgsl(@policy_path, out: dir)
    File.mkdir_p!(Path.join(dir, "src/bin"))
    File.write!(Path.join(dir, "src/bin/gpu_swimmer_rollout.rs"), runner())

    target = Path.join(Muro.TestTmp.shared_dir(), "muro_gpu_target")
    File.mkdir_p!(target)
    env = System.get_env() |> Map.put("CARGO_TARGET_DIR", target) |> Map.to_list()

    case System.cmd("cargo", ["clippy", "--version"], cd: dir, stderr_to_stdout: true, env: env) do
      {_, 0} ->
        {clippy_out, clippy_status} =
          System.cmd(
            "cargo",
            ["clippy", "--all-targets", "--", "-D", "warnings"],
            cd: dir,
            stderr_to_stdout: true,
            env: env
          )

        assert clippy_status == 0, clippy_out

      _ ->
        :ok
    end

    {out, status} =
      System.cmd(
        "cargo",
        ["run", "--quiet", "--release", "--bin", "gpu_swimmer_rollout"],
        cd: dir,
        stderr_to_stdout: true,
        env: env
      )

    if status == 2 or String.contains?(out, "skipped: no adapter") do
      IO.puts(:stderr, "skipped: no adapter found")
    else
      assert status == 0, out

      for line <- String.split(out, "\n", trim: true) do
        IO.puts(line)
      end

      assert out =~ "SWIMMER_SYNTH_WRAPPER_OK"
      assert out =~ "SWIMMER_ROLLOUT_4096_BITEXACT_OK"
      assert out =~ "SWIMMER_SAFE_LANES=4096/4096"
      assert out =~ "SWIMMER_BOUND_LANES=4096/4096"
      assert out =~ "SWIMMER_THROUGHPUT_ENV_STEPS_PER_SEC="

      # Cross-check lane 0 (origin start) against Muro's own emitted Elixir module.
      assert {:ok, ex_src} = Muro.emit_file(@policy_path, SynthSwimmerGpuElixirRef)
      compiled = Code.compile_string(ex_src)
      {mod, _} = Enum.find(compiled, fn {m, _} -> m == SynthSwimmerGpuElixirRef end)

      {ex_final, ex_phi, ex_ret} =
        Enum.reduce(1..1000, {mod.initU32State(), 0, 0}, fn _, {st, phi, acc} ->
          act = mod.synthPolicyU32(phi)
          r = mod.stepRewardU32(st, act)
          st2 = mod.stepStateU32(st, act)
          {st2, mod.nextPhaseU32(phi), acc + r}
        end)

      {:u32State, ex_x, ex_y, ex_tb, ex_q1, ex_q2, ex_dq1, ex_dq2, ex_step} = ex_final

      expected_lane0 =
        "SWIMMER_ORIGIN_LANE0=x:#{ex_x},y:#{ex_y},tb:#{ex_tb},q1:#{ex_q1},q2:#{ex_q2},dq1:#{ex_dq1},dq2:#{ex_dq2},step:#{ex_step},phi:#{ex_phi},ret:#{ex_ret}"

      assert out =~ expected_lane0
    end
  end

  test "GpuEval all-Muro-emitted WGSL evaluator matches exact CPU rollout bit-for-bit on Swimmer" do
    assert {:ok, host} = Host.open(@env_path)

    case GpuEval.open(host) do
      :unavailable ->
        IO.puts(:stderr, "skipped: no adapter found")

      {:ok, gpu} ->
        assert length(gpu.env_kernels) == 14
        assert length(gpu.eval_kernels) == 8

        center = Enum.map(host.init_box, fn {lo, hi} -> div(lo + hi, 2) end)
        pol_zero = {:action, "(mkAct tZero tZero)"}
        pol_push = {:action, "(mkAct tPos tPos)"}

        edge_jobs = [
          {pol_zero, center, 0},
          {pol_zero, center, 1},
          {pol_zero, center, 100},
          # Out-of-bounds initial q1 (dim 0) and thBar (dim 4).
          {pol_zero, [1_040_000, 1_048_576, 1_048_576, 1_048_576, 1_048_576], 10},
          {pol_zero, [1_048_576, 1_048_576, 1_048_576, 1_048_576, 1_049_000], 10},
          # Mid-rollout safe-box exit from safe-corner-exit-witness under (mkAct tPos tPos).
          {pol_push, [1_044_480, 1_052_672, 1_020_576, 1_076_576, 1_048_371], 50}
        ]

        osc_jobs =
          for off <- [0, 6, 12, 18],
              off2 <- [0, 6, 12, 18],
              per <- [12, 30] do
            pol =
              {:factored, "mkAct",
               [
                 {:branch, {:feat, Features.osc(off, div(per, 2), per)}, {:action, "tNeg"},
                  {:action, "tPos"}},
                 {:branch, {:feat, Features.osc(off2, div(per, 2), per)}, {:action, "tNeg"},
                  {:action, "tPos"}}
               ], per}

            {pol, center, 160}
          end

        jobs = edge_jobs ++ osc_jobs
        assert {:ok, gpu_res} = GpuEval.eval_graded_batch(gpu, jobs)

        cpu_res =
          Enum.map(jobs, fn {pol, c, steps} ->
            case Cegar.simulate_graded(host, pol, c, steps, 0) do
              {:ok, tot, tr, tn} -> {:ok, tot, tr, tn}
              {:fail_safe, s, _} -> {:fail_safe, s}
              {:fail_rate, tr, tn, _} -> {:fail_rate, tr, tn}
            end
          end)

        assert gpu_res == cpu_res
        assert Enum.at(gpu_res, 3) == {:fail_safe, 0}
        assert Enum.at(gpu_res, 4) == {:fail_safe, 0}
        assert {:fail_safe, fail_step} = Enum.at(gpu_res, 5)
        assert fail_step > 0
    end
  end

  test "GpuEval generalizes to a 2D GPU book and widens reward sums past 2^32 without wrapping" do
    dir =
      Path.join(
        System.tmp_dir!(),
        "muro_synth_gpu_eval_2d_#{System.unique_integer([:positive])}"
      )

    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)

    book_path = Path.join(dir, "wide_2d.muro")
    File.write!(book_path, Muro.Test.GpuEvalFixture.wide_2d_book())
    assert Muro.check_file(book_path) == :ok
    assert {:ok, host} = Host.open(book_path)

    case GpuEval.open(host) do
      :unavailable ->
        IO.puts(:stderr, "skipped: no adapter found")

      {:ok, gpu} ->
        assert gpu.plan.num_dims == 2

        pol_a = {:action, "actA"}
        pol_b = {:action, "actB"}

        pol_alt =
          {:periodic,
           {:branch, {:feat, Features.osc(0, 1, 4)}, {:action, "actB"}, {:action, "actA"}}, 4}

        jobs = [
          # 8 steps alternating (actB, actA, actA, actA): 4.5e9/4 steps -> 9_000_000_000 total (> 2^32)
          {pol_alt, [100, 100], 8},
          # 20 steps of actA (period 1, tail_len = 5): tail_rew = 5_000_000_000 (> 2^32), fail_rate (< 1.1e9/step)
          {pol_a, [100, 100], 20},
          # actB exits safe-box on dim 1 at step 5 (100 -> 105 -> 110 -> 115 -> 120 -> 125)
          {pol_b, [100, 100], 10},
          # Initial out-of-bounds on dim 0 and dim 1
          {pol_a, [79, 100], 5},
          {pol_a, [100, 121], 5}
        ]

        assert {:ok, gpu_res} = GpuEval.eval_graded_batch(gpu, jobs)

        cpu_res =
          Enum.map(jobs, fn {pol, c, steps} ->
            case Cegar.simulate_graded(host, pol, c, steps, 0) do
              {:ok, tot, tr, tn} -> {:ok, tot, tr, tn}
              {:fail_safe, s, _} -> {:fail_safe, s}
              {:fail_rate, tr, tn, _} -> {:fail_rate, tr, tn}
            end
          end)

        assert gpu_res == cpu_res

        assert [
                 {:ok, tot0, tail0, 8},
                 {:fail_rate, tail1, 5},
                 {:fail_safe, 5},
                 {:fail_safe, 0},
                 {:fail_safe, 0}
               ] = gpu_res

        assert tot0 == 9_000_000_000
        assert tail0 == 9_000_000_000
        assert tail1 == 5_000_000_000
        assert tot0 > 0xFFFF_FFFF
        assert tail0 > 0xFFFF_FFFF
        assert tail1 > 0xFFFF_FFFF
    end
  end

  test "GPU-batched Swimmer synthesis reproduces examples/rl_swimmer_synth_policy.muro through all-Muro WGSL" do
    assert {:ok, host} = Host.open(@env_path)

    case GpuEval.open(host) do
      :unavailable ->
        IO.puts(:stderr, "skipped: no adapter found")

      {:ok, _gpu} ->
        dir =
          Path.join(
            System.tmp_dir!(),
            "muro_synth_swimmer_gpu_synth_#{System.unique_integer([:positive])}"
          )

        File.mkdir_p!(dir)
        on_exit(fn -> File.rm_rf!(dir) end)

        out = Path.join(dir, "rl_swimmer_synth_policy.muro")

        assert {:exit, 0, "", lines} =
                 Muro.CLI.Synth.run([@env_path, "--on", "numeric", "--out", out], gpu: true)

        report_text = Enum.join(lines, "\n")
        assert report_text =~ "batched GPU search:"

        assert report_text =~
                 "all-Muro WGSL via Muro.Emit.Wgsl.write/3: 14 env + 8 rollout kernels"

        assert report_text =~ "8181 lanes in 2 batches"

        strip = fn text ->
          text
          |> String.split("\n")
          |> Enum.reject(fn line ->
            line == "-- Regenerate with:" or
              line == "--" or
              String.starts_with?(line, "--   mix muro.synth ") or
              String.starts_with?(line, "import \"")
          end)
          |> Enum.join("\n")
        end

        assert strip.(File.read!(out)) == strip.(File.read!(@policy_path))
    end
  end

  defp runner do
    """
    use std::time::Instant;

    const SCALE: u32 = 2048;
    const BIAS: u32 = 1_048_576;
    const TAU: u32 = 82;
    const D_COEF: u32 = 256;
    const K_COEF: u32 = 6144;
    const Q_KEEP: u32 = 1802;
    const G_COEF: u32 = 10240;
    const C_TH: u32 = 531;
    const C_VP1: u32 = 303;
    const C_VP2: u32 = 152;
    const C_VN: u32 = 341;
    const INV_6: u32 = 341;
    const R_SHIFT: u32 = 983_040;
    const R_OFFSET: u64 = 65_536;
    const CERT_RATE_NUM: u64 = 65_876;
    const CERT_PHI_MAX: u64 = 29_436;
    const HORIZON: u32 = 1000;
    const PERIOD: u32 = 30;

    fn encode(v: i32) -> u32 {
        (BIAS as i32 + v) as u32
    }

    fn fp_abs(u: u32) -> u32 {
        BIAS.abs_diff(u)
    }

    fn fp_add(a: u32, b: u32) -> u32 {
        a.wrapping_add(b).wrapping_sub(BIAS)
    }

    fn fp_sub(a: u32, b: u32) -> u32 {
        a.wrapping_add(BIAS).wrapping_sub(b)
    }

    fn fp_mul_pos(a: u32, pm: u32) -> u32 {
        if a < BIAS {
            BIAS.wrapping_sub(((BIAS.wrapping_sub(a)).wrapping_mul(pm)) >> 11)
        } else {
            BIAS.wrapping_add(((a.wrapping_sub(BIAS)).wrapping_mul(pm)) >> 11)
        }
    }

    fn fp_mul_signed(a: u32, b: u32) -> u32 {
        let ma = fp_abs(a);
        let mb = fp_abs(b);
        let mag = ma.wrapping_mul(mb) >> 11;
        if (a < BIAS) == (b < BIAS) {
            BIAS.wrapping_add(mag)
        } else {
            BIAS.wrapping_sub(mag)
        }
    }

    fn sin_mag(m: u32) -> u32 {
        let m2 = m.wrapping_mul(m) >> 11;
        let m3 = m2.wrapping_mul(m) >> 11;
        m.wrapping_sub(m3.wrapping_mul(INV_6) >> 11)
    }

    fn sin_u32(th: u32) -> u32 {
        if th < BIAS {
            BIAS.wrapping_sub(sin_mag(BIAS.wrapping_sub(th)))
        } else {
            BIAS.wrapping_add(sin_mag(th.wrapping_sub(BIAS)))
        }
    }

    fn cos_u32(th: u32) -> u32 {
        let a = fp_abs(th);
        let a2 = a.wrapping_mul(a) >> 11;
        BIAS.wrapping_add(SCALE.wrapping_sub(a2 >> 1))
    }

    fn torque_impulse(tc: u32) -> u32 {
        if tc == 0 {
            BIAS.wrapping_sub(G_COEF)
        } else if tc == 2 {
            BIAS.wrapping_add(G_COEF)
        } else {
            BIAS
        }
    }

    fn torque_cost(tc: u32) -> u32 {
        if tc == 1 { 0 } else { 1 }
    }

    fn osc_u32(phi: u32, off: u32, wid: u32, per: u32) -> bool {
        let s = phi + off;
        let r = if s < per { s } else { s - per };
        r < wid
    }

    fn synth_policy_ref(phi: u32) -> u32 {
        let u1 = if osc_u32(phi, 12, 15, PERIOD) { 0 } else { 2 };
        let u2 = if osc_u32(phi, 6, 15, PERIOD) { 0 } else { 2 };
        (u1 << 2) | u2
    }

    fn next_phase_ref(phi: u32) -> u32 {
        if phi + 1 < PERIOD { phi + 1 } else { 0 }
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct CpuState {
        x: u32,
        y: u32,
        tb: u32,
        q1: u32,
        q2: u32,
        dq1: u32,
        dq2: u32,
        step: u32,
        phi: u32,
    }

    fn ref_step(s: CpuState) -> (CpuState, u32) {
        let act = synth_policy_ref(s.phi);
        let dr1 = fp_add(fp_mul_pos(s.dq1, D_COEF), torque_impulse(act >> 2));
        let dr2 = fp_add(fp_mul_pos(s.dq2, D_COEF), torque_impulse(act & 3));
        let ndq1 = fp_sub(dr1, fp_mul_pos(s.q1, K_COEF));
        let ndq2 = fp_sub(dr2, fp_mul_pos(s.q2, K_COEF));
        let nq1 = fp_add(fp_mul_pos(s.q1, Q_KEEP), fp_mul_pos(dr1, TAU));
        let nq2 = fp_add(fp_mul_pos(s.q2, Q_KEEP), fp_mul_pos(dr2, TAU));

        let qdiff = fp_sub(s.q1, s.q2);
        let th = fp_add(s.tb, fp_mul_pos(qdiff, C_TH));
        let c = cos_u32(th);
        let sn = sin_u32(th);

        let p11 = fp_mul_signed(s.q1, ndq1);
        let p22 = fp_mul_signed(s.q2, ndq2);
        let p12 = fp_mul_signed(s.q1, ndq2);
        let p21 = fp_mul_signed(s.q2, ndq1);
        let vpd = fp_mul_pos(fp_sub(p11, p22), C_VP1);
        let vpc = fp_mul_pos(fp_sub(p12, p21), C_VP2);
        let vpar = fp_add(vpd, vpc);
        let vperp = fp_mul_pos(fp_add(ndq1, ndq2), C_VN);

        let vx = fp_sub(fp_mul_signed(vpar, c), fp_mul_signed(vperp, sn));
        let vy = fp_add(fp_mul_signed(vpar, sn), fp_mul_signed(vperp, c));
        let nx = fp_add(s.x, vx);
        let ny = fp_add(s.y, vy);
        let cost = torque_cost(act >> 2) + torque_cost(act & 3);
        let rew = vx.wrapping_sub(R_SHIFT.wrapping_add(cost));

        (
            CpuState {
                x: nx,
                y: ny,
                tb: s.tb,
                q1: nq1,
                q2: nq2,
                dq1: ndq1,
                dq2: ndq2,
                step: s.step + 1,
                phi: next_phase_ref(s.phi),
            },
            rew,
        )
    }

    fn le_words(words: &[u32]) -> Vec<u8> {
        let mut out = Vec::with_capacity(words.len() * 4);
        for w in words {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out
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

    fn make_bgl(device: &wgpu::Device, label: &str, inputs: usize) -> wgpu::BindGroupLayout {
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
        for i in 0..inputs {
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
            binding: (inputs + 1) as u32,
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

    fn bg1(
        device: &wgpu::Device,
        bgl: &wgpu::BindGroupLayout,
        uniform: &wgpu::Buffer,
        in0: &wgpu::Buffer,
        out: &wgpu::Buffer,
    ) -> wgpu::BindGroup {
        device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: None,
            layout: bgl,
            entries: &[
                wgpu::BindGroupEntry { binding: 0, resource: uniform.as_entire_binding() },
                wgpu::BindGroupEntry { binding: 1, resource: in0.as_entire_binding() },
                wgpu::BindGroupEntry { binding: 2, resource: out.as_entire_binding() },
            ],
        })
    }

    fn bg2(
        device: &wgpu::Device,
        bgl: &wgpu::BindGroupLayout,
        uniform: &wgpu::Buffer,
        in0: &wgpu::Buffer,
        in1: &wgpu::Buffer,
        out: &wgpu::Buffer,
    ) -> wgpu::BindGroup {
        device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: None,
            layout: bgl,
            entries: &[
                wgpu::BindGroupEntry { binding: 0, resource: uniform.as_entire_binding() },
                wgpu::BindGroupEntry { binding: 1, resource: in0.as_entire_binding() },
                wgpu::BindGroupEntry { binding: 2, resource: in1.as_entire_binding() },
                wgpu::BindGroupEntry { binding: 3, resource: out.as_entire_binding() },
            ],
        })
    }

    fn run_step_bgs(
        encoder: &mut wgpu::CommandEncoder,
        pipes: &[&wgpu::ComputePipeline],
        bgs: &[wgpu::BindGroup],
        groups: u32,
    ) {
        let mut pass = encoder.begin_compute_pass(&wgpu::ComputePassDescriptor::default());
        for (pipe, bg) in pipes.iter().zip(bgs.iter()) {
            pass.set_pipeline(pipe);
            pass.set_bind_group(0, bg, &[]);
            pass.dispatch_workgroups(groups, 1, 1);
        }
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
        let words: Vec<u32> = view
            .chunks_exact(4)
            .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
            .collect();
        drop(view);
        staging.unmap();
        words
    }

    fn open_persistent() -> Option<(wgpu::AdapterInfo, wgpu::Device, wgpu::Queue)> {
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

    struct StateBufs {
        x: wgpu::Buffer,
        y: wgpu::Buffer,
        q1: wgpu::Buffer,
        q2: wgpu::Buffer,
        dq1: wgpu::Buffer,
        dq2: wgpu::Buffer,
        step: wgpu::Buffer,
        phi: wgpu::Buffer,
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
        v3: wgpu::Buffer,
        v4: wgpu::Buffer,
        vy: wgpu::Buffer,
        reward: wgpu::Buffer,
    }

    #[allow(clippy::too_many_arguments)]
    fn build_step_bgs(
        device: &wgpu::Device,
        bgl1: &wgpu::BindGroupLayout,
        bgl2: &wgpu::BindGroupLayout,
        uniform: &wgpu::Buffer,
        tb: &wgpu::Buffer,
        cur: &StateBufs,
        nxt: &StateBufs,
        sc: &ScratchBufs,
    ) -> Vec<wgpu::BindGroup> {
        vec![
            bg1(device, bgl1, uniform, &cur.phi, &sc.acts),
            bg1(device, bgl1, uniform, &cur.phi, &nxt.phi),
            bg2(device, bgl2, uniform, &cur.dq1, &sc.acts, &sc.dr1),
            bg2(device, bgl2, uniform, &cur.dq2, &sc.acts, &sc.dr2),
            bg2(device, bgl2, uniform, &sc.dr1, &cur.q1, &nxt.dq1),
            bg2(device, bgl2, uniform, &sc.dr2, &cur.q2, &nxt.dq2),
            bg2(device, bgl2, uniform, &cur.q1, &sc.dr1, &nxt.q1),
            bg2(device, bgl2, uniform, &cur.q2, &sc.dr2, &nxt.q2),
            bg2(device, bgl2, uniform, &cur.q1, &cur.q2, &sc.qdiff),
            bg2(device, bgl2, uniform, tb, &sc.qdiff, &sc.th),
            bg1(device, bgl1, uniform, &sc.th, &sc.cos),
            bg1(device, bgl1, uniform, &sc.th, &sc.sin),
            bg2(device, bgl2, uniform, &cur.q1, &nxt.dq1, &sc.p11),
            bg2(device, bgl2, uniform, &cur.q2, &nxt.dq2, &sc.p22),
            bg2(device, bgl2, uniform, &cur.q1, &nxt.dq2, &sc.p12),
            bg2(device, bgl2, uniform, &cur.q2, &nxt.dq1, &sc.p21),
            bg2(device, bgl2, uniform, &sc.p11, &sc.p22, &sc.vpd),
            bg2(device, bgl2, uniform, &sc.p12, &sc.p21, &sc.vpc),
            bg2(device, bgl2, uniform, &sc.vpd, &sc.vpc, &sc.vpar),
            bg2(device, bgl2, uniform, &nxt.dq1, &nxt.dq2, &sc.vperp),
            bg2(device, bgl2, uniform, &sc.vpar, &sc.cos, &sc.v1),
            bg2(device, bgl2, uniform, &sc.vperp, &sc.sin, &sc.v2),
            bg2(device, bgl2, uniform, &sc.v1, &sc.v2, &sc.vx),
            bg2(device, bgl2, uniform, &sc.vpar, &sc.sin, &sc.v3),
            bg2(device, bgl2, uniform, &sc.vperp, &sc.cos, &sc.v4),
            bg2(device, bgl2, uniform, &sc.v3, &sc.v4, &sc.vy),
            bg2(device, bgl2, uniform, &cur.x, &sc.vx, &nxt.x),
            bg2(device, bgl2, uniform, &cur.y, &sc.vy, &nxt.y),
            bg2(device, bgl2, uniform, &sc.vx, &sc.acts, &sc.reward),
            bg1(device, bgl1, uniform, &cur.step, &nxt.step),
        ]
    }

    fn main() {
        let Some(gpu) = rl_swimmer_synth_policy::Gpu::open() else {
            eprintln!("skipped: no adapter found");
            std::process::exit(2);
        };

        // 1. Verify generated Rust host wrappers for batchSynthPolicy and batchNextPhase.
        let phases: Vec<u32> = (0..PERIOD).collect();
        let acts = rl_swimmer_synth_policy::batchSynthPolicy(&gpu, &phases)
            .expect("batchSynthPolicy");
        let nphases = rl_swimmer_synth_policy::batchNextPhase(&gpu, &phases)
            .expect("batchNextPhase");
        for i in 0..(PERIOD as usize) {
            assert_eq!(acts[i], synth_policy_ref(phases[i]));
            assert_eq!(nphases[i], next_phase_ref(phases[i]));
        }
        println!("SWIMMER_SYNTH_WRAPPER_OK");

        // 2. Persistent GPU 4096-lane x 1000-step rollout across MuJoCo Swimmer-v5 init-box.
        const N: usize = 4096;
        const GROUPS: u32 = (N as u32) / 64;
        let x0 = vec![BIAS; N];
        let y0 = vec![BIAS; N];
        let mut tb0 = vec![BIAS; N];
        let mut q10 = vec![BIAS; N];
        let mut q20 = vec![BIAS; N];
        let mut dq10 = vec![BIAS; N];
        let mut dq20 = vec![BIAS; N];
        let step0 = vec![0u32; N];
        let phi0 = vec![0u32; N];

        // Lane 0 is exact origin (0, 0, 0, 0, 0).
        // Lanes 1..243 cover all remaining 3^5 - 1 corners/face-centers of [-205, 205]^5.
        // Lanes 243..4096 deterministically cover the interior of [-205, 205]^5.
        let vals3 = [0i32, -205, 205];
        for i in 0..243 {
            q10[i] = encode(vals3[i % 3]);
            q20[i] = encode(vals3[(i / 3) % 3]);
            dq10[i] = encode(vals3[(i / 9) % 3]);
            dq20[i] = encode(vals3[(i / 27) % 3]);
            tb0[i] = encode(vals3[(i / 81) % 3]);
        }
        for i in 243..N {
            let k = (i - 243) as i32;
            q10[i] = encode(-205 + ((k * 37) % 411));
            q20[i] = encode(-205 + ((k * 73) % 411));
            dq10[i] = encode(-205 + ((k * 109) % 411));
            dq20[i] = encode(-205 + ((k * 151) % 411));
            tb0[i] = encode(-205 + ((k * 193) % 411));
        }

        drop(gpu);
        let (info, device, queue) = open_persistent().expect("open persistent wgpu device");
        println!("GPU_ADAPTER={} ({:?})", info.name, info.backend);

        let bgl1 = make_bgl(&device, "bgl1", 1);
        let bgl2 = make_bgl(&device, "bgl2", 2);

        let p_policy = make_pipeline(&device, "batchSynthPolicy", include_str!("../../kernels/batchSynthPolicy.wgsl"), &bgl1);
        let p_nphase = make_pipeline(&device, "batchNextPhase", include_str!("../../kernels/batchNextPhase.wgsl"), &bgl1);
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
            &p_policy, &p_nphase, &p_dr1, &p_dr2, &p_ndq, &p_ndq, &p_nq, &p_nq,
            &p_sub, &p_th, &p_cos, &p_sin, &p_mul, &p_mul, &p_mul, &p_mul,
            &p_vpd, &p_vpc, &p_add, &p_vperp, &p_mul, &p_mul, &p_sub, &p_mul,
            &p_mul, &p_add, &p_add, &p_add, &p_rew, &p_inc,
        ];

        let uniform = device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("params"),
            size: 16,
            usage: wgpu::BufferUsages::UNIFORM | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });
        queue.write_buffer(&uniform, 0, &le_words(&[N as u32, 0, 0, 0]));

        let rw = wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC | wgpu::BufferUsages::COPY_DST;
        let mk_buf = |label: &str, init: Option<&[u32]>| -> wgpu::Buffer {
            let b = device.create_buffer(&wgpu::BufferDescriptor {
                label: Some(label),
                size: (N * 4) as u64,
                usage: rw,
                mapped_at_creation: false,
            });
            if let Some(data) = init {
                queue.write_buffer(&b, 0, &le_words(data));
            }
            b
        };

        let btb = mk_buf("tb", Some(&tb0));
        let st_a = StateBufs {
            x: mk_buf("xa", Some(&x0)),
            y: mk_buf("ya", Some(&y0)),
            q1: mk_buf("q1a", Some(&q10)),
            q2: mk_buf("q2a", Some(&q20)),
            dq1: mk_buf("dq1a", Some(&dq10)),
            dq2: mk_buf("dq2a", Some(&dq20)),
            step: mk_buf("stepa", Some(&step0)),
            phi: mk_buf("phia", Some(&phi0)),
        };
        let st_b = StateBufs {
            x: mk_buf("xb", None),
            y: mk_buf("yb", None),
            q1: mk_buf("q1b", None),
            q2: mk_buf("q2b", None),
            dq1: mk_buf("dq1b", None),
            dq2: mk_buf("dq2b", None),
            step: mk_buf("stepb", None),
            phi: mk_buf("phib", None),
        };
        let sc = ScratchBufs {
            acts: mk_buf("acts", None),
            dr1: mk_buf("dr1", None),
            dr2: mk_buf("dr2", None),
            qdiff: mk_buf("qdiff", None),
            th: mk_buf("th", None),
            cos: mk_buf("cos", None),
            sin: mk_buf("sin", None),
            p11: mk_buf("p11", None),
            p22: mk_buf("p22", None),
            p12: mk_buf("p12", None),
            p21: mk_buf("p21", None),
            vpd: mk_buf("vpd", None),
            vpc: mk_buf("vpc", None),
            vpar: mk_buf("vpar", None),
            vperp: mk_buf("vperp", None),
            v1: mk_buf("v1", None),
            v2: mk_buf("v2", None),
            vx: mk_buf("vx", None),
            v3: mk_buf("v3", None),
            v4: mk_buf("v4", None),
            vy: mk_buf("vy", None),
            reward: mk_buf("reward", None),
        };

        let bgs_even = build_step_bgs(&device, &bgl1, &bgl2, &uniform, &btb, &st_a, &st_b, &sc);
        let bgs_odd = build_step_bgs(&device, &bgl1, &bgl2, &uniform, &btb, &st_b, &st_a, &sc);

        let total_steps_u32 = (HORIZON as usize) * N;
        let brewards_log = device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("rewards_log"),
            size: (total_steps_u32 * 4) as u64,
            usage: wgpu::BufferUsages::COPY_DST | wgpu::BufferUsages::COPY_SRC,
            mapped_at_creation: false,
        });

        let lane_bytes = (N * 4) as u64;
        // Flush initial uploads before timing.
        let _ = device.poll(wgpu::PollType::Wait {
            submission_index: None,
            timeout: None,
        });

        let t0 = Instant::now();
        for chunk in 0..20u32 {
            let mut enc = device.create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
            for inner in 0..50u32 {
                let t = chunk * 50 + inner;
                let bgs = if t % 2 == 0 { &bgs_even } else { &bgs_odd };
                run_step_bgs(&mut enc, &step_pipes, bgs, GROUPS);
                let off = u64::from(t) * lane_bytes;
                enc.copy_buffer_to_buffer(&sc.reward, 0, &brewards_log, off, lane_bytes);
            }
            queue.submit(Some(enc.finish()));
            let _ = device.poll(wgpu::PollType::Wait {
                submission_index: None,
                timeout: None,
            });
        }
        let gpu_elapsed = t0.elapsed();

        // HORIZON = 1000 is even, so final state sits in st_a.
        let fx = read_buf(&device, &queue, &st_a.x, N);
        let fy = read_buf(&device, &queue, &st_a.y, N);
        let ftb = read_buf(&device, &queue, &btb, N);
        let fq1 = read_buf(&device, &queue, &st_a.q1, N);
        let fq2 = read_buf(&device, &queue, &st_a.q2, N);
        let fdq1 = read_buf(&device, &queue, &st_a.dq1, N);
        let fdq2 = read_buf(&device, &queue, &st_a.dq2, N);
        let fstep = read_buf(&device, &queue, &st_a.step, N);
        let fphi = read_buf(&device, &queue, &st_a.phi, N);
        let rewards_all = read_buf(&device, &queue, &brewards_log, total_steps_u32);

        let mut cpu_states: Vec<CpuState> = (0..N)
            .map(|i| CpuState {
                x: x0[i],
                y: y0[i],
                tb: tb0[i],
                q1: q10[i],
                q2: q20[i],
                dq1: dq10[i],
                dq2: dq20[i],
                step: step0[i],
                phi: phi0[i],
            })
            .collect();
        let mut gpu_ret = vec![0u64; N];
        let mut safe_ok = vec![true; N];

        for t in 0..(HORIZON as usize) {
            let base = t * N;
            for i in 0..N {
                let (cns, crew) = ref_step(cpu_states[i]);
                let grew = rewards_all[base + i];
                assert_eq!(grew, crew, "step {t} lane {i} reward mismatch");
                gpu_ret[i] += u64::from(grew);
                if fp_abs(cns.q1) > 4096
                    || fp_abs(cns.q2) > 4096
                    || fp_abs(cns.dq1) > 28000
                    || fp_abs(cns.dq2) > 28000
                    || fp_abs(cns.tb) > 205
                {
                    safe_ok[i] = false;
                }
                cpu_states[i] = cns;
            }
        }

        for i in 0..N {
            assert_eq!(fx[i], cpu_states[i].x, "lane {i} final x mismatch");
            assert_eq!(fy[i], cpu_states[i].y, "lane {i} final y mismatch");
            assert_eq!(ftb[i], cpu_states[i].tb, "lane {i} final tb mismatch");
            assert_eq!(fq1[i], cpu_states[i].q1, "lane {i} final q1 mismatch");
            assert_eq!(fq2[i], cpu_states[i].q2, "lane {i} final q2 mismatch");
            assert_eq!(fdq1[i], cpu_states[i].dq1, "lane {i} final dq1 mismatch");
            assert_eq!(fdq2[i], cpu_states[i].dq2, "lane {i} final dq2 mismatch");
            assert_eq!(fstep[i], cpu_states[i].step, "lane {i} final step mismatch");
            assert_eq!(fphi[i], cpu_states[i].phi, "lane {i} final phi mismatch");
        }

        let proved_lb = CERT_RATE_NUM * u64::from(HORIZON) - CERT_PHI_MAX;
        let baseline = R_OFFSET * u64::from(HORIZON);
        let safe_lanes = safe_ok.iter().filter(|&&ok| ok).count();
        let bound_lanes = gpu_ret.iter().filter(|&&r| r >= proved_lb && r > baseline).count();
        let min_x_m = fx.iter().map(|&u| (u as i64 - i64::from(BIAS)) as f64 / 51200.0).fold(f64::INFINITY, f64::min);
        let max_x_m = fx.iter().map(|&u| (u as i64 - i64::from(BIAS)) as f64 / 51200.0).fold(f64::NEG_INFINITY, f64::max);
        let min_ret = *gpu_ret.iter().min().unwrap();
        let max_ret = *gpu_ret.iter().max().unwrap();

        let secs = gpu_elapsed.as_secs_f64();
        let env_steps_per_sec = if secs > 0.0 {
            ((N as f64) * (HORIZON as f64)) / secs
        } else {
            0.0
        };

        println!(
            "SWIMMER_ORIGIN_LANE0=x:{},y:{},tb:{},q1:{},q2:{},dq1:{},dq2:{},step:{},phi:{},ret:{}",
            fx[0], fy[0], ftb[0], fq1[0], fq2[0], fdq1[0], fdq2[0], fstep[0], fphi[0], gpu_ret[0]
        );
        println!(
            "SWIMMER_ROLLOUT_4096_BITEXACT_OK gpu_elapsed_ms={} total_env_steps={}",
            gpu_elapsed.as_millis(),
            N * (HORIZON as usize)
        );
        println!("SWIMMER_THROUGHPUT_ENV_STEPS_PER_SEC={:.0}", env_steps_per_sec);
        println!("SWIMMER_SAFE_LANES={safe_lanes}/{N}");
        println!("SWIMMER_BOUND_LANES={bound_lanes}/{N} proved_lb={proved_lb} min_ret={min_ret} max_ret={max_ret}");
        println!("SWIMMER_X_METERS min={min_x_m:.3} max={max_x_m:.3}");
    }
    """
  end
end
