defmodule Muro.SynthNumericGpuTest do
  @moduledoc """
  Runs the synthesized WGSL policy kernel (`batchSynthPolicy.wgsl`) emitted from
  `examples/rl_cartpole_synth_policy.muro` together with the 16 SoA CartPole
  physics/init/reward kernels on a live wgpu adapter.

  Verifies bit-for-bit agreement with the Q11 CPU reference across 4096 parallel
  environments for 500 steps (2,048,000 environment-steps) and measures batched
  GPU rollout throughput. Skips cleanly when no GPU adapter is present.
  """

  use ExUnit.Case, async: false

  @moduletag :gpu
  @moduletag timeout: 1_200_000

  @policy_path "examples/rl_cartpole_synth_policy.muro"

  test "synthesized batchSynthPolicy WGSL kernel runs 4096-lane 500-step CartPole rollout bit-exact on GPU" do
    dir =
      Path.join(System.tmp_dir!(), "muro_synth_numeric_gpu_#{System.unique_integer([:positive])}")

    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)

    assert {:ok, _} = Muro.emit_wgsl(@policy_path, out: dir)
    File.mkdir_p!(Path.join(dir, "src/bin"))
    File.write!(Path.join(dir, "src/bin/gpu_synth_rollout.rs"), runner())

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
        ["run", "--quiet", "--release", "--bin", "gpu_synth_rollout"],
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

      assert out =~ "SYNTH_POLICY_WRAPPER_OK"
      assert out =~ "SYNTH_ROLLOUT_4096_BITEXACT_OK"
      assert out =~ "GYM_4D_SURVIVED=2048/2048"
      assert out =~ "GYM_POLE_SURVIVED=2048/2048"
      assert out =~ "SYNTH_THROUGHPUT_ENV_STEPS_PER_SEC="
    end
  end

  defp runner do
    """
    use std::time::Instant;

    const SCALE: u32 = 2048;
    const BIAS: u32 = 1_048_576;
    const THREE_BIAS: u32 = 3_145_728;
    const G_FP: u32 = 20070;
    const F_FP: u32 = 20480;
    const INV_M: u32 = 1862;
    const PML: u32 = 102;
    const PML_INV_M: u32 = 93;
    const TAU: u32 = 41;
    const INV_D0: u32 = 3297;
    const C_D1: u32 = 150;
    const INV_6: u32 = 341;
    const X_TH: u32 = 4915;
    const TH_TH: u32 = 429;
    const HORIZON: u32 = 500;

    fn encode(v: i32) -> u32 {
        (BIAS as i32 + v) as u32
    }

    fn fp_abs(u: u32) -> u32 {
        BIAS.abs_diff(u)
    }

    fn fp_from_sign_mag(is_neg: bool, m: u32) -> u32 {
        if is_neg { BIAS - m } else { BIAS + m }
    }

    fn fp_add(a: u32, b: u32) -> u32 {
        a.wrapping_add(b).wrapping_sub(BIAS)
    }

    fn fp_sub(a: u32, b: u32) -> u32 {
        a.wrapping_add(BIAS).wrapping_sub(b)
    }

    fn fp_mul_pos(v: u32, k: u32) -> u32 {
        fp_from_sign_mag(v < BIAS, (fp_abs(v) * k) >> 11)
    }

    fn sin_mag(th: u32) -> u32 {
        let a = fp_abs(th);
        let a2 = (a * a) >> 11;
        let a3 = (a2 * a) >> 11;
        a - ((a3 * INV_6) >> 11)
    }

    fn cos_mag(th: u32) -> u32 {
        let a = fp_abs(th);
        let a2 = (a * a) >> 11;
        SCALE - (a2 >> 1)
    }

    fn inv_denom_mag(c: u32) -> u32 {
        let c2 = (c * c) >> 11;
        (INV_D0 * (SCALE - ((C_D1 * (SCALE - c2)) >> 11))) >> 11
    }

    fn force_u32(a: u32) -> u32 {
        match a {
            1 => BIAS + F_FP,
            0 => BIAS - F_FP,
            _ => BIAS,
        }
    }

    fn centrifugal_u32(th: u32, thd: u32) -> u32 {
        let w = fp_abs(thd);
        let w2 = (w * w) >> 11;
        let pw = (PML * w2) >> 11;
        let mag = (pw * sin_mag(th)) >> 11;
        fp_from_sign_mag(th < BIAS, mag)
    }

    fn synth_policy_ref(th: u32, thd: u32) -> u32 {
        if 2u32.wrapping_mul(th).wrapping_add(thd) < THREE_BIAS { 0 } else { 1 }
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct CpuState {
        x: u32,
        xd: u32,
        th: u32,
        thd: u32,
        step: u32,
        done: u32,
    }

    fn ref_step(s: CpuState, a: u32) -> (CpuState, u32) {
        let cent = centrifugal_u32(s.th, s.thd);
        let temp = fp_mul_pos(fp_add(force_u32(a), cent), INV_M);
        let sm = sin_mag(s.th);
        let cm = cos_mag(s.th);
        let g_sin = fp_from_sign_mag(s.th < BIAS, (G_FP * sm) >> 11);
        let tc = fp_mul_pos(temp, cm);
        let thacc = fp_mul_pos(fp_sub(g_sin, tc), inv_denom_mag(cm));
        let react = fp_mul_pos(fp_mul_pos(thacc, PML_INV_M), cm);
        let xacc = fp_sub(temp, react);

        let (dx, dxd, dth, dthd, nst) = if s.done == 0 {
            (
                fp_mul_pos(s.xd, TAU),
                fp_mul_pos(xacc, TAU),
                fp_mul_pos(s.thd, TAU),
                fp_mul_pos(thacc, TAU),
                s.step + 1,
            )
        } else {
            (BIAS, BIAS, BIAS, BIAS, s.step)
        };

        let nx = fp_add(s.x, dx);
        let nxd = fp_add(s.xd, dxd);
        let nth = fp_add(s.th, dth);
        let nthd = fp_add(s.thd, dthd);
        let failed = if fp_abs(nx) > X_TH || fp_abs(nth) > TH_TH { 1 } else { 0 };
        let ndn0 = if failed == 0 && nst < HORIZON { 0 } else { 1 };
        let ndn = if s.done == 0 { ndn0 } else { 1 };
        let rc = if s.done == 0 { 1 } else { 0 };

        (
            CpuState {
                x: nx,
                xd: nxd,
                th: nth,
                thd: nthd,
                step: nst,
                done: ndn,
            },
            rc,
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

    #[allow(clippy::too_many_arguments)]
    fn dispatch1(
        encoder: &mut wgpu::CommandEncoder,
        device: &wgpu::Device,
        bgl: &wgpu::BindGroupLayout,
        pipe: &wgpu::ComputePipeline,
        uniform: &wgpu::Buffer,
        in0: &wgpu::Buffer,
        out: &wgpu::Buffer,
        groups: u32,
    ) {
        let bg = device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: None,
            layout: bgl,
            entries: &[
                wgpu::BindGroupEntry { binding: 0, resource: uniform.as_entire_binding() },
                wgpu::BindGroupEntry { binding: 1, resource: in0.as_entire_binding() },
                wgpu::BindGroupEntry { binding: 2, resource: out.as_entire_binding() },
            ],
        });
        let mut pass = encoder.begin_compute_pass(&wgpu::ComputePassDescriptor::default());
        pass.set_pipeline(pipe);
        pass.set_bind_group(0, &bg, &[]);
        pass.dispatch_workgroups(groups, 1, 1);
    }

    #[allow(clippy::too_many_arguments)]
    fn dispatch2(
        encoder: &mut wgpu::CommandEncoder,
        device: &wgpu::Device,
        bgl: &wgpu::BindGroupLayout,
        pipe: &wgpu::ComputePipeline,
        uniform: &wgpu::Buffer,
        in0: &wgpu::Buffer,
        in1: &wgpu::Buffer,
        out: &wgpu::Buffer,
        groups: u32,
    ) {
        let bg = device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: None,
            layout: bgl,
            entries: &[
                wgpu::BindGroupEntry { binding: 0, resource: uniform.as_entire_binding() },
                wgpu::BindGroupEntry { binding: 1, resource: in0.as_entire_binding() },
                wgpu::BindGroupEntry { binding: 2, resource: in1.as_entire_binding() },
                wgpu::BindGroupEntry { binding: 3, resource: out.as_entire_binding() },
            ],
        });
        let mut pass = encoder.begin_compute_pass(&wgpu::ComputePassDescriptor::default());
        pass.set_pipeline(pipe);
        pass.set_bind_group(0, &bg, &[]);
        pass.dispatch_workgroups(groups, 1, 1);
    }

    fn read_buf(device: &wgpu::Device, queue: &wgpu::Queue, src: &wgpu::Buffer, len_u32: usize) -> Vec<u32> {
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

    fn main() {
        let Some(gpu) = rl_cartpole_synth_policy::Gpu::open() else {
            eprintln!("skipped: no adapter found");
            std::process::exit(2);
        };

        // 1. Verify generated Rust host wrapper for batchSynthPolicy.
        let test_ths = [encode(0), encode(50), encode(50), encode(-102), encode(102)];
        let test_thds = [encode(0), encode(-100), encode(-101), encode(102), encode(-102)];
        let acts = rl_cartpole_synth_policy::batchSynthPolicy(&gpu, &test_ths, &test_thds)
            .expect("batchSynthPolicy");
        for i in 0..test_ths.len() {
            assert_eq!(acts[i], synth_policy_ref(test_ths[i], test_thds[i]));
        }
        println!("SYNTH_POLICY_WRAPPER_OK");

        // 2. Persistent GPU 4096-lane x 500-step rollout using batchSynthPolicy.wgsl.
        const N: usize = 4096;
        const GROUPS: u32 = (N as u32) / 64;
        let mut x0 = vec![BIAS; N];
        let mut xd0 = vec![BIAS; N];
        let mut th0 = vec![BIAS; N];
        let mut thd0 = vec![BIAS; N];
        let step0 = vec![0u32; N];
        let done0 = vec![0u32; N];

        // Lanes 0..2048: dense Gymnasium [-102, 102]^4 reset box (all 81 3-point grid
        // corners + 1967 deterministic interior points).
        let vals3 = [-102i32, 0, 102];
        for i in 0..2048 {
            if i < 81 {
                x0[i] = encode(vals3[i % 3]);
                xd0[i] = encode(vals3[(i / 3) % 3]);
                th0[i] = encode(vals3[(i / 9) % 3]);
                thd0[i] = encode(vals3[(i / 27) % 3]);
            } else {
                let k = (i - 81) as i32;
                x0[i] = encode(-102 + ((k * 37) % 205));
                xd0[i] = encode(-102 + ((k * 73) % 205));
                th0[i] = encode(-102 + ((k * 109) % 205));
                thd0[i] = encode(-102 + ((k * 151) % 205));
            }
        }
        // Lanes 2048..4096: pole reset grid [-102, 102]^2 at varied x/xd.
        for j in 0..2048 {
            let i = 2048 + j;
            let k = j as i32;
            x0[i] = encode(-1000 + ((k * 53) % 2001));
            xd0[i] = encode(-200 + ((k * 19) % 401));
            th0[i] = encode(-102 + ((k * 29) % 205));
            thd0[i] = encode(-102 + ((k * 61) % 205));
        }

        drop(gpu);
        let (info, device, queue) = open_persistent().expect("open persistent wgpu device");
        println!("GPU_ADAPTER={} ({:?})", info.name, info.backend);

        let bgl1 = make_bgl(&device, "bgl1", 1);
        let bgl2 = make_bgl(&device, "bgl2", 2);

        let p_policy = make_pipeline(
            &device,
            "batchSynthPolicy",
            include_str!("../../kernels/batchSynthPolicy.wgsl"),
            &bgl2,
        );
        let p_cent = make_pipeline(&device, "batchCentrifugal", include_str!("../../kernels/batchCentrifugal.wgsl"), &bgl2);
        let p_temp = make_pipeline(&device, "batchTemp", include_str!("../../kernels/batchTemp.wgsl"), &bgl2);
        let p_thacc = make_pipeline(&device, "batchThetaAcc", include_str!("../../kernels/batchThetaAcc.wgsl"), &bgl2);
        let p_react = make_pipeline(&device, "batchPoleReaction", include_str!("../../kernels/batchPoleReaction.wgsl"), &bgl2);
        let p_xacc = make_pipeline(&device, "batchXAcc", include_str!("../../kernels/batchXAcc.wgsl"), &bgl2);
        let p_delta = make_pipeline(&device, "batchStepDelta", include_str!("../../kernels/batchStepDelta.wgsl"), &bgl2);
        let p_fpadd = make_pipeline(&device, "batchFpAdd", include_str!("../../kernels/batchFpAdd.wgsl"), &bgl2);
        let p_nstep = make_pipeline(&device, "batchNextStep", include_str!("../../kernels/batchNextStep.wgsl"), &bgl2);
        let p_failed = make_pipeline(&device, "batchPhysFailed", include_str!("../../kernels/batchPhysFailed.wgsl"), &bgl2);
        let p_ndone0 = make_pipeline(&device, "batchNextDone", include_str!("../../kernels/batchNextDone.wgsl"), &bgl2);
        let p_ordone = make_pipeline(&device, "batchOrDone", include_str!("../../kernels/batchOrDone.wgsl"), &bgl2);
        let p_rcodes = make_pipeline(&device, "batchRewardCodes", include_str!("../../kernels/batchRewardCodes.wgsl"), &bgl1);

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

        let mut bx = mk_buf("x", Some(&x0));
        let mut bxd = mk_buf("xd", Some(&xd0));
        let mut bth = mk_buf("th", Some(&th0));
        let mut bthd = mk_buf("thd", Some(&thd0));
        let mut bstep = mk_buf("step", Some(&step0));
        let mut bdone = mk_buf("done", Some(&done0));

        let mut bnx = mk_buf("nx", None);
        let mut bnxd = mk_buf("nxd", None);
        let mut bnth = mk_buf("nth", None);
        let mut bnthd = mk_buf("nthd", None);
        let mut bnstep = mk_buf("nstep", None);
        let mut bndone = mk_buf("ndone", None);

        let bacts = mk_buf("acts", None);
        let bcents = mk_buf("cents", None);
        let btemps = mk_buf("temps", None);
        let bthaccs = mk_buf("thaccs", None);
        let breacts = mk_buf("reacts", None);
        let bxaccs = mk_buf("xaccs", None);
        let bdxs = mk_buf("dxs", None);
        let bdxds = mk_buf("dxds", None);
        let bdths = mk_buf("dths", None);
        let bdthds = mk_buf("dthds", None);
        let bfailed = mk_buf("failed", None);
        let bndone0 = mk_buf("ndone0", None);
        let brcodes = mk_buf("rcodes", None);

        let total_steps_u32 = (HORIZON as usize) * N;
        let brcodes_log = device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("rcodes_log"),
            size: (total_steps_u32 * 4) as u64,
            usage: wgpu::BufferUsages::COPY_DST | wgpu::BufferUsages::COPY_SRC,
            mapped_at_creation: false,
        });

        let lane_bytes = (N * 4) as u64;
        let t0 = Instant::now();
        for chunk in 0..10u32 {
            let mut enc = device.create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
            for inner in 0..50u32 {
                let t = chunk * 50 + inner;
                dispatch2(&mut enc, &device, &bgl2, &p_policy, &uniform, &bth, &bthd, &bacts, GROUPS);
                dispatch1(&mut enc, &device, &bgl1, &p_rcodes, &uniform, &bdone, &brcodes, GROUPS);
                let off = u64::from(t) * lane_bytes;
                enc.copy_buffer_to_buffer(&brcodes, 0, &brcodes_log, off, lane_bytes);
                dispatch2(&mut enc, &device, &bgl2, &p_cent, &uniform, &bth, &bthd, &bcents, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_temp, &uniform, &bcents, &bacts, &btemps, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_thacc, &uniform, &bth, &btemps, &bthaccs, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_react, &uniform, &bth, &bthaccs, &breacts, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_xacc, &uniform, &btemps, &breacts, &bxaccs, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_delta, &uniform, &bdone, &bxd, &bdxs, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_delta, &uniform, &bdone, &bxaccs, &bdxds, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_delta, &uniform, &bdone, &bthd, &bdths, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_delta, &uniform, &bdone, &bthaccs, &bdthds, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_fpadd, &uniform, &bx, &bdxs, &bnx, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_fpadd, &uniform, &bxd, &bdxds, &bnxd, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_fpadd, &uniform, &bth, &bdths, &bnth, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_fpadd, &uniform, &bthd, &bdthds, &bnthd, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_nstep, &uniform, &bstep, &bdone, &bnstep, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_failed, &uniform, &bnx, &bnth, &bfailed, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_ndone0, &uniform, &bfailed, &bnstep, &bndone0, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_ordone, &uniform, &bdone, &bndone0, &bndone, GROUPS);

                std::mem::swap(&mut bx, &mut bnx);
                std::mem::swap(&mut bxd, &mut bnxd);
                std::mem::swap(&mut bth, &mut bnth);
                std::mem::swap(&mut bthd, &mut bnthd);
                std::mem::swap(&mut bstep, &mut bnstep);
                std::mem::swap(&mut bdone, &mut bndone);
            }
            queue.submit(Some(enc.finish()));
            let _ = device.poll(wgpu::PollType::Wait {
                submission_index: None,
                timeout: None,
            });
        }
        let gpu_elapsed = t0.elapsed();

        let fx = read_buf(&device, &queue, &bx, N);
        let fxd = read_buf(&device, &queue, &bxd, N);
        let fth = read_buf(&device, &queue, &bth, N);
        let fthd = read_buf(&device, &queue, &bthd, N);
        let fstep = read_buf(&device, &queue, &bstep, N);
        let fdone = read_buf(&device, &queue, &bdone, N);
        let rcodes_all = read_buf(&device, &queue, &brcodes_log, total_steps_u32);

        let mut cpu_states: Vec<CpuState> = (0..N)
            .map(|i| CpuState {
                x: x0[i],
                xd: xd0[i],
                th: th0[i],
                thd: thd0[i],
                step: step0[i],
                done: done0[i],
            })
            .collect();
        let mut gpu_ret = vec![0u32; N];
        let mut pole_ok = vec![true; N];

        for t in 0..(HORIZON as usize) {
            let base = t * N;
            for i in 0..N {
                if fp_abs(cpu_states[i].th) > TH_TH {
                    pole_ok[i] = false;
                }
                let ca = synth_policy_ref(cpu_states[i].th, cpu_states[i].thd);
                let (cns, crc) = ref_step(cpu_states[i], ca);
                let grc = rcodes_all[base + i];
                assert_eq!(grc, crc, "step {t} lane {i} reward mismatch");
                gpu_ret[i] += grc;
                cpu_states[i] = cns;
            }
        }

        for i in 0..N {
            assert_eq!(fx[i], cpu_states[i].x, "lane {i} final x mismatch");
            assert_eq!(fxd[i], cpu_states[i].xd, "lane {i} final xd mismatch");
            assert_eq!(fth[i], cpu_states[i].th, "lane {i} final th mismatch");
            assert_eq!(fthd[i], cpu_states[i].thd, "lane {i} final thd mismatch");
            assert_eq!(fstep[i], cpu_states[i].step, "lane {i} final step mismatch");
            assert_eq!(fdone[i], cpu_states[i].done, "lane {i} final done mismatch");
            if fp_abs(fth[i]) > TH_TH {
                pole_ok[i] = false;
            }
        }

        let gym_4d = (0..2048).filter(|&i| gpu_ret[i] == HORIZON).count();
        let gym_pole = (0..2048).filter(|&i| pole_ok[i]).count();
        let wide_pole = (2048..4096).filter(|&i| pole_ok[i]).count();
        let secs = gpu_elapsed.as_secs_f64();
        let env_steps_per_sec = if secs > 0.0 {
            ((N as f64) * (HORIZON as f64)) / secs
        } else {
            0.0
        };

        println!(
            "SYNTH_ROLLOUT_4096_BITEXACT_OK gpu_elapsed_ms={} total_env_steps={}",
            gpu_elapsed.as_millis(),
            N * (HORIZON as usize)
        );
        println!("SYNTH_THROUGHPUT_ENV_STEPS_PER_SEC={:.0}", env_steps_per_sec);
        println!("GYM_4D_SURVIVED={gym_4d}/2048");
        println!("GYM_POLE_SURVIVED={gym_pole}/2048");
        println!("WIDE_POLE_SURVIVED={wide_pole}/2048");
    }
    """
  end
end
