defmodule Muro.RlInvertedPendulumGpuTest do
  @moduledoc """
  Runs the batched GPU InvertedPendulum rollout (37 environment, reward, and
  Synthex 3-bit policy SoA kernels: 35 U32-output and 2 F32-output reward
  kernels, plus 7 F32 Synthex 3-bit policy kernels; 44 total) emitted from
  `examples/rl_inverted_pendulum_reals.muro` on a live wgpu adapter.

  Verifies:
    1. Init host wrappers (`batchInitFpZero`, `batchInitZeroU32`, `batchInitConst`)
       across batch sizes 0, 64, 65, 256, and 4096.
    2. Single-step host wrappers across edge cases (origin, all 4 Synthex strict
       ties and flips, rail clamps + outward velocity zeroing, horizon 999 -> 1000,
       angle failure, absorbing done = 1, active and Gymnasium v5 healthy rewards).
    3. Out-of-range discrete action codes (a >= 8 -> zero force) and out-of-range
       continuous force clamping (|u| > 6144 -> +-6144).
    4. All 7 F32 Synthex 3-bit policy GPU kernels (`batchF32ThM2Thd..batchF32Bit2`)
       across strict ties and all 8 action codes 0..7.
    5. Full 1000-step GPU closed-loop rollout across 4096 parallel environments
       (4,096,000 environment-steps) executing the exact emitted `.wgsl` shaders
       with cached pipelines and persistent GPU buffers, verified bit-for-bit
       against the Q11 CPU reference on final states and every step reward (both
       state-based active reward and Gymnasium v5 healthy reward).

  A missing adapter skips the live execution.
  """

  use ExUnit.Case, async: false

  @moduletag :gpu
  @moduletag timeout: 1_200_000

  @reals_path "examples/rl_inverted_pendulum_reals.muro"

  test "batched GPU InvertedPendulum rollout matches Q11 CPU reference bit-for-bit across 4096 lanes" do
    dir =
      Path.join(
        System.tmp_dir!(),
        "muro_rl_ip_gpu_#{System.unique_integer([:positive])}"
      )

    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)

    assert {:ok, _} = Muro.emit_wgsl(@reals_path, out: dir)
    File.mkdir_p!(Path.join(dir, "src/bin"))
    File.write!(Path.join(dir, "src/bin/gpu_rollout.rs"), runner())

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
        ["run", "--quiet", "--release", "--bin", "gpu_rollout"],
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

      assert out =~ "INIT_SIZES_OK"
      assert out =~ "KERNELS_SINGLE_STEP_OK"
      assert out =~ "OOB_ACTIONS_OK"
      assert out =~ "F32_POLICY_GPU_OK"
      assert out =~ "ROLLOUT_4096_BITEXACT_OK"
      assert out =~ "ZERODRIFT_SURVIVED=1024/1024"
      assert out =~ "ORBIT_DRIFT_SURVIVED=1024/1024"
      assert out =~ "GYM_BOX_SURVIVED=1536/1536"
      assert out =~ "OOB_IMMEDIATE_TERM=256/256"
    end
  end

  defp runner do
    """
    use std::time::Instant;

    const SCALE: u32 = 2048;
    const BIAS: u32 = 1_048_576;
    const P16_FP: u32 = 193;
    const PG_FP: u32 = 30_248;
    const J16_D0_FP: u32 = 2742;
    const P16_D0_FP: u32 = 6446;
    const P_D0_FP: u32 = 403;
    const M_D0_FP: u32 = 4145;
    const C_D1_FP: u32 = 607;
    const F_GAIN16_FP: u32 = 12_800;
    const DAMP16_FP: u32 = 128;
    const INV_6: u32 = 341;
    const TAU: u32 = 41;
    const X_LIM: u32 = 2048;
    const X_HI: u32 = BIAS + X_LIM;
    const X_LO: u32 = BIAS - X_LIM;
    const TH_TH: u32 = 409;
    const U_MAX: u32 = 6144;
    const U_HI: u32 = BIAS + U_MAX;
    const U_LO: u32 = BIAS - U_MAX;
    const HORIZON: u32 = 1000;

    fn encode(v: i32) -> u32 {
        (BIAS as i32 + v) as u32
    }

    fn decode(u: u32) -> i32 {
        (u as i64 - BIAS as i64) as i32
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

    fn fp_half(a: u32) -> u32 {
        fp_from_sign_mag(a < BIAS, fp_abs(a) >> 1)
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

    fn inv_ratio_mag(c: u32) -> u32 {
        let c2 = (c * c) >> 11;
        SCALE - ((C_D1_FP * (SCALE - c2)) >> 11)
    }

    fn action_force_u32(a: u32) -> u32 {
        match a {
            0 => BIAS - 6144,
            1 => BIAS - 4389,
            2 => BIAS - 2633,
            3 => BIAS - 878,
            4 => BIAS + 878,
            5 => BIAS + 2633,
            6 => BIAS + 4389,
            7 => BIAS + 6144,
            _ => BIAS,
        }
    }

    fn clamp_force_u32(u: u32) -> u32 {
        u.clamp(U_LO, U_HI)
    }

    fn policy_u32(x: u32, th: u32, xd: u32, thd: u32) -> u32 {
        let sx = decode(x) as i64;
        let sth = decode(th) as i64;
        let sxd = decode(xd) as i64;
        let sthd = decode(thd) as i64;
        let b0 = u32::from(-5 * sxd - 2 * sthd + sth < 0);
        let b1 = u32::from((-6 * sx - 2 * sthd + sxd < 0) && (-7 * sx - 2 * sthd + sth < 0));
        let b2 = u32::from(-8 * sth - sthd + sx < 0);
        b0 + 2 * b1 + 4 * b2
    }

    fn policy_f32_ref(x: f32, th: f32, xd: f32, thd: f32) -> u32 {
        let th_m2thd = th - 2.0f32 * thd;
        let b0 = u32::from((th_m2thd - 5.0f32 * xd) < 0.0f32);
        let xd_m2thd = xd - 2.0f32 * thd;
        let b1a = u32::from((xd_m2thd - 6.0f32 * x) < 0.0f32);
        let b1b = u32::from((th_m2thd - 7.0f32 * x) < 0.0f32);
        let b1 = u32::from(b1a == 1 && b1b == 1);
        let e8_pthd = 8.0f32 * th + thd;
        let b2 = u32::from((x - e8_pthd) < 0.0f32);
        b0 + 2 * b1 + 4 * b2
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct CpuState {
        x: u32,
        th: u32,
        xd: u32,
        thd: u32,
        step: u32,
        done: u32,
    }

    fn ref_substep(s: CpuState, f16: u32) -> CpuState {
        let sm = sin_mag(s.th);
        let cm = cos_mag(s.th);
        let inv_r = inv_ratio_mag(cm);
        let f_m_damp = fp_sub(f16, fp_mul_pos(s.xd, DAMP16_FP));
        let w = fp_abs(s.thd);
        let w2 = (w * w) >> 11;
        let pw = (P16_FP * w2) >> 11;
        let cent16 = fp_from_sign_mag(s.th < BIAS, (pw * sm) >> 11);
        let rx16 = fp_add(f_m_damp, cent16);
        let pg_sin = fp_from_sign_mag(s.th < BIAS, (PG_FP * sm) >> 11);
        let rth = fp_sub(pg_sin, s.thd);
        let rth_cosp = fp_mul_pos(fp_mul_pos(rth, P_D0_FP), cm);
        let xacc_num = fp_sub(fp_mul_pos(rx16, J16_D0_FP), rth_cosp);
        let rx_cosp16 = fp_mul_pos(fp_mul_pos(rx16, P16_D0_FP), cm);
        let thacc_num = fp_sub(fp_mul_pos(rth, M_D0_FP), rx_cosp16);
        let xacc = fp_mul_pos(xacc_num, inv_r);
        let thacc = fp_mul_pos(thacc_num, inv_r);

        let (dxd, dthd) = if s.done == 0 {
            (fp_mul_pos(xacc, TAU), fp_mul_pos(thacc, TAU))
        } else {
            (BIAS, BIAS)
        };
        let mid_xd = fp_add(s.xd, fp_half(dxd));
        let mid_thd = fp_add(s.thd, fp_half(dthd));
        let (dx, dth) = if s.done == 0 {
            (fp_mul_pos(mid_xd, TAU), fp_mul_pos(mid_thd, TAU))
        } else {
            (BIAS, BIAS)
        };
        let nx_raw = fp_add(s.x, dx);
        let nth = fp_add(s.th, dth);
        let nxd_raw = fp_add(s.xd, dxd);
        let nthd = fp_add(s.thd, dthd);
        let hit = if s.done != 0 {
            0
        } else if nx_raw > X_HI {
            1
        } else if nx_raw < X_LO {
            2
        } else {
            0
        };
        let nx = match hit {
            1 => X_HI,
            2 => X_LO,
            _ => nx_raw,
        };
        let nxd = match hit {
            1 => if nxd_raw > BIAS { BIAS } else { nxd_raw },
            2 => if nxd_raw < BIAS { BIAS } else { nxd_raw },
            _ => nxd_raw,
        };
        CpuState {
            x: nx,
            th: nth,
            xd: nxd,
            thd: nthd,
            step: s.step,
            done: s.done,
        }
    }

    fn ref_step(s: CpuState, a: u32) -> (CpuState, u32, f32, u32, f32) {
        let u = action_force_u32(a);
        let f16 = fp_mul_pos(clamp_force_u32(u), F_GAIN16_FP);
        let s1 = ref_substep(s, f16);
        let s2 = ref_substep(s1, f16);
        let nst = if s.done == 0 { s.step + 1 } else { s.step };
        let failed = u32::from(fp_abs(s2.th) > TH_TH);
        let ndn0 = if failed == 0 && nst < HORIZON { 0 } else { 1 };
        let ndn = if s.done == 0 { ndn0 } else { 1 };
        let rc = u32::from(s.done == 0);
        let rf = if rc == 1 { 1.0f32 } else { 0.0f32 };
        let hc = u32::from(s.done == 0 && failed == 0);
        let hf = if hc == 1 { 1.0f32 } else { 0.0f32 };
        (
            CpuState {
                x: s2.x,
                th: s2.th,
                xd: s2.xd,
                thd: s2.thd,
                step: nst,
                done: ndn,
            },
            rc,
            rf,
            hc,
            hf,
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

    fn open_persistent() -> Option<(wgpu::Device, wgpu::Queue)> {
        pollster::block_on(async {
            let instance = wgpu::Instance::default();
            let adapter = instance
                .request_adapter(&wgpu::RequestAdapterOptions::default())
                .await
                .ok()?;
            adapter
                .request_device(&wgpu::DeviceDescriptor::default())
                .await
                .ok()
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn host_substep(
        gpu: &rl_inverted_pendulum_reals::Gpu,
        xs: &[u32],
        ths: &[u32],
        xds: &[u32],
        thds: &[u32],
        dones: &[u32],
        f16s: &[u32],
    ) -> (Vec<u32>, Vec<u32>, Vec<u32>, Vec<u32>) {
        let f_m_damp = rl_inverted_pendulum_reals::batchDamp16Sub(gpu, f16s, xds).expect("damp16");
        let cent16 = rl_inverted_pendulum_reals::batchCent16(gpu, ths, thds).expect("cent16");
        let rx16 = rl_inverted_pendulum_reals::batchFpAdd(gpu, &f_m_damp, &cent16).expect("rx16");
        let rth = rl_inverted_pendulum_reals::batchRth(gpu, ths, thds).expect("rth");
        let rth_cosp = rl_inverted_pendulum_reals::batchRthCosP(gpu, ths, &rth).expect("rth_cosp");
        let xacc_num = rl_inverted_pendulum_reals::batchXAccNum(gpu, &rx16, &rth_cosp).expect("xacc_num");
        let rx_cosp16 = rl_inverted_pendulum_reals::batchRxCosP16(gpu, ths, &rx16).expect("rx_cosp16");
        let thacc_num = rl_inverted_pendulum_reals::batchThAccNum(gpu, &rth, &rx_cosp16).expect("thacc_num");
        let xacc = rl_inverted_pendulum_reals::batchApplyInvRatio(gpu, ths, &xacc_num).expect("xacc");
        let thacc = rl_inverted_pendulum_reals::batchApplyInvRatio(gpu, ths, &thacc_num).expect("thacc");
        let dxd = rl_inverted_pendulum_reals::batchStepDelta(gpu, dones, &xacc).expect("dxd");
        let dthd = rl_inverted_pendulum_reals::batchStepDelta(gpu, dones, &thacc).expect("dthd");
        let mid_xd = rl_inverted_pendulum_reals::batchMidVel(gpu, xds, &dxd).expect("mid_xd");
        let mid_thd = rl_inverted_pendulum_reals::batchMidVel(gpu, thds, &dthd).expect("mid_thd");
        let dx = rl_inverted_pendulum_reals::batchStepDelta(gpu, dones, &mid_xd).expect("dx");
        let dth = rl_inverted_pendulum_reals::batchStepDelta(gpu, dones, &mid_thd).expect("dth");
        let nx_raw = rl_inverted_pendulum_reals::batchFpAdd(gpu, xs, &dx).expect("nx_raw");
        let nth = rl_inverted_pendulum_reals::batchFpAdd(gpu, ths, &dth).expect("nth");
        let nxd_raw = rl_inverted_pendulum_reals::batchFpAdd(gpu, xds, &dxd).expect("nxd_raw");
        let nthd = rl_inverted_pendulum_reals::batchFpAdd(gpu, thds, &dthd).expect("nthd");
        let hit = rl_inverted_pendulum_reals::batchRailHit(gpu, &nx_raw, dones).expect("hit");
        let nx = rl_inverted_pendulum_reals::batchClampX(gpu, &nx_raw, &hit).expect("nx");
        let nxd = rl_inverted_pendulum_reals::batchClampXd(gpu, &nxd_raw, &hit).expect("nxd");
        (nx, nth, nxd, nthd)
    }

    fn main() {
        let Some(gpu) = rl_inverted_pendulum_reals::Gpu::open() else {
            eprintln!("skipped: no adapter found");
            std::process::exit(2);
        };

        // 1. Verify init host wrappers across batch sizes 0, 64, 65, 256, 4096.
        for n in [0u64, 64, 65, 256, 4096] {
            let fp0 = rl_inverted_pendulum_reals::batchInitFpZero(&gpu, n).expect("init_fp_zero");
            let z0 = rl_inverted_pendulum_reals::batchInitZeroU32(&gpu, n).expect("init_zero");
            let c42 = rl_inverted_pendulum_reals::batchInitConst(&gpu, 42, n).expect("init_const");
            assert_eq!(fp0.len(), n as usize);
            assert_eq!(z0.len(), n as usize);
            assert_eq!(c42.len(), n as usize);
            assert!(fp0.iter().all(|&v| v == BIAS));
            assert!(z0.iter().all(|&v| v == 0));
            assert!(c42.iter().all(|&v| v == 42));
        }
        println!("INIT_SIZES_OK");

        // 2. Verify all 34 step/policy/reward host wrappers single-step on edge cases.
        let edge_states = vec![
            CpuState { x: encode(0), th: encode(0), xd: encode(0), thd: encode(0), step: 0, done: 0 },
            CpuState { x: encode(0), th: encode(0), xd: encode(2), thd: encode(-5), step: 0, done: 0 },
            CpuState { x: encode(0), th: encode(-1), xd: encode(2), thd: encode(-5), step: 0, done: 0 },
            CpuState { x: encode(10), th: encode(70), xd: encode(60), thd: encode(0), step: 0, done: 0 },
            CpuState { x: encode(10), th: encode(69), xd: encode(59), thd: encode(0), step: 0, done: 0 },
            CpuState { x: encode(80), th: encode(10), xd: encode(0), thd: encode(0), step: 0, done: 0 },
            CpuState { x: encode(79), th: encode(10), xd: encode(0), thd: encode(0), step: 0, done: 0 },
            CpuState { x: encode(0), th: encode(-1), xd: encode(746), thd: encode(-1760), step: 0, done: 0 },
            CpuState { x: encode(0), th: encode(0), xd: encode(-731), thd: encode(1758), step: 0, done: 0 },
            CpuState { x: encode(2040), th: encode(0), xd: encode(3000), thd: encode(0), step: 5, done: 0 },
            CpuState { x: encode(-2040), th: encode(0), xd: encode(-3000), thd: encode(0), step: 5, done: 0 },
            CpuState { x: encode(0), th: encode(-1), xd: encode(746), thd: encode(-1760), step: 999, done: 0 },
            CpuState { x: encode(0), th: encode(415), xd: encode(0), thd: encode(0), step: 5, done: 0 },
            CpuState { x: encode(100), th: encode(200), xd: encode(-50), thd: encode(-80), step: 20, done: 1 },
        ];
        let xs: Vec<u32> = edge_states.iter().map(|s| s.x).collect();
        let ths: Vec<u32> = edge_states.iter().map(|s| s.th).collect();
        let xds: Vec<u32> = edge_states.iter().map(|s| s.xd).collect();
        let thds: Vec<u32> = edge_states.iter().map(|s| s.thd).collect();
        let steps: Vec<u32> = edge_states.iter().map(|s| s.step).collect();
        let dones: Vec<u32> = edge_states.iter().map(|s| s.done).collect();

        let th_m2thd = rl_inverted_pendulum_reals::batchPolThM2Thd(&gpu, &ths, &thds).expect("pol_thm2thd");
        let b0s = rl_inverted_pendulum_reals::batchPolBit0(&gpu, &th_m2thd, &xds).expect("pol_b0");
        let m6x_m2thd = rl_inverted_pendulum_reals::batchPolM6XM2Thd(&gpu, &xs, &thds).expect("pol_m6x");
        let b1as = rl_inverted_pendulum_reals::batchPolBit1a(&gpu, &m6x_m2thd, &xds).expect("pol_b1a");
        let b1bs = rl_inverted_pendulum_reals::batchPolBit1b(&gpu, &th_m2thd, &xs).expect("pol_b1b");
        let b1s = rl_inverted_pendulum_reals::batchPolBit1(&gpu, &b1as, &b1bs).expect("pol_b1");
        let e8_pthd = rl_inverted_pendulum_reals::batchPol8ThPThd(&gpu, &ths, &thds).expect("pol_8th");
        let b2s = rl_inverted_pendulum_reals::batchPolBit2(&gpu, &xs, &e8_pthd).expect("pol_b2");
        let c01s = rl_inverted_pendulum_reals::batchPolCode01(&gpu, &b0s, &b1s).expect("pol_c01");
        let acts = rl_inverted_pendulum_reals::batchPolCode(&gpu, &c01s, &b2s).expect("pol_code");

        let us = rl_inverted_pendulum_reals::batchActionForce(&gpu, &acts).expect("act_force");
        let f16s = rl_inverted_pendulum_reals::batchForce16(&gpu, &us).expect("force16");
        let (x1, th1, xd1, thd1) = host_substep(&gpu, &xs, &ths, &xds, &thds, &dones, &f16s);
        let (nxs, nths, nxds, nthds) = host_substep(&gpu, &x1, &th1, &xd1, &thd1, &dones, &f16s);

        let nsteps = rl_inverted_pendulum_reals::batchNextStep(&gpu, &steps, &dones).expect("nstep");
        let failed = rl_inverted_pendulum_reals::batchPhysFailed(&gpu, &nths).expect("failed");
        let ndones0 = rl_inverted_pendulum_reals::batchNextDone(&gpu, &failed, &nsteps).expect("ndone0");
        let ndones = rl_inverted_pendulum_reals::batchOrDone(&gpu, &dones, &ndones0).expect("ndone");
        let rcodes = rl_inverted_pendulum_reals::batchRewardCodes(&gpu, &dones).expect("rcode");
        let rews = rl_inverted_pendulum_reals::batchRewards(&gpu, &dones).expect("rew");
        let hcodes = rl_inverted_pendulum_reals::batchHealthyRewardCodes(&gpu, &dones, &failed).expect("hcode");
        let hrews = rl_inverted_pendulum_reals::batchHealthyRewards(&gpu, &dones, &failed).expect("hrew");

        for (i, &s) in edge_states.iter().enumerate() {
            let exp_a = policy_u32(s.x, s.th, s.xd, s.thd);
            let (exp_ns, exp_rc, exp_rf, exp_hc, exp_hf) = ref_step(s, exp_a);
            assert_eq!(acts[i], exp_a, "edge policy mismatch {i}");
            assert_eq!(nxs[i], exp_ns.x, "edge nx mismatch {i}");
            assert_eq!(nths[i], exp_ns.th, "edge nth mismatch {i}");
            assert_eq!(nxds[i], exp_ns.xd, "edge nxd mismatch {i}");
            assert_eq!(nthds[i], exp_ns.thd, "edge nthd mismatch {i}");
            assert_eq!(nsteps[i], exp_ns.step, "edge nstep mismatch {i}");
            assert_eq!(ndones[i], exp_ns.done, "edge ndone mismatch {i}");
            assert_eq!(rcodes[i], exp_rc, "edge rcode mismatch {i}");
            assert_eq!(rews[i].to_bits(), exp_rf.to_bits(), "edge rew bits mismatch {i}");
            assert_eq!(hcodes[i], exp_hc, "edge hcode mismatch {i}");
            assert_eq!(hrews[i].to_bits(), exp_hf.to_bits(), "edge hrew bits mismatch {i}");
        }
        println!("KERNELS_SINGLE_STEP_OK");

        // 3. Verify out-of-range discrete actions (a >= 8) and force clamping on the GPU.
        let oob_acts = [8u32, 9, 15, 99, 255, u32::MAX];
        let oob_us = rl_inverted_pendulum_reals::batchActionForce(&gpu, &oob_acts).expect("oob_us");
        assert!(oob_us.iter().all(|&v| v == BIAS));
        let raw_us = [encode(-10_000), encode(-6145), encode(-6144), encode(6144), encode(6145), encode(10_000)];
        let clamped_f16 = rl_inverted_pendulum_reals::batchForce16(&gpu, &raw_us).expect("clamped_f16");
        let f16_lo = fp_mul_pos(U_LO, F_GAIN16_FP);
        let f16_hi = fp_mul_pos(U_HI, F_GAIN16_FP);
        assert_eq!(clamped_f16, vec![f16_lo, f16_lo, f16_lo, f16_hi, f16_hi, f16_hi]);
        println!("OOB_ACTIONS_OK");

        // 4. Verify all 7 F32 Synthex 3-bit policy GPU kernels across ties and all 8 action outputs 0..7.
        let f32_obs: Vec<(f32, f32, f32, f32)> = vec![
            (0.0, 0.0, 0.0, 0.0),
            (-0.0, 0.0, -0.0, 0.0),
            (0.0, 0.0, 0.2, -0.5),
            (0.0, -0.001, 0.2, -0.5),
            (0.1, 0.7, 0.6, 0.0),
            (0.1, 0.69, 0.59, 0.0),
            (0.8, 0.1, 0.0, 0.0),
            (0.79, 0.1, 0.0, 0.0),
            // Exhaustive 8 action outputs 0..7:
            (0.5, -0.1, -0.5, -0.5),   // 0
            (0.5, -0.1, 0.5, -0.5),    // 1
            (0.5, -0.1, -0.5, 0.0),    // 0 or 2 -> check via ref
            (0.5, 0.0, 0.0, 0.5),      // bit0=1, bit1=1, bit2=0 -> 3
            (-0.5, 0.1, -0.5, 0.0),    // bit0=0, bit1=0, bit2=1 -> 4
            (-0.5, 0.1, 0.5, 0.0),     // bit0=1, bit1=0, bit2=1 -> 5
            (0.1, 0.05, -0.1, 0.1),    // bit1/bit2 check
            (0.5, 0.1, 0.5, 0.5),      // bit0=1, bit1=1, bit2=1 -> 7
        ];
        let fx: Vec<f32> = f32_obs.iter().map(|t| t.0).collect();
        let fth: Vec<f32> = f32_obs.iter().map(|t| t.1).collect();
        let fxd: Vec<f32> = f32_obs.iter().map(|t| t.2).collect();
        let fthd: Vec<f32> = f32_obs.iter().map(|t| t.3).collect();

        let f_thm2 = rl_inverted_pendulum_reals::batchF32ThM2Thd(&gpu, &fth, &fthd).expect("f32_thm2");
        let f_b0 = rl_inverted_pendulum_reals::batchF32Bit0(&gpu, &f_thm2, &fxd).expect("f32_b0");
        let f_xdm2 = rl_inverted_pendulum_reals::batchF32XdM2Thd(&gpu, &fxd, &fthd).expect("f32_xdm2");
        let f_b1a = rl_inverted_pendulum_reals::batchF32Bit1a(&gpu, &f_xdm2, &fx).expect("f32_b1a");
        let f_b1b = rl_inverted_pendulum_reals::batchF32Bit1b(&gpu, &f_thm2, &fx).expect("f32_b1b");
        let f_b1 = rl_inverted_pendulum_reals::batchPolBit1(&gpu, &f_b1a, &f_b1b).expect("f32_b1");
        let f_e8 = rl_inverted_pendulum_reals::batchF32EightThPThd(&gpu, &fth, &fthd).expect("f32_e8");
        let f_b2 = rl_inverted_pendulum_reals::batchF32Bit2(&gpu, &fx, &f_e8).expect("f32_b2");
        let f_c01 = rl_inverted_pendulum_reals::batchPolCode01(&gpu, &f_b0, &f_b1).expect("f32_c01");
        let f_acts = rl_inverted_pendulum_reals::batchPolCode(&gpu, &f_c01, &f_b2).expect("f32_code");
        for (i, &(x, th, xd, thd)) in f32_obs.iter().enumerate() {
            assert_eq!(f_acts[i], policy_f32_ref(x, th, xd, thd), "f32 policy mismatch {i}");
        }
        assert_eq!(f_acts[0], 0);
        assert_eq!(f_acts[1], 0);
        assert_eq!(f_acts[15], 7);
        println!("F32_POLICY_GPU_OK");

        // 5. Full 1000-step GPU rollout across 4096 parallel environments (4,096,000
        //    env-steps) running the exact emitted .wgsl shaders with cached pipelines:
        //    - Lanes 0..1024:    ZeroDriftOrbit4D (512 Phase A + 512 Phase B)
        //    - Lanes 1024..2048: OrbitRegion4D Drift (512 Phase A Drift + 512 Phase B Drift)
        //    - Lanes 2048..3584: Gymnasium [-0.01, 0.01]^4 reset box (origin, 81 corners, grid)
        //    - Lanes 3584..3840: 256 immediate-fail OOB angles (|th| = 560 > 409)
        //    - Lanes 3840..4096: 256 wider challenge states
        const N: usize = 4096;
        const GROUPS: u32 = (N as u32) / 64;
        let mut x0 = vec![BIAS; N];
        let mut th0 = vec![BIAS; N];
        let mut xd0 = vec![BIAS; N];
        let mut thd0 = vec![BIAS; N];
        let step0 = vec![0u32; N];
        let done0 = vec![0u32; N];

        for i in 0..1024 {
            let x_val = -502 + ((i as i32 * 1211) / 1023);
            if i % 2 == 0 {
                let xd_val = 736 + ((i as i32 / 2) % 21);
                x0[i] = encode(x_val);
                th0[i] = encode(-1);
                xd0[i] = encode(xd_val);
                thd0[i] = encode(-1760);
            } else {
                let xd_val = -(721 + ((i as i32 / 2) % 21));
                x0[i] = encode(x_val);
                th0[i] = encode(0);
                xd0[i] = encode(xd_val);
                thd0[i] = encode(1758);
            }
        }

        for j in 0..1024 {
            let i = 1024 + j;
            let x_val = -502 + ((j as i32 * 711) / 1023);
            if j % 2 == 0 {
                let xd_val = 757 + ((j as i32 / 2) % 4);
                x0[i] = encode(x_val);
                th0[i] = encode(-1);
                xd0[i] = encode(xd_val);
                thd0[i] = encode(-1760);
            } else {
                let xd_val = -(717 + ((j as i32 / 2) % 4));
                x0[i] = encode(x_val);
                th0[i] = encode(0);
                xd0[i] = encode(xd_val);
                thd0[i] = encode(1758);
            }
        }

        let vals3 = [-20i32, 0, 20];
        for j in 0..1536 {
            let i = 2048 + j;
            if j < 81 {
                x0[i] = encode(vals3[j % 3]);
                th0[i] = encode(vals3[(j / 3) % 3]);
                xd0[i] = encode(vals3[(j / 9) % 3]);
                thd0[i] = encode(vals3[(j / 27) % 3]);
            } else {
                let k = (j - 81) as i32;
                x0[i] = encode(-20 + ((k * 7) % 41));
                th0[i] = encode(-20 + ((k * 13) % 41));
                xd0[i] = encode(-20 + ((k * 19) % 41));
                thd0[i] = encode(-20 + ((k * 29) % 41));
            }
        }

        for j in 0..512 {
            let i = 3584 + j;
            if j < 256 {
                x0[i] = encode(0);
                th0[i] = encode(if j % 2 == 0 { 560 } else { -560 });
                xd0[i] = encode(0);
                thd0[i] = encode(0);
            } else {
                let k = (j - 256) as i32;
                x0[i] = encode(-500 + (k * 4));
                th0[i] = encode(-100 + ((k * 7) % 201));
                xd0[i] = encode(-200 + ((k * 11) % 401));
                thd0[i] = encode(-200 + ((k * 13) % 401));
            }
        }

        drop(gpu);
        let (device, queue) = open_persistent().expect("open persistent wgpu device");

        let bgl1 = make_bgl(&device, "bgl1", 1);
        let bgl2 = make_bgl(&device, "bgl2", 2);

        let p_pol_thm2 = make_pipeline(&device, "batchPolThM2Thd", include_str!("../../kernels/batchPolThM2Thd.wgsl"), &bgl2);
        let p_pol_b0 = make_pipeline(&device, "batchPolBit0", include_str!("../../kernels/batchPolBit0.wgsl"), &bgl2);
        let p_pol_m6x = make_pipeline(&device, "batchPolM6XM2Thd", include_str!("../../kernels/batchPolM6XM2Thd.wgsl"), &bgl2);
        let p_pol_b1a = make_pipeline(&device, "batchPolBit1a", include_str!("../../kernels/batchPolBit1a.wgsl"), &bgl2);
        let p_pol_b1b = make_pipeline(&device, "batchPolBit1b", include_str!("../../kernels/batchPolBit1b.wgsl"), &bgl2);
        let p_pol_b1 = make_pipeline(&device, "batchPolBit1", include_str!("../../kernels/batchPolBit1.wgsl"), &bgl2);
        let p_pol_8th = make_pipeline(&device, "batchPol8ThPThd", include_str!("../../kernels/batchPol8ThPThd.wgsl"), &bgl2);
        let p_pol_b2 = make_pipeline(&device, "batchPolBit2", include_str!("../../kernels/batchPolBit2.wgsl"), &bgl2);
        let p_pol_c01 = make_pipeline(&device, "batchPolCode01", include_str!("../../kernels/batchPolCode01.wgsl"), &bgl2);
        let p_pol_code = make_pipeline(&device, "batchPolCode", include_str!("../../kernels/batchPolCode.wgsl"), &bgl2);

        let p_act_force = make_pipeline(&device, "batchActionForce", include_str!("../../kernels/batchActionForce.wgsl"), &bgl1);
        let p_force16 = make_pipeline(&device, "batchForce16", include_str!("../../kernels/batchForce16.wgsl"), &bgl1);
        let p_damp16 = make_pipeline(&device, "batchDamp16Sub", include_str!("../../kernels/batchDamp16Sub.wgsl"), &bgl2);
        let p_cent16 = make_pipeline(&device, "batchCent16", include_str!("../../kernels/batchCent16.wgsl"), &bgl2);
        let p_fpadd = make_pipeline(&device, "batchFpAdd", include_str!("../../kernels/batchFpAdd.wgsl"), &bgl2);
        let p_rth = make_pipeline(&device, "batchRth", include_str!("../../kernels/batchRth.wgsl"), &bgl2);
        let p_rth_cosp = make_pipeline(&device, "batchRthCosP", include_str!("../../kernels/batchRthCosP.wgsl"), &bgl2);
        let p_xacc_num = make_pipeline(&device, "batchXAccNum", include_str!("../../kernels/batchXAccNum.wgsl"), &bgl2);
        let p_rx_cosp16 = make_pipeline(&device, "batchRxCosP16", include_str!("../../kernels/batchRxCosP16.wgsl"), &bgl2);
        let p_thacc_num = make_pipeline(&device, "batchThAccNum", include_str!("../../kernels/batchThAccNum.wgsl"), &bgl2);
        let p_inv_ratio = make_pipeline(&device, "batchApplyInvRatio", include_str!("../../kernels/batchApplyInvRatio.wgsl"), &bgl2);
        let p_delta = make_pipeline(&device, "batchStepDelta", include_str!("../../kernels/batchStepDelta.wgsl"), &bgl2);
        let p_midvel = make_pipeline(&device, "batchMidVel", include_str!("../../kernels/batchMidVel.wgsl"), &bgl2);
        let p_rail_hit = make_pipeline(&device, "batchRailHit", include_str!("../../kernels/batchRailHit.wgsl"), &bgl2);
        let p_clamp_x = make_pipeline(&device, "batchClampX", include_str!("../../kernels/batchClampX.wgsl"), &bgl2);
        let p_clamp_xd = make_pipeline(&device, "batchClampXd", include_str!("../../kernels/batchClampXd.wgsl"), &bgl2);
        let p_nstep = make_pipeline(&device, "batchNextStep", include_str!("../../kernels/batchNextStep.wgsl"), &bgl2);
        let p_failed = make_pipeline(&device, "batchPhysFailed", include_str!("../../kernels/batchPhysFailed.wgsl"), &bgl1);
        let p_ndone0 = make_pipeline(&device, "batchNextDone", include_str!("../../kernels/batchNextDone.wgsl"), &bgl2);
        let p_ordone = make_pipeline(&device, "batchOrDone", include_str!("../../kernels/batchOrDone.wgsl"), &bgl2);
        let p_rcodes = make_pipeline(&device, "batchRewardCodes", include_str!("../../kernels/batchRewardCodes.wgsl"), &bgl1);
        let p_rews = make_pipeline(&device, "batchRewards", include_str!("../../kernels/batchRewards.wgsl"), &bgl1);
        let p_hcodes = make_pipeline(&device, "batchHealthyRewardCodes", include_str!("../../kernels/batchHealthyRewardCodes.wgsl"), &bgl2);
        let p_hrews = make_pipeline(&device, "batchHealthyRewards", include_str!("../../kernels/batchHealthyRewards.wgsl"), &bgl2);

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
        let mut bth = mk_buf("th", Some(&th0));
        let mut bxd = mk_buf("xd", Some(&xd0));
        let mut bthd = mk_buf("thd", Some(&thd0));
        let mut bstep = mk_buf("step", Some(&step0));
        let mut bdone = mk_buf("done", Some(&done0));

        let mut bnx = mk_buf("nx", None);
        let mut bnth = mk_buf("nth", None);
        let mut bnxd = mk_buf("nxd", None);
        let mut bnthd = mk_buf("nthd", None);
        let mut bnstep = mk_buf("nstep", None);
        let mut bndone = mk_buf("ndone", None);

        // Policy scratch buffers.
        let b_thm2 = mk_buf("thm2", None);
        let b_b0 = mk_buf("b0", None);
        let b_m6x = mk_buf("m6x", None);
        let b_b1a = mk_buf("b1a", None);
        let b_b1b = mk_buf("b1b", None);
        let b_b1 = mk_buf("b1", None);
        let b_e8 = mk_buf("e8", None);
        let b_b2 = mk_buf("b2", None);
        let b_c01 = mk_buf("c01", None);
        let b_acts = mk_buf("acts", None);

        // Physics scratch buffers.
        let b_us = mk_buf("us", None);
        let b_f16 = mk_buf("f16", None);
        let b_fmd = mk_buf("fmd", None);
        let b_cent = mk_buf("cent", None);
        let b_rx16 = mk_buf("rx16", None);
        let b_rth = mk_buf("rth", None);
        let b_rthc = mk_buf("rthc", None);
        let b_xnum = mk_buf("xnum", None);
        let b_rxc = mk_buf("rxc", None);
        let b_tnum = mk_buf("tnum", None);
        let b_xacc = mk_buf("xacc", None);
        let b_tacc = mk_buf("tacc", None);
        let b_dxd = mk_buf("dxd", None);
        let b_dthd = mk_buf("dthd", None);
        let b_mxd = mk_buf("mxd", None);
        let b_mthd = mk_buf("mthd", None);
        let b_dx = mk_buf("dx", None);
        let b_dth = mk_buf("dth", None);
        let b_nxraw = mk_buf("nxraw", None);
        let b_nxdraw = mk_buf("nxdraw", None);
        let b_hit = mk_buf("hit", None);

        let b_failed = mk_buf("failed", None);
        let b_ndone0 = mk_buf("ndone0", None);
        let b_rcodes = mk_buf("rcodes", None);
        let b_rews = mk_buf("rews", None);
        let b_hcodes = mk_buf("hcodes", None);
        let b_hrews = mk_buf("hrews", None);

        let total_steps_u32 = (HORIZON as usize) * N;
        let brcodes_log = device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("rcodes_log"),
            size: (total_steps_u32 * 4) as u64,
            usage: wgpu::BufferUsages::COPY_DST | wgpu::BufferUsages::COPY_SRC,
            mapped_at_creation: false,
        });
        let brews_log = device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("rews_log"),
            size: (total_steps_u32 * 4) as u64,
            usage: wgpu::BufferUsages::COPY_DST | wgpu::BufferUsages::COPY_SRC,
            mapped_at_creation: false,
        });
        let bhcodes_log = device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("hcodes_log"),
            size: (total_steps_u32 * 4) as u64,
            usage: wgpu::BufferUsages::COPY_DST | wgpu::BufferUsages::COPY_SRC,
            mapped_at_creation: false,
        });
        let bhrews_log = device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("hrews_log"),
            size: (total_steps_u32 * 4) as u64,
            usage: wgpu::BufferUsages::COPY_DST | wgpu::BufferUsages::COPY_SRC,
            mapped_at_creation: false,
        });

        let lane_bytes = (N * 4) as u64;
        let t0 = Instant::now();
        for chunk in 0..20u32 {
            let mut enc = device.create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
            for inner in 0..50u32 {
                let t = chunk * 50 + inner;
                // 1. Synthex 3-bit policy
                dispatch2(&mut enc, &device, &bgl2, &p_pol_thm2, &uniform, &bth, &bthd, &b_thm2, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_pol_b0, &uniform, &b_thm2, &bxd, &b_b0, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_pol_m6x, &uniform, &bx, &bthd, &b_m6x, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_pol_b1a, &uniform, &b_m6x, &bxd, &b_b1a, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_pol_b1b, &uniform, &b_thm2, &bx, &b_b1b, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_pol_b1, &uniform, &b_b1a, &b_b1b, &b_b1, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_pol_8th, &uniform, &bth, &bthd, &b_e8, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_pol_b2, &uniform, &bx, &b_e8, &b_b2, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_pol_c01, &uniform, &b_b0, &b_b1, &b_c01, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_pol_code, &uniform, &b_c01, &b_b2, &b_acts, GROUPS);

                // State-based active rewards (before step)
                dispatch1(&mut enc, &device, &bgl1, &p_rcodes, &uniform, &bdone, &b_rcodes, GROUPS);
                dispatch1(&mut enc, &device, &bgl1, &p_rews, &uniform, &bdone, &b_rews, GROUPS);
                let off = u64::from(t) * lane_bytes;
                enc.copy_buffer_to_buffer(&b_rcodes, 0, &brcodes_log, off, lane_bytes);
                enc.copy_buffer_to_buffer(&b_rews, 0, &brews_log, off, lane_bytes);

                // Force lookup + clamp/scale
                dispatch1(&mut enc, &device, &bgl1, &p_act_force, &uniform, &b_acts, &b_us, GROUPS);
                dispatch1(&mut enc, &device, &bgl1, &p_force16, &uniform, &b_us, &b_f16, GROUPS);

                // Two Taylor2 substeps (frame_skip = 2, dt = 0.02 s each)
                for _sub in 0..2 {
                    dispatch2(&mut enc, &device, &bgl2, &p_damp16, &uniform, &b_f16, &bxd, &b_fmd, GROUPS);
                    dispatch2(&mut enc, &device, &bgl2, &p_cent16, &uniform, &bth, &bthd, &b_cent, GROUPS);
                    dispatch2(&mut enc, &device, &bgl2, &p_fpadd, &uniform, &b_fmd, &b_cent, &b_rx16, GROUPS);
                    dispatch2(&mut enc, &device, &bgl2, &p_rth, &uniform, &bth, &bthd, &b_rth, GROUPS);
                    dispatch2(&mut enc, &device, &bgl2, &p_rth_cosp, &uniform, &bth, &b_rth, &b_rthc, GROUPS);
                    dispatch2(&mut enc, &device, &bgl2, &p_xacc_num, &uniform, &b_rx16, &b_rthc, &b_xnum, GROUPS);
                    dispatch2(&mut enc, &device, &bgl2, &p_rx_cosp16, &uniform, &bth, &b_rx16, &b_rxc, GROUPS);
                    dispatch2(&mut enc, &device, &bgl2, &p_thacc_num, &uniform, &b_rth, &b_rxc, &b_tnum, GROUPS);
                    dispatch2(&mut enc, &device, &bgl2, &p_inv_ratio, &uniform, &bth, &b_xnum, &b_xacc, GROUPS);
                    dispatch2(&mut enc, &device, &bgl2, &p_inv_ratio, &uniform, &bth, &b_tnum, &b_tacc, GROUPS);
                    dispatch2(&mut enc, &device, &bgl2, &p_delta, &uniform, &bdone, &b_xacc, &b_dxd, GROUPS);
                    dispatch2(&mut enc, &device, &bgl2, &p_delta, &uniform, &bdone, &b_tacc, &b_dthd, GROUPS);
                    dispatch2(&mut enc, &device, &bgl2, &p_midvel, &uniform, &bxd, &b_dxd, &b_mxd, GROUPS);
                    dispatch2(&mut enc, &device, &bgl2, &p_midvel, &uniform, &bthd, &b_dthd, &b_mthd, GROUPS);
                    dispatch2(&mut enc, &device, &bgl2, &p_delta, &uniform, &bdone, &b_mxd, &b_dx, GROUPS);
                    dispatch2(&mut enc, &device, &bgl2, &p_delta, &uniform, &bdone, &b_mthd, &b_dth, GROUPS);
                    dispatch2(&mut enc, &device, &bgl2, &p_fpadd, &uniform, &bx, &b_dx, &b_nxraw, GROUPS);
                    dispatch2(&mut enc, &device, &bgl2, &p_fpadd, &uniform, &bth, &b_dth, &bnth, GROUPS);
                    dispatch2(&mut enc, &device, &bgl2, &p_fpadd, &uniform, &bxd, &b_dxd, &b_nxdraw, GROUPS);
                    dispatch2(&mut enc, &device, &bgl2, &p_fpadd, &uniform, &bthd, &b_dthd, &bnthd, GROUPS);
                    dispatch2(&mut enc, &device, &bgl2, &p_rail_hit, &uniform, &b_nxraw, &bdone, &b_hit, GROUPS);
                    dispatch2(&mut enc, &device, &bgl2, &p_clamp_x, &uniform, &b_nxraw, &b_hit, &bnx, GROUPS);
                    dispatch2(&mut enc, &device, &bgl2, &p_clamp_xd, &uniform, &b_nxdraw, &b_hit, &bnxd, GROUPS);

                    std::mem::swap(&mut bx, &mut bnx);
                    std::mem::swap(&mut bth, &mut bnth);
                    std::mem::swap(&mut bxd, &mut bnxd);
                    std::mem::swap(&mut bthd, &mut bnthd);
                }

                // Finalize step + Gymnasium v5 healthy reward
                dispatch2(&mut enc, &device, &bgl2, &p_nstep, &uniform, &bstep, &bdone, &bnstep, GROUPS);
                dispatch1(&mut enc, &device, &bgl1, &p_failed, &uniform, &bth, &b_failed, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_hcodes, &uniform, &bdone, &b_failed, &b_hcodes, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_hrews, &uniform, &bdone, &b_failed, &b_hrews, GROUPS);
                enc.copy_buffer_to_buffer(&b_hcodes, 0, &bhcodes_log, off, lane_bytes);
                enc.copy_buffer_to_buffer(&b_hrews, 0, &bhrews_log, off, lane_bytes);
                dispatch2(&mut enc, &device, &bgl2, &p_ndone0, &uniform, &b_failed, &bnstep, &b_ndone0, GROUPS);
                dispatch2(&mut enc, &device, &bgl2, &p_ordone, &uniform, &bdone, &b_ndone0, &bndone, GROUPS);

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

        let fx_out = read_buf(&device, &queue, &bx, N);
        let fth_out = read_buf(&device, &queue, &bth, N);
        let fxd_out = read_buf(&device, &queue, &bxd, N);
        let fthd_out = read_buf(&device, &queue, &bthd, N);
        let fstep_out = read_buf(&device, &queue, &bstep, N);
        let fdone_out = read_buf(&device, &queue, &bdone, N);
        let rcodes_all = read_buf(&device, &queue, &brcodes_log, total_steps_u32);
        let rews_all = read_buf(&device, &queue, &brews_log, total_steps_u32);
        let hcodes_all = read_buf(&device, &queue, &bhcodes_log, total_steps_u32);
        let hrews_all = read_buf(&device, &queue, &bhrews_log, total_steps_u32);

        // Compare every single one of the 4,096,000 (step, lane) rewards (both active
        // and Gymnasium v5 healthy) and all 4096 final states bit-for-bit against CPU.
        let mut cpu_states: Vec<CpuState> = (0..N)
            .map(|i| CpuState {
                x: x0[i],
                th: th0[i],
                xd: xd0[i],
                thd: thd0[i],
                step: step0[i],
                done: done0[i],
            })
            .collect();
        let mut gpu_ret_u32 = vec![0u32; N];
        let mut gpu_ret_f32 = vec![0.0f32; N];
        let mut gpu_v5_u32 = vec![0u32; N];
        let mut gpu_v5_f32 = vec![0.0f32; N];
        let mut cpu_ret_u32 = vec![0u32; N];
        let mut cpu_ret_f32 = vec![0.0f32; N];
        let mut cpu_v5_u32 = vec![0u32; N];
        let mut cpu_v5_f32 = vec![0.0f32; N];

        for t in 0..(HORIZON as usize) {
            let base = t * N;
            for i in 0..N {
                let ca = policy_u32(cpu_states[i].x, cpu_states[i].th, cpu_states[i].xd, cpu_states[i].thd);
                let (cns, crc, crf, chc, chf) = ref_step(cpu_states[i], ca);
                let grc = rcodes_all[base + i];
                let grf_bits = rews_all[base + i];
                let ghc = hcodes_all[base + i];
                let ghf_bits = hrews_all[base + i];
                assert_eq!(grc, crc, "step {t} lane {i} active reward code mismatch");
                assert_eq!(grf_bits, crf.to_bits(), "step {t} lane {i} active reward f32 bits mismatch");
                assert_eq!(ghc, chc, "step {t} lane {i} healthy reward code mismatch");
                assert_eq!(ghf_bits, chf.to_bits(), "step {t} lane {i} healthy reward f32 bits mismatch");
                gpu_ret_u32[i] += grc;
                gpu_ret_f32[i] += f32::from_bits(grf_bits);
                gpu_v5_u32[i] += ghc;
                gpu_v5_f32[i] += f32::from_bits(ghf_bits);
                cpu_ret_u32[i] += crc;
                cpu_ret_f32[i] += crf;
                cpu_v5_u32[i] += chc;
                cpu_v5_f32[i] += chf;
                cpu_states[i] = cns;
            }
        }

        for i in 0..N {
            assert_eq!(fx_out[i], cpu_states[i].x, "lane {i} final x mismatch");
            assert_eq!(fth_out[i], cpu_states[i].th, "lane {i} final th mismatch");
            assert_eq!(fxd_out[i], cpu_states[i].xd, "lane {i} final xd mismatch");
            assert_eq!(fthd_out[i], cpu_states[i].thd, "lane {i} final thd mismatch");
            assert_eq!(fstep_out[i], cpu_states[i].step, "lane {i} final step mismatch");
            assert_eq!(fdone_out[i], cpu_states[i].done, "lane {i} final done mismatch");
            assert_eq!(fdone_out[i], 1, "lane {i} did not terminate by horizon 1000");
            assert_eq!(gpu_ret_u32[i], cpu_ret_u32[i], "lane {i} active return u32 mismatch");
            assert_eq!(gpu_ret_f32[i].to_bits(), cpu_ret_f32[i].to_bits(), "lane {i} active return f32 bits mismatch");
            assert_eq!(gpu_v5_u32[i], cpu_v5_u32[i], "lane {i} healthy return u32 mismatch");
            assert_eq!(gpu_v5_f32[i].to_bits(), cpu_v5_f32[i].to_bits(), "lane {i} healthy return f32 bits mismatch");
        }

        let zd_survived = (0..1024).filter(|&i| gpu_ret_u32[i] == HORIZON && gpu_v5_u32[i] == HORIZON).count();
        let drift_survived = (1024..2048).filter(|&i| gpu_ret_u32[i] == HORIZON && gpu_v5_u32[i] == HORIZON).count();
        let gym_survived = (2048..3584).filter(|&i| gpu_ret_u32[i] == HORIZON && gpu_v5_u32[i] == HORIZON).count();
        let oob_immediate = (3584..3840).filter(|&i| gpu_ret_u32[i] == 1 && gpu_v5_u32[i] == 0).count();
        let challenge_survived = (3840..4096).filter(|&i| gpu_ret_u32[i] == HORIZON && gpu_v5_u32[i] == HORIZON).count();

        println!("ROLLOUT_4096_BITEXACT_OK gpu_elapsed_ms={}", gpu_elapsed.as_millis());
        println!("ZERODRIFT_SURVIVED={zd_survived}/1024");
        println!("ORBIT_DRIFT_SURVIVED={drift_survived}/1024");
        println!("GYM_BOX_SURVIVED={gym_survived}/1536");
        println!("OOB_IMMEDIATE_TERM={oob_immediate}/256");
        println!("CHALLENGE_SURVIVED={challenge_survived}/256");
    }
    """
  end
end
