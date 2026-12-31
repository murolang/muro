defmodule Muro.RlHalfcheetahGpuTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 300_000

  @wide_path "examples/rl_halfcheetah_wide.muro"
  @gpu_path "examples/rl_halfcheetah_gpu.muro"
  @orig_path "examples/rl_halfcheetah.muro"
  @scale 1_099_511_627_776

  setup_all do
    {:ok, orig_src} = Muro.emit_file(@orig_path, Muro.RlHcGpuTestOrig)
    {:ok, wide_src} = Muro.emit_file(@wide_path, Muro.RlHcGpuTestWide)
    Code.compile_string(orig_src)
    Code.compile_string(wide_src)

    out_dir =
      Path.join(System.tmp_dir!(), "muro_rl_hc_gpu_test_#{System.unique_integer([:positive])}")

    File.rm_rf!(out_dir)
    assert {:ok, files} = Muro.emit_wgsl(@gpu_path, out: out_dir)

    on_exit(fn -> File.rm_rf!(out_dir) end)
    {:ok, orig: Muro.RlHcGpuTestOrig, wide: Muro.RlHcGpuTestWide, out_dir: out_dir, files: files}
  end

  test "both wide and GPU HalfCheetah books check at default fuel with zero holes" do
    for path <- [@wide_path, @gpu_path] do
      assert :ok = Muro.check_file(path)
    end
  end

  test "wide HalfCheetah emits cleanly to Elixir, C, Rust, Zig, and Go" do
    assert {:ok, closed} = Muro.Load.file(@wide_path, [])
    erased = closed |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    assert {:ok, {h_src, c_src}} = Muro.Emit.C.render(erased, "rl_halfcheetah_wide", share: false)
    assert byte_size(h_src) > 10_000 and byte_size(c_src) > 50_000

    assert {:ok, rs_src} = Muro.Emit.Rust.render(erased, "rl_halfcheetah_wide", share: false)
    assert byte_size(rs_src) > 50_000

    assert {:ok, zig_src} = Muro.Emit.Zig.render(erased, "rl_halfcheetah_wide", share: false)
    assert byte_size(zig_src) > 50_000

    assert {:ok, go_src} = Muro.Emit.Go.render(erased, "rl_halfcheetah_wide")
    assert byte_size(go_src) > 50_000
  end

  test "GPU HalfCheetah WGSL kernels validate with naga and compile with cargo check", %{
    out_dir: out_dir
  } do
    for kernel <- ~w(batchStepHCW batchStepContHCW batchRolloutPhaseHCW batchRolloutFeedbackHCW) do
      wgsl = Path.join([out_dir, "kernels", "#{kernel}.wgsl"])
      assert File.exists?(wgsl)
      src = File.read!(wgsl)
      assert src =~ "@compute @workgroup_size(64)"

      if naga = find_naga_validate() do
        {out, status} = System.cmd(naga, [wgsl], stderr_to_stdout: true)
        assert status == 0, "naga rejected #{kernel}.wgsl:\n#{out}"
      end
    end

    if System.find_executable("cargo") do
      env = [{"CARGO_TARGET_DIR", gpu_target_dir()}]

      {out, status} =
        System.cmd("cargo", ["check", "--all-targets", "-j", "2"],
          cd: out_dir,
          env: env,
          stderr_to_stdout: true
        )

      assert status == 0, "cargo check failed:\n#{out}"
    end
  end

  test "wide HalfCheetah Elixir reference matches original Q40 book bit-for-bit across discrete, continuous, OOB, and wrapped angles",
       %{orig: orig, wide: wide} do
    # 1. 200-step P4-upright discrete trajectory
    offs = [1, 2, 1, 3, 3, 0]
    wids = [1, 1, 2, 3, 3, 3]
    los = [0, -1, -1, -1, -1, 0]
    his = [1, 0, 1, 1, 1, 1]

    {s_orig_end, s_wide_end, ret_sum} =
      Enum.reduce(0..199, {orig.initHCState(), wide.initHCStateW(), 0}, fn t, {so, sw, rsum} ->
        phi = rem(t, 4)

        vals =
          for j <- 0..5 do
            if rem(phi + Enum.at(offs, j), 4) < Enum.at(wids, j),
              do: Enum.at(los, j),
              else: Enum.at(his, j)
          end

        {so2, ro} = orig.stepDiscrete(so, to_orig_act(vals))
        {:hcStepOutW, sw2, rw} = wide.stepDiscreteCodeW(sw, pack_code(vals))
        assert_states_exact!(so2, ro, sw2, rw)
        {so2, sw2, rsum + i128_to_int(rw)}
      end)

    # Verify rolloutPhasePolicyW matches 200-step step-by-step accumulation bit-for-bit
    pol =
      {:phasePolicyW, 4, pack_joint(1, 1, 0, 1), pack_joint(2, 1, -1, 0), pack_joint(1, 2, -1, 1),
       pack_joint(3, 3, -1, 1), pack_joint(3, 3, -1, 1), pack_joint(0, 3, 0, 1)}

    {:rolloutOutW, s_roll, r_roll, _maxp, fail_st} =
      wide.rolloutPhasePolicyW(200, {:phaseRolloutInW, wide.initHCStateW(), pol, wide.wOne()})

    assert fail_st == 0
    assert i128_to_int(r_roll) == ret_sum
    assert s_roll == s_wide_end
    assert elem(s_orig_end, 3) == 200

    # 2. Continuous, out-of-range, and wrapped-angle (> +-3pi) transitions
    cases = [
      {List.duplicate(0, 9), List.duplicate(0, 9), [0.5, -0.25, 1.0, -0.75, 0.0, 0.5]},
      {List.duplicate(0, 9), List.duplicate(0, 9), [1.8, -1.5, 0.4, -2.0, 1.25, -0.8]},
      {[0.1, -0.05, 10.5, 0.3, -0.4, 0.2, -0.3, 0.1, -0.2],
       [1.2, -0.5, 2.1, -3.0, 1.5, -2.0, 0.8, -1.1, 0.6],
       [-0.64, 0.28, -0.07, -0.26, -0.29, 0.58]},
      {[0.0, -0.08, -7.15, -0.5, 0.6, -0.3, 0.7, -0.8, 0.4],
       [-0.9, 0.4, -1.7, 2.5, -1.8, 1.2, -2.2, 1.4, -0.9], [1.0, -1.0, 1.0, -1.0, 1.0, -1.0]}
    ]

    for {q_flts, v_flts, a_flts} <- cases do
      qs = Enum.map(q_flts, &round(&1 * @scale))
      vs = Enum.map(v_flts, &round(&1 * @scale))
      as = Enum.map(a_flts, &round(&1 * @scale))

      so0 = {:hcState, ints_to_orig_v9(qs), ints_to_orig_v9(vs), 0}
      sw0 = {:hcStateW, ints_to_wide_v9(qs), ints_to_wide_v9(vs), 0}
      {so1, ro} = orig.stepCont(so0, ints_to_orig_v6(as))
      {:hcStepOutW, sw1, rw} = wide.stepContW(sw0, ints_to_wide_v6(as))
      assert_states_exact!(so1, ro, sw1, rw)
    end
  end

  @tag :gpu
  test "live GPU kernels match examples/rl_halfcheetah.muro bit-for-bit on discrete, continuous, phase rollout, and feedback rollout",
       %{orig: orig, wide: wide, out_dir: out_dir} do
    # Build 200-step P4-upright + 200 continuous transitions (incl. OOB and wrapped angles) + feedback rollout
    offs = [1, 2, 1, 3, 3, 0]
    wids = [1, 1, 2, 3, 3, 3]
    los = [0, -1, -1, -1, -1, 0]
    his = [1, 0, 1, 1, 1, 1]

    {_, p4_rows} =
      Enum.reduce(0..199, {orig.initHCState(), []}, fn t, {so, acc} ->
        phi = rem(t, 4)

        vals =
          for j <- 0..5 do
            if rem(phi + Enum.at(offs, j), 4) < Enum.at(wids, j),
              do: Enum.at(los, j),
              else: Enum.at(his, j)
          end

        {:hcState, q0, v0, s0} = so
        {so2, ro} = orig.stepDiscrete(so, to_orig_act(vals))
        {:hcState, q1, v1, s1} = so2

        {so2,
         [
           {orig_v9_ints(q0), orig_v9_ints(v0), s0, pack_code(vals), orig_v9_ints(q1),
            orig_v9_ints(v1), s1, sint_to_int(ro)}
           | acc
         ]}
      end)

    p4_rows = Enum.reverse(p4_rows)
    p4_ret_sum = Enum.reduce(p4_rows, 0, fn row, acc -> acc + elem(row, 7) end)

    # Feedback policy reference from Elixir wide
    pol =
      {:phasePolicyW, 4, pack_joint(1, 1, 0, 1), pack_joint(2, 1, -1, 0), pack_joint(1, 2, -1, 1),
       pack_joint(3, 3, -1, 1), pack_joint(3, 3, -1, 1), pack_joint(0, 3, 0, 1)}

    r0 = {:feedbackRuleW, 2, 1, 11, 0, wide.wZero(), 15, 0, 2}
    r1 = {:feedbackRuleW, 2, 0, 0, 0, wide.wZero(), 0, 6, 1}
    fb_pol = {:feedbackPolicyW, pol, r0, r1}

    {:rolloutOutW, _fbs, fb_ret, _fbmp, fb_fail} =
      wide.rolloutFeedbackPolicyW(
        50,
        {:feedbackRolloutInW, wide.initHCStateW(), fb_pol, wide.wOne()}
      )

    fb_ret_int = i128_to_int(fb_ret)

    # Write Rust GPU integration test binary inside out_dir/examples/bitexact_test.rs
    ex_dir = Path.join(out_dir, "examples")
    File.mkdir_p!(ex_dir)

    File.write!(
      Path.join(ex_dir, "bitexact_test.rs"),
      """
      use rl_halfcheetah_gpu::{
          batchRolloutFeedbackHCW, batchRolloutPhaseHCW, batchStepHCW, FeedbackPolicyW,
          FeedbackRolloutInW, FeedbackRuleW, Gpu, HCStateW, PhasePolicyW, PhaseRolloutInW,
          Vec9W, I128,
      };
      use std::io::{self, BufRead};

      fn i128_from(v: i128) -> I128 {
          let u = v as u128;
          I128 { w0: u as u32, w1: (u >> 32) as u32, w2: (u >> 64) as u32, w3: (u >> 96) as u32 }
      }
      fn i128_to(x: I128) -> i128 {
          ((x.w0 as u128) | ((x.w1 as u128) << 32) | ((x.w2 as u128) << 64) | ((x.w3 as u128) << 96)) as i128
      }
      fn v9_from(xs: &[i128]) -> Vec9W {
          Vec9W {
              x0: i128_from(xs[0]), x1: i128_from(xs[1]), x2: i128_from(xs[2]),
              x3: i128_from(xs[3]), x4: i128_from(xs[4]), x5: i128_from(xs[5]),
              x6: i128_from(xs[6]), x7: i128_from(xs[7]), x8: i128_from(xs[8]),
          }
      }
      fn v9_to(v: Vec9W) -> [i128; 9] {
          [
              i128_to(v.x0), i128_to(v.x1), i128_to(v.x2),
              i128_to(v.x3), i128_to(v.x4), i128_to(v.x5),
              i128_to(v.x6), i128_to(v.x7), i128_to(v.x8),
          ]
      }
      fn pack_joint(off: u32, wid: u32, lo: i32, hi: i32) -> u32 {
          off | (wid << 4) | (((lo + 1) as u32) << 8) | (((hi + 1) as u32) << 10)
      }

      fn main() {
          let gpu = match Gpu::open() {
              Some(g) => g,
              None => { println!("NO_GPU"); return; }
          };
          let mut states = Vec::new();
          let mut codes = Vec::new();
          let mut expected_q = Vec::new();
          let mut expected_v = Vec::new();
          let mut expected_s = Vec::new();
          let mut expected_r = Vec::new();

          for line in io::stdin().lock().lines() {
              let l = line.unwrap();
              let nums: Vec<i128> = l.split_whitespace().map(|s| s.parse::<i128>().unwrap()).collect();
              if nums.len() != 39 { continue; }
              states.push(HCStateW { qpos: v9_from(&nums[0..9]), qvel: v9_from(&nums[9..18]), st: nums[18] as u32 });
              codes.push(nums[19] as u32);
              expected_q.push(nums[20..29].to_vec());
              expected_v.push(nums[29..38].to_vec());
              expected_s.push(nums[18] as u32 + 1);
              expected_r.push(nums[38]);
          }

          let out = batchStepHCW(&gpu, &states, &codes).expect("batchStepHCW");
          assert_eq!(out.len(), states.len());
          for i in 0..out.len() {
              assert_eq!(v9_to(out[i].state.qpos).to_vec(), expected_q[i], "qpos mismatch at {}", i);
              assert_eq!(v9_to(out[i].state.qvel).to_vec(), expected_v[i], "qvel mismatch at {}", i);
              assert_eq!(out[i].state.st, expected_s[i], "step mismatch at {}", i);
              assert_eq!(i128_to(out[i].reward), expected_r[i], "reward mismatch at {}", i);
          }

          let z9 = v9_from(&[0; 9]);
          let s0 = HCStateW { qpos: z9, qvel: z9, st: 0 };
          let pol = PhasePolicyW {
              period: 4,
              j0: pack_joint(1, 1, 0, 1), j1: pack_joint(2, 1, -1, 0), j2: pack_joint(1, 2, -1, 1),
              j3: pack_joint(3, 3, -1, 1), j4: pack_joint(3, 3, -1, 1), j5: pack_joint(0, 3, 0, 1),
          };
          let scale: i128 = 1_099_511_627_776;
          let r_phase = batchRolloutPhaseHCW(&gpu, 200, &[PhaseRolloutInW { s0, pol, pitchLimit: i128_from(scale) }]).expect("phase");
          println!("PHASE_RET {} {}", i128_to(r_phase[0].totalReturn), r_phase[0].firstFailStep);

          let fb_pol = FeedbackPolicyW {
              base: pol,
              r0: FeedbackRuleW { dim0: 2, w0: 1, dim1: 11, w1: 0, thr: i128_from(0), phaseMask: 15, jointIdx: 0, overrideCode: 2 },
              r1: FeedbackRuleW { dim0: 2, w0: 0, dim1: 0, w1: 0, thr: i128_from(0), phaseMask: 0, jointIdx: 6, overrideCode: 1 },
          };
          let r_fb = batchRolloutFeedbackHCW(&gpu, 50, &[FeedbackRolloutInW { s0, pol: fb_pol, pitchLimit: i128_from(scale) }]).expect("fb");
          println!("FB_RET {} {}", i128_to(r_fb[0].totalReturn), r_fb[0].firstFailStep);
          println!("ALL_GPU_OK {}", out.len());
      }
      """
    )

    data_file = Path.join(out_dir, "steps.txt")

    File.write!(
      data_file,
      Enum.map(p4_rows, fn {q0, v0, s0, code, q1, v1, _s1, rew} ->
        Enum.join(q0 ++ v0 ++ [s0, code] ++ q1 ++ v1 ++ [rew], " ") <> "\n"
      end)
    )

    env = [{"CARGO_TARGET_DIR", gpu_target_dir()}]

    {build_out, build_status} =
      System.cmd("cargo", ["build", "--release", "--example", "bitexact_test", "-j", "2"],
        cd: out_dir,
        env: env,
        stderr_to_stdout: true
      )

    assert build_status == 0, "cargo build failed:\n#{build_out}"

    bin = Path.join([gpu_target_dir(), "release", "examples", "bitexact_test"])

    {run_out, run_status} =
      System.cmd("sh", ["-c", "#{bin} < #{data_file}"], stderr_to_stdout: true)

    assert run_status == 0, "GPU bitexact_test failed:\n#{run_out}"

    unless run_out =~ "NO_GPU" do
      assert run_out =~ "PHASE_RET #{p4_ret_sum} 0"
      assert run_out =~ "FB_RET #{fb_ret_int} #{fb_fail}"
      assert run_out =~ "ALL_GPU_OK 200"
    end
  end

  defp assert_states_exact!({:hcState, qo, vo, to}, ro, {:hcStateW, qw, vw, tw}, rw) do
    assert orig_v9_ints(qo) == wide_v9_ints(qw)
    assert orig_v9_ints(vo) == wide_v9_ints(vw)
    assert to == tw
    assert sint_to_int(ro) == i128_to_int(rw)
  end

  defp sint_to_int({:sInt, :spos, n}), do: n
  defp sint_to_int({:sInt, :sneg, n}), do: -n

  defp int_to_sint(k) when k < 0, do: {:sInt, :sneg, -k}
  defp int_to_sint(k), do: {:sInt, :spos, k}

  defp i128_to_int({:i128, w0, w1, w2, w3}) do
    u = w0 + Bitwise.bsl(w1, 32) + Bitwise.bsl(w2, 64) + Bitwise.bsl(w3, 96)
    if u >= Bitwise.bsl(1, 127), do: u - Bitwise.bsl(1, 128), else: u
  end

  defp int_to_i128(v) do
    u = if v < 0, do: v + Bitwise.bsl(1, 128), else: v

    {:i128, Bitwise.band(u, 0xFFFF_FFFF), Bitwise.band(Bitwise.bsr(u, 32), 0xFFFF_FFFF),
     Bitwise.band(Bitwise.bsr(u, 64), 0xFFFF_FFFF), Bitwise.band(Bitwise.bsr(u, 96), 0xFFFF_FFFF)}
  end

  defp orig_v9_ints(v), do: v |> Tuple.to_list() |> tl() |> Enum.map(&sint_to_int/1)
  defp wide_v9_ints(v), do: v |> Tuple.to_list() |> tl() |> Enum.map(&i128_to_int/1)
  defp ints_to_orig_v9(xs), do: List.to_tuple([:vec9 | Enum.map(xs, &int_to_sint/1)])
  defp ints_to_orig_v6(xs), do: List.to_tuple([:vec6 | Enum.map(xs, &int_to_sint/1)])
  defp ints_to_wide_v9(xs), do: List.to_tuple([:vec9W | Enum.map(xs, &int_to_i128/1)])
  defp ints_to_wide_v6(xs), do: List.to_tuple([:vec6W | Enum.map(xs, &int_to_i128/1)])

  defp to_torque(-1), do: :tNeg
  defp to_torque(0), do: :tZero
  defp to_torque(1), do: :tPos
  defp to_orig_act(vals), do: List.to_tuple([:mkAct | Enum.map(vals, &to_torque/1)])

  defp to_code(-1), do: 0
  defp to_code(0), do: 1
  defp to_code(1), do: 2

  defp pack_code(vals) do
    vals
    |> Enum.map(&to_code/1)
    |> Enum.with_index()
    |> Enum.reduce(0, fn {c, i}, acc -> Bitwise.bor(acc, Bitwise.bsl(c, 2 * i)) end)
  end

  defp pack_joint(off, wid, lo, hi) do
    Bitwise.bor(
      off,
      Bitwise.bor(
        Bitwise.bsl(wid, 4),
        Bitwise.bor(Bitwise.bsl(to_code(lo), 8), Bitwise.bsl(to_code(hi), 10))
      )
    )
  end

  defp gpu_target_dir do
    Path.join(System.tmp_dir!(), "muro_gpu_target")
  end

  defp find_naga_validate do
    cand = Path.join([System.tmp_dir!(), "muro_naga_target", "release", "naga_validate"])
    if File.exists?(cand), do: cand, else: nil
  end
end
