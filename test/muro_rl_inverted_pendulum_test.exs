defmodule Muro.RlInvertedPendulumTest do
  use ExUnit.Case, async: false

  import Bitwise

  @moduletag timeout: 180_000

  @env_path "examples/rl_inverted_pendulum.muro"
  @policy_path "examples/rl_inverted_pendulum_policy.muro"

  @kernels ~w(
    batchInitConst batchInitFpZero batchInitZeroU32
    batchPolThM2Thd batchPolBit0 batchPolM6XM2Thd batchPolBit1a batchPolBit1b
    batchPolBit1 batchPol8ThPThd batchPolBit2 batchPolCode01 batchPolCode
    batchActionForce batchForce16 batchDamp16Sub batchCent16 batchFpAdd
    batchRth batchRthCosP batchXAccNum batchRxCosP16 batchThAccNum
    batchApplyInvRatio batchStepDelta batchMidVel batchRailHit
    batchClampX batchClampXd batchNextStep batchPhysFailed batchNextDone
    batchOrDone batchRewardCodes batchRewards
    batchHealthyRewardCodes batchHealthyRewards
  )

  # Q11 biased U32 fixed-point constants matching examples/rl_inverted_pendulum.muro.
  @scale 2048
  @bias 1_048_576
  @p16_fp 193
  @pg_fp 30_248
  @j16_d0_fp 2742
  @p16_d0_fp 6446
  @p_d0_fp 403
  @m_d0_fp 4145
  @c_d1_fp 607
  @f_gain16_fp 12_800
  @damp16_fp 128
  @inv_6 341
  @tau 41
  @x_lim 2048
  @x_hi @bias + @x_lim
  @x_lo @bias - @x_lim
  @th_th 409
  @u_max 6144
  @u_hi @bias + @u_max
  @u_lo @bias - @u_max
  @horizon 1000

  @f32_zero 0x00000000
  @f32_one 0x3F800000

  # Exact MuJoCo inverted_pendulum.xml capsule+cylinder parameters for float64 RK4 reference.
  @m_c 10.471975511965978
  @m_p 5.01858536025763
  @l_p 0.3
  @i_p 0.18874906558517545
  @m_tot @m_c + @m_p
  @p_ml @m_p * @l_p
  @j_pole @i_p + @m_p * @l_p * @l_p
  @g_mj 9.81

  test "rl_inverted_pendulum.muro and rl_inverted_pendulum_policy.muro check with zero axioms and prove all key theorems" do
    assert Muro.check_file(@env_path) == :ok
    assert Muro.Check.axiom_lines() == []

    assert Muro.check_file(@policy_path) == :ok
    assert Muro.Check.axiom_lines() == []

    assert {:ok, env_parsed} = Muro.Parser.parse(File.read!(@env_path))
    assert {:ok, pol_parsed} = Muro.Parser.parse(File.read!(@policy_path))

    refute Enum.any?(env_parsed, &(&1[:kind] == :axiom))
    refute Enum.any?(pol_parsed, &(&1[:kind] == :axiom))
    refute has_hole?(env_parsed)
    refute has_hole?(pol_parsed)

    for name <- ~w(
          sin-mag-le-id sin-mag-bounded cos-mag-bounded
          denom-positive denom-nonzero inv-ratio-bounded
          cos-taylor-rem-bound sin-taylor-rem-bound inv-ratio-rem-bound
          done-absorbing-exact rail-x-bounded rail-xd-le-self rail-xd-zero-same-sign
          substep-rail-xd-bound substep1-bounds step-survive-valid
          step-preserves-bounds-or-done step-next-in-envelope
          biased-add-no-overflow biased-sub-no-overflow fp-from-sign-mag-no-overflow
          sin-corr-le-m trig-ops-no-overflow-u32 step-muls-no-overflow-u32
          pol-thM2Thd-no-overflow-u32 pol-m6xM2Thd-no-overflow-u32 pol-8ThPThd-no-overflow-u32
          policy-sums-no-overflow-u32 thd-sq-no-overflow-u32 thd-sq-no-overflow-u64
          step-done-binary-exact step-done-binary-u32
          step-reward-bounded-exact step-reward-v5-bounded-exact
          v5-reward-eq-active-when-upright
          reward-code-binary-u32 healthy-reward-code-binary-u32
          horizon-terminates horizon-1000-done
          gmap-lane gzip-lane ggen-lane
          batch-init-const-lane batch-init-fpzero-lane batch-init-zero-u32-lane
          batch-reset-lane batch-policy-lane
          batch-action-force-lane batch-force16-lane batch-damp16-sub-lane
          batch-cent16-lane batch-fpadd-lane batch-rth-lane batch-rth-cosp-lane
          batch-xacc-num-lane batch-rx-cosp16-lane batch-thacc-num-lane
          batch-apply-invratio-lane batch-delta-lane batch-midvel-lane
          batch-rail-hit-lane batch-clamp-x-lane batch-clamp-xd-lane
          batch-next-step-lane batch-phys-failed-lane batch-next-done-lane
          batch-or-done-lane batch-reward-code-lane batch-healthy-reward-code-lane
          batch-reward-exact-lane batch-substep-lane batch-finalize-step-lane
          batch-step-force-lane batch-step-lane batch-closed-loop-lane
        ) do
      defn = Enum.find(env_parsed, &(&1[:name] == name))
      assert %{mode: :evidence, body: body} = defn, "missing #{name} in #{@env_path}"
      assert body != nil
    end

    for name <- ~w(
          bit0-tie-zero bit1a-tie-zero bit1b-tie-zero bit2-tie-zero
          policy-origin-act0 bit0-biased-exact bit1a-biased-exact
          bit1b-biased-exact bit2-biased-exact policy-biased-exact
          batch-policy-agrees-exact
          orbit-phaseA-kin orbit-phaseB-zero-kin orbit-phaseB-drift-kin
          orbit-phaseA-policy orbit-phaseB-policy
          zero-drift-step2-A zero-drift-step2-B
          zero-drift-never-falls-phaseA zero-drift-never-falls-phaseB zero-drift-never-falls
          zero-drift-cycle-A zero-drift-cycle-B drift-cycle-A drift-cycle-B
          zero-drift-survives-1000 orbit-4d-survives-1000
          stepPolicyU32-done-persists rolloutU32N-done-persists u32-done-zero-prefix
          u32-origin-survives-999 u32-origin-1000-done
          u32-corner-pppp-survives-999 u32-corner-mmmm-survives-999
          u32-corner-pmpm-survives-999 u32-corner-mpmp-survives-999
          dom-to-pointwise pointwise-to-dom
          concrete-orbit-return-1000 concrete-orbit-dominates-all concrete-orbit-dominates-sum
          concrete-zero-drift-return-1000 concrete-zero-drift-dominates-all
          concrete-orbit-v5-return-1000 concrete-orbit-v5-dominates-all
          concrete-orbit-v5-dominates-sum
          abs-section inverted-pendulum-abstraction
          policy-factors-through-abs abs-reward-preserves
          q-coindHomo abs-homo-trans abs-homo-reward
          abs-homo-value-bisim abs-homo-actionValue-bisim
          lift-quotient-coindHomo abs-coindHomo abs-coinductiveHomomorphism
          abs-policy-is-top abs-policy-cshrl-optimal
          abs-policy-subsumes-partial-sum abs-policy-dominates-all-policies
          abs-policy-dominates-returns-sum abs-policy-1000-return
          concrete-zero-drift-proj-qsafe concrete-orbit-proj-qsafe
          concrete-orbit-reward-matches-abs concrete-orbit-v5-reward-matches-abs
        ) do
      defn = Enum.find(pol_parsed, &(&1[:name] == name))
      assert %{mode: :evidence, body: body} = defn, "missing #{name} in #{@policy_path}"
      assert body != nil
    end
  end

  test "WGSL emission produces 37 valid shaders accepted by naga with no invalid identifiers" do
    env_dir = tmp("env_wgsl")
    assert {:ok, env_paths} = Muro.emit_wgsl(@env_path, out: env_dir)
    env_wgsl = Enum.filter(env_paths, &String.ends_with?(&1, ".wgsl"))

    assert env_wgsl |> Enum.map(&Path.basename/1) |> Enum.sort() ==
             Enum.sort(Enum.map(@kernels, &(&1 <> ".wgsl")))

    pol_dir = tmp("pol_wgsl")
    assert {:ok, pol_paths} = Muro.emit_wgsl(@policy_path, out: pol_dir)
    pol_wgsl = Enum.filter(pol_paths, &String.ends_with?(&1, ".wgsl"))

    assert pol_wgsl |> Enum.map(&Path.basename/1) |> Enum.sort() ==
             Enum.sort(Enum.map(@kernels, &(&1 <> ".wgsl")))

    rewards_src = File.read!(Path.join(pol_dir, "kernels/batchRewards.wgsl"))
    assert rewards_src =~ "array<f32>"
    assert rewards_src =~ "bitcast<f32>(0x3F800000u)"
    assert rewards_src =~ "bitcast<f32>(0x00000000u)"

    healthy_src = File.read!(Path.join(pol_dir, "kernels/batchHealthyRewards.wgsl"))
    assert healthy_src =~ "array<f32>"
    assert healthy_src =~ "bitcast<f32>(0x3F800000u)"
    assert healthy_src =~ "bitcast<f32>(0x00000000u)"

    pol_bit0_src = File.read!(Path.join(pol_dir, "kernels/batchPolBit0.wgsl"))
    assert pol_bit0_src =~ "@workgroup_size(64)"
    assert pol_bit0_src =~ "var<storage, read>"

    lib_src = File.read!(Path.join(pol_dir, "src/lib.rs"))

    for fn_name <- @kernels do
      assert lib_src =~ "pub fn #{fn_name}(", "missing #{fn_name} in src/lib.rs"
    end

    refute lib_src =~ "unsafe"

    all_wgsl = env_wgsl ++ pol_wgsl

    for file <- all_wgsl do
      src = File.read!(file)
      assert src =~ "@workgroup_size(64)"
      assert_valid_wgsl_idents!(src, file)
    end

    root = Path.expand("test/support/naga_validate")

    {out, status} =
      System.cmd(
        "cargo",
        ["run", "--quiet", "--release", "--locked", "--" | all_wgsl],
        cd: root,
        stderr_to_stdout: true
      )

    assert status == 0, out
  end

  test "CPU evaluator agrees bit-for-bit with Q11 reference across all 37 batched kernels and stays close to float64 RK4" do
    env_funs = eval_image(@env_path)
    pol_funs = eval_image(@policy_path)

    # Lanes in Gymnasium order (x, th, xd, thd, step, done) covering:
    # origin (all 4 ties == 0), individual strict ties & -1 flips, ZeroDriftOrbit4D
    # Phase A & B, OrbitRegion4D Drift Phase A & B, Gymnasium [-0.01, 0.01]^4 corners,
    # rigid rail hit (+1 outward & -1 outward), horizon 999 -> 1000, angle failure, done = 1.
    lanes = [
      {0, 0, 0, 0, 0, 0},
      # L0 = -5*xd - 2*thd + th: tie at 0 vs -1
      {0, 0, 2, -5, 0, 0},
      {0, -1, 2, -5, 0, 0},
      # L1a = -6*x - 2*thd + xd and L1b = -7*x - 2*thd + th: tie vs strict flip
      {10, 70, 60, 0, 0, 0},
      {10, 69, 59, 0, 0, 0},
      # L2 = -8*th - thd + x: tie at 0 vs -1
      {80, 10, 0, 0, 0, 0},
      {79, 10, 0, 0, 0, 0},
      # ZeroDriftOrbit4D Phase A & Phase B
      {0, -1, 746, -1760, 0, 0},
      {0, 0, -731, 1758, 0, 0},
      # OrbitRegion4D Drift Phase A & Phase B
      {-502, -1, 760, -1760, 0, 0},
      {209, 0, -717, 1758, 0, 0},
      # Gymnasium reset corners (+-20 ~= +-0.00977)
      {20, 20, 20, 20, 0, 0},
      {-20, -20, -20, -20, 0, 0},
      # Rigid rail clamp (+1.0 m outward velocity zeroed, -1.0 m outward velocity zeroed)
      {2040, 0, 3000, 0, 5, 0},
      {-2040, 0, -3000, 0, 5, 0},
      # Horizon 999 -> 1000
      {0, -1, 746, -1760, 999, 0},
      # Angle failure (|th| > 409)
      {0, 415, 0, 0, 10, 0},
      # Absorbing done = 1
      {500, -100, 200, -50, 25, 1}
    ]

    xs = Enum.map(lanes, fn {x, _, _, _, _, _} -> encode(x) end)
    ths = Enum.map(lanes, fn {_, th, _, _, _, _} -> encode(th) end)
    xds = Enum.map(lanes, fn {_, _, xd, _, _, _} -> encode(xd) end)
    thds = Enum.map(lanes, fn {_, _, _, thd, _, _} -> encode(thd) end)
    steps = Enum.map(lanes, fn {_, _, _, _, st, _} -> st end)
    dones = Enum.map(lanes, fn {_, _, _, _, _, dn} -> dn end)

    # Init kernels via env_funs.
    assert eval_u32_vec(env_funs, "batchInitFpZero", [{:nat, 6}]) == List.duplicate(@bias, 6)
    assert eval_u32_vec(env_funs, "batchInitZeroU32", [{:nat, 6}]) == List.duplicate(0, 6)

    assert eval_u32_vec(env_funs, "batchInitConst", [{:word, :u32, 42}, {:nat, 4}]) == [
             42,
             42,
             42,
             42
           ]

    # Synthex 3-bit batched policy pipeline (10 kernels).
    th_m2thd = eval_u32_vec(pol_funs, "batchPolThM2Thd", [vec_u32(ths), vec_u32(thds)])
    b0s = eval_u32_vec(pol_funs, "batchPolBit0", [vec_u32(th_m2thd), vec_u32(xds)])
    m6x_m2thd = eval_u32_vec(pol_funs, "batchPolM6XM2Thd", [vec_u32(xs), vec_u32(thds)])
    b1as = eval_u32_vec(pol_funs, "batchPolBit1a", [vec_u32(m6x_m2thd), vec_u32(xds)])
    b1bs = eval_u32_vec(pol_funs, "batchPolBit1b", [vec_u32(th_m2thd), vec_u32(xs)])
    b1s = eval_u32_vec(pol_funs, "batchPolBit1", [vec_u32(b1as), vec_u32(b1bs)])
    e8th_pthd = eval_u32_vec(pol_funs, "batchPol8ThPThd", [vec_u32(ths), vec_u32(thds)])
    b2s = eval_u32_vec(pol_funs, "batchPolBit2", [vec_u32(xs), vec_u32(e8th_pthd)])
    c01s = eval_u32_vec(pol_funs, "batchPolCode01", [vec_u32(b0s), vec_u32(b1s)])
    acts = eval_u32_vec(pol_funs, "batchPolCode", [vec_u32(c01s), vec_u32(b2s)])

    # Check exact strict ties vs flips:
    # Lane 0: origin -> 0
    assert Enum.at(acts, 0) == 0
    # Lane 1: L0 == 0 -> bit0 = 0; Lane 2: L0 == -1 -> bit0 = 1
    assert Enum.at(b0s, 1) == 0
    assert Enum.at(b0s, 2) == 1
    # Lane 3: L1a == 0, L1b == 0 -> bit1 = 0; Lane 4: L1a == -1, L1b == -1 -> bit1 = 1
    assert Enum.at(b1s, 3) == 0
    assert Enum.at(b1s, 4) == 1
    # Lane 5: L2 == 0 -> bit2 = 0; Lane 6: L2 == -1 -> bit2 = 1
    assert Enum.at(b2s, 5) == 0
    assert Enum.at(b2s, 6) == 1

    # Full 2-substep batched physics step via the emitted WGSL kernels.
    us = eval_u32_vec(pol_funs, "batchActionForce", [vec_u32(acts)])
    f16s = eval_u32_vec(pol_funs, "batchForce16", [vec_u32(us)])
    {x1, th1, xd1, thd1} = eval_substep_kernels(pol_funs, xs, ths, xds, thds, dones, f16s)
    {nxs, nths, nxds, nthds} = eval_substep_kernels(pol_funs, x1, th1, xd1, thd1, dones, f16s)

    nsteps = eval_u32_vec(pol_funs, "batchNextStep", [vec_u32(steps), vec_u32(dones)])
    failed = eval_u32_vec(pol_funs, "batchPhysFailed", [vec_u32(nths)])
    ndones0 = eval_u32_vec(pol_funs, "batchNextDone", [vec_u32(failed), vec_u32(nsteps)])
    ndones = eval_u32_vec(pol_funs, "batchOrDone", [vec_u32(dones), vec_u32(ndones0)])
    rcodes = eval_u32_vec(pol_funs, "batchRewardCodes", [vec_u32(dones)])
    rewards_f32 = eval_f32_vec(pol_funs, "batchRewards", [vec_u32(dones)])
    hcodes = eval_u32_vec(pol_funs, "batchHealthyRewardCodes", [vec_u32(dones), vec_u32(failed)])

    hrewards_f32 =
      eval_f32_vec(pol_funs, "batchHealthyRewards", [vec_u32(dones), vec_u32(failed)])

    # Check rigid rail clamp on lanes 13 and 14 after substep 1 (clamped to +-2048
    # with outward xd zeroed) and final bounds after substep 2 (|x| <= 2048).
    assert Enum.at(x1, 13) == @x_hi
    assert Enum.at(xd1, 13) == @bias
    assert Enum.at(x1, 14) == @x_lo
    assert Enum.at(xd1, 14) == @bias
    assert Enum.at(nxs, 13) <= @x_hi
    assert Enum.at(nxs, 14) >= @x_lo

    for {lane, i} <- Enum.with_index(lanes) do
      {xi, thi, xdi, thdi, sti, dni} = lane
      s = {encode(xi), encode(thi), encode(xdi), encode(thdi), sti, dni}
      exp_a = ref_policy_u32(encode(xi), encode(thi), encode(xdi), encode(thdi))

      {exp_nx, exp_nth, exp_nxd, exp_nthd, exp_nst, exp_ndn, exp_rc, exp_rf, exp_hc, exp_hf} =
        ref_step_u32(s, exp_a)

      assert Enum.at(acts, i) == exp_a, "policy mismatch on lane #{i}"
      assert Enum.at(nxs, i) == exp_nx, "nx mismatch on lane #{i}"
      assert Enum.at(nths, i) == exp_nth, "nth mismatch on lane #{i}"
      assert Enum.at(nxds, i) == exp_nxd, "nxd mismatch on lane #{i}"
      assert Enum.at(nthds, i) == exp_nthd, "nthd mismatch on lane #{i}"
      assert Enum.at(nsteps, i) == exp_nst, "nstep mismatch on lane #{i}"
      assert Enum.at(ndones, i) == exp_ndn, "ndone mismatch on lane #{i}"
      assert Enum.at(rcodes, i) == exp_rc, "reward code mismatch on lane #{i}"
      assert Enum.at(rewards_f32, i) == exp_rf, "f32 reward mismatch on lane #{i}"
      assert Enum.at(hcodes, i) == exp_hc, "healthy reward code mismatch on lane #{i}"
      assert Enum.at(hrewards_f32, i) == exp_hf, "f32 healthy reward mismatch on lane #{i}"

      # Verify single-env stepStateU32 via Muro.IR.Eval agrees with batched kernels.
      st_term =
        {:con, "U32State", "u32State",
         [
           {:word, :u32, encode(xi)},
           {:word, :u32, encode(thi)},
           {:word, :u32, encode(xdi)},
           {:word, :u32, encode(thdi)},
           {:word, :u32, sti},
           {:word, :u32, dni}
         ]}

      assert {:ok,
              {:con, "U32State", "u32State",
               [
                 {:word, :u32, ^exp_nx},
                 {:word, :u32, ^exp_nth},
                 {:word, :u32, ^exp_nxd},
                 {:word, :u32, ^exp_nthd},
                 {:word, :u32, ^exp_nst},
                 {:word, :u32, ^exp_ndn}
               ]}} =
               Muro.IR.Eval.call(env_funs, "stepStateU32", [st_term, {:word, :u32, exp_a}],
                 fuel: 8_000_000
               )

      # For interior active upright lanes, verify 1-step agreement against float64 RK4 MuJoCo.
      if dni == 0 and abs(xi) <= 1024 and abs(thi) <= 368 and abs(xdi) <= 4096 and
           abs(thdi) <= 4096 do
        u_real = -3.0 + 6.0 * exp_a / 7.0

        {fx, fth, fxd, fthd} =
          ref_float64_rk4_step(xi / @scale, thi / @scale, xdi / @scale, thdi / @scale, u_real)

        assert abs(decode(exp_nx) / @scale - fx) < 1.0e-3
        assert abs(decode(exp_nth) / @scale - fth) < 1.0e-3
        assert abs(decode(exp_nxd) / @scale - fxd) < 1.0e-2
        assert abs(decode(exp_nthd) / @scale - fthd) < 5.0e-2
      end
    end

    # Verify finite 144-state abstraction operations (project, embed, absPolicy, absToQ).
    sample_abs =
      {:con, "AbsState", "absState",
       [
         {:con, "XBin", "xCore", []},
         {:con, "ThetaBin", "thOrbit", []},
         {:con, "Action", "act0", []},
         {:con, "DoneBin", "dActive", []}
       ]}

    assert {:ok, embedded} = Muro.IR.Eval.call(pol_funs, "embed", [sample_abs], fuel: 4_000_000)

    assert {:ok, ^sample_abs} =
             Muro.IR.Eval.call(pol_funs, "project", [embedded], fuel: 4_000_000)

    assert {:ok, {:con, "Action", "act0", []}} =
             Muro.IR.Eval.call(pol_funs, "absPolicy", [sample_abs], fuel: 4_000_000)

    assert {:ok, {:con, "QState", "qSafe", []}} =
             Muro.IR.Eval.call(pol_funs, "absToQ", [sample_abs], fuel: 4_000_000)
  end

  test "out-of-range discrete actions (a >= 8) apply zero force and out-of-range forces clamp to [-3, 3]" do
    funs = eval_image(@env_path)

    # 1. Discrete OOB codes a >= 8 map to BIAS (0.0 control input).
    oob_actions = [8, 9, 15, 99, 255, 0xFFFFFFFF]
    oob_forces = eval_u32_vec(funs, "batchActionForce", [vec_u32(oob_actions)])
    assert oob_forces == List.duplicate(@bias, length(oob_actions))

    sample_states = [
      {0, 0, 0, 0, 0, 0},
      {100, 200, -50, 100, 5, 0},
      {-200, -150, 80, -60, 12, 0}
    ]

    for s <- sample_states, a <- [8, 99, 0xFFFFFFFF] do
      {xi, thi, xdi, thdi, sti, dni} = s

      {exp_nx, exp_nth, exp_nxd, exp_nthd, exp_nst, exp_ndn, _, _, _, _} =
        ref_step_u32({encode(xi), encode(thi), encode(xdi), encode(thdi), sti, dni}, a)

      st_term =
        {:con, "U32State", "u32State",
         [
           {:word, :u32, encode(xi)},
           {:word, :u32, encode(thi)},
           {:word, :u32, encode(xdi)},
           {:word, :u32, encode(thdi)},
           {:word, :u32, sti},
           {:word, :u32, dni}
         ]}

      assert {:ok,
              {:con, "U32State", "u32State",
               [
                 {:word, :u32, ^exp_nx},
                 {:word, :u32, ^exp_nth},
                 {:word, :u32, ^exp_nxd},
                 {:word, :u32, ^exp_nthd},
                 {:word, :u32, ^exp_nst},
                 {:word, :u32, ^exp_ndn}
               ]}} =
               Muro.IR.Eval.call(funs, "stepStateU32", [st_term, {:word, :u32, a}],
                 fuel: 8_000_000
               )
    end

    # 2. Continuous Q11 force inputs outside [-6144, 6144] clamp to [-3.0, +3.0].
    raw_us = [
      encode(-10_000),
      encode(-6145),
      encode(-6144),
      encode(6144),
      encode(6145),
      encode(10_000)
    ]

    f16_clamped = eval_u32_vec(funs, "batchForce16", [vec_u32(raw_us)])
    f16_lo = ref_fp_mul_pos(@u_lo, @f_gain16_fp)
    f16_hi = ref_fp_mul_pos(@u_hi, @f_gain16_fp)
    assert f16_clamped == [f16_lo, f16_lo, f16_lo, f16_hi, f16_hi, f16_hi]

    origin_term =
      {:con, "U32State", "u32State",
       [
         {:word, :u32, @bias},
         {:word, :u32, @bias},
         {:word, :u32, @bias},
         {:word, :u32, @bias},
         {:word, :u32, 0},
         {:word, :u32, 0}
       ]}

    assert {:ok, s_max_act} =
             Muro.IR.Eval.call(funs, "stepStateU32", [origin_term, {:word, :u32, 7}],
               fuel: 8_000_000
             )

    assert {:ok, ^s_max_act} =
             Muro.IR.Eval.call(
               funs,
               "stepStateForceU32",
               [origin_term, {:word, :u32, encode(10_000)}],
               fuel: 8_000_000
             )

    assert {:ok, s_min_act} =
             Muro.IR.Eval.call(funs, "stepStateU32", [origin_term, {:word, :u32, 0}],
               fuel: 8_000_000
             )

    assert {:ok, ^s_min_act} =
             Muro.IR.Eval.call(
               funs,
               "stepStateForceU32",
               [origin_term, {:word, :u32, encode(-10_000)}],
               fuel: 8_000_000
             )
  end

  test "emitted Elixir omits all spec and evidence declarations and runs exact 1000-step rollouts" do
    mod =
      Module.concat(
        Muro.RlInvertedPendulumPolicyElixir,
        "N#{System.unique_integer([:positive])}"
      )

    assert {:ok, src} = Muro.emit_file(@policy_path, mod)
    assert {:ok, book} = Muro.Load.file(@policy_path)

    emitted_defs =
      Regex.scan(~r/^[ \t]*defp?[ \t]+([A-Za-z_][A-Za-z0-9_]*[?!]?)/m, src)
      |> Enum.map(&Enum.at(&1, 1))
      |> MapSet.new()

    non_run_names = for d <- book, d[:mode] in [:spec, :evidence], do: d.name

    for expected_proof <- ~w(
          ZeroDriftOrbit4D OrbitRegion4D StateAbstraction QCoindHomo AbsCoindHomo
          step-preserves-bounds-or-done step-muls-no-overflow-u32
          horizon-terminates batch-step-lane batch-closed-loop-lane
          zero-drift-survives-1000 orbit-4d-survives-1000
          concrete-orbit-dominates-all concrete-orbit-v5-dominates-all
          abs-coindHomo abs-policy-dominates-all-policies
        ) do
      assert expected_proof in non_run_names, "expected #{expected_proof} in loaded book"
    end

    for name <- non_run_names do
      emitted_name = Muro.Emit.elixir_base(name)
      snake_name = String.replace(name, "-", "_")

      refute MapSet.member?(emitted_defs, emitted_name),
             "spec/evidence #{name} leaked into emitted Elixir as #{emitted_name}"

      refute MapSet.member?(emitted_defs, name),
             "spec/evidence #{name} leaked into emitted Elixir"

      refute MapSet.member?(emitted_defs, snake_name),
             "spec/evidence #{name} leaked into emitted Elixir as #{snake_name}"
    end

    compiled = Code.compile_string(src)
    assert Enum.any?(compiled, fn {m, _} -> m == mod end)

    # Surviving 1000-step rollouts: origin, Gymnasium +-0.01 corners, ZeroDriftOrbit4D, OrbitRegion4D.
    surviving_starts = [
      {0, 0, 0, 0},
      {20, 20, 20, 20},
      {-20, -20, -20, -20},
      {20, -20, 20, -20},
      {-20, 20, -20, 20},
      {0, -1, 746, -1760},
      {709, 0, -721, 1758},
      {-502, -1, 760, -1760},
      {209, 0, -717, 1758}
    ]

    for {x0, th0, xd0, thd0} <- surviving_starts do
      init_muro = {:u32State, encode(x0), encode(th0), encode(xd0), encode(thd0), 0, 0}
      init_ref = {encode(x0), encode(th0), encode(xd0), encode(thd0), 0, 0}

      {final_muro, final_ref, total_rew, total_v5} =
        Enum.reduce(1..1000, {init_muro, init_ref, 0, 0}, fn t, {ms, rs, acc, acc_v5} ->
          {:u32State, mx, mth, mxd, mthd, mst, mdn} = ms
          a = apply(mod, :policyU32, [mx, mth, mxd, mthd])
          assert a == ref_policy_u32(mx, mth, mxd, mthd)

          step_out = apply(mod, :envStepU32, [ms, a])
          step_v5 = apply(mod, :envStepV5U32, [ms, a])
          next_muro = apply(mod, :outNext, [step_out])
          rew = apply(mod, :outReward, [step_out])
          rew_v5 = apply(mod, :outReward, [step_v5])
          done = apply(mod, :outDone, [step_out])

          assert next_muro == apply(mod, :stepStateU32, [ms, a])
          assert next_muro == apply(mod, :outNext, [step_v5])
          assert rew == apply(mod, :rewardCodeU32, [mdn])

          assert rew == 1,
                 "expected active reward 1 at step #{t} from #{inspect({x0, th0, xd0, thd0})}"

          assert rew_v5 == 1,
                 "expected v5 healthy reward 1 at step #{t} from #{inspect({x0, th0, xd0, thd0})}"

          {rx, rth, rxd, rthd, rst, rdn, rrc, _, rhc, _} = ref_step_u32(rs, a)
          assert next_muro == {:u32State, rx, rth, rxd, rthd, rst, rdn}
          assert rew == rrc
          assert rew_v5 == rhc
          assert done == rdn

          if t < 1000 do
            assert done == 0,
                   "early termination at step #{t} from #{inspect({x0, th0, xd0, thd0})}"
          else
            assert done == 1
            assert rst == 1000
          end

          assert mx == elem(rs, 0) and mth == elem(rs, 1) and mst == elem(rs, 4)
          {next_muro, {rx, rth, rxd, rthd, rst, rdn}, acc + rew, acc_v5 + rew_v5}
        end)

      assert total_rew == 1000
      assert total_v5 == 1000
      assert {:u32State, _, _, _, _, 1000, 1} = final_muro
      assert {_, _, _, _, 1000, 1} = final_ref

      # Step 1001 must be absorbing with reward 0 under both reward conventions.
      post = apply(mod, :envStepU32, [final_muro, 0])
      post_v5 = apply(mod, :envStepV5U32, [final_muro, 0])
      assert apply(mod, :outNext, [post]) == final_muro
      assert apply(mod, :outReward, [post]) == 0
      assert apply(mod, :outReward, [post_v5]) == 0
      assert apply(mod, :outDone, [post]) == 1
    end

    # Failing start terminates on step 1: active reward 1, v5 healthy reward 0, frozen afterward.
    fail_state = {:u32State, encode(0), encode(415), encode(0), encode(0), 0, 0}
    step1 = apply(mod, :envStepU32, [fail_state, 0])
    step1_v5 = apply(mod, :envStepV5U32, [fail_state, 0])
    assert apply(mod, :outReward, [step1]) == 1
    assert apply(mod, :outReward, [step1_v5]) == 0
    assert apply(mod, :outDone, [step1]) == 1
    frozen = apply(mod, :outNext, [step1])
    step2 = apply(mod, :envStepU32, [frozen, 7])
    step2_v5 = apply(mod, :envStepV5U32, [frozen, 7])
    assert apply(mod, :outNext, [step2]) == frozen
    assert apply(mod, :outReward, [step2]) == 0
    assert apply(mod, :outReward, [step2_v5]) == 0
    assert apply(mod, :outDone, [step2]) == 1

    # Out-of-range discrete actions (a = 8, 99) apply zero force in emitted Elixir.
    passive0 = {:u32State, encode(0), encode(200), encode(0), encode(100), 0, 0}
    s_oob8 = apply(mod, :stepStateU32, [passive0, 8])
    s_oob99 = apply(mod, :stepStateU32, [passive0, 99])
    assert s_oob8 == s_oob99

    {rx, rth, rxd, rthd, rst, rdn, _, _, _, _} =
      ref_step_u32({encode(0), encode(200), encode(0), encode(100), 0, 0}, 8)

    assert s_oob8 == {:u32State, rx, rth, rxd, rthd, rst, rdn}

    # Boundary check on policy-sums-no-overflow-u32 domain (polM6XM2ThdU32 hits exact 0 without underflow).
    assert apply(mod, :polM6XM2ThdU32, [1_179_648, 1_179_648]) == 0
    assert apply(mod, :polThM2ThdU32, [983_040, 1_179_648]) == 720_896
    assert apply(mod, :pol8ThPThdU32, [983_040, 917_504]) == 393_216
  end

  test "instantiating zero-drift-never-falls on both Phase A and Phase B and U32 no-overflow bounds checks" do
    dir = tmp("inst")
    File.cp!(@env_path, Path.join(dir, "rl_inverted_pendulum.muro"))
    File.cp!(@policy_path, Path.join(dir, "rl_inverted_pendulum_policy.muro"))

    inst_book = Path.join(dir, "inst_cases.muro")

    File.write!(inst_book, """
    import "rl_inverted_pendulum_policy.muro"

    def phaseA-sample : run ExactState :=
      exactState sZero (sInt sneg 1) (sInt spos 746) (sInt sneg 1760) 0 0

    def phaseB-sample : run ExactState :=
      exactState sZero sZero (sInt sneg 731) (sInt spos 1758) 0 0

    def phaseA-infinite : evidence Π (t : Nat) →
        Le (sMag (ksX (rolloutKinPolicy t (kinState (esX phaseA-sample) (esTh phaseA-sample) (esXd phaseA-sample) (esThd phaseA-sample))))) 709 ×
        Le (sMag (ksTh (rolloutKinPolicy t (kinState (esX phaseA-sample) (esTh phaseA-sample) (esXd phaseA-sample) (esThd phaseA-sample))))) 1 :=
      λ (t : Nat) →
        zero-drift-never-falls t phaseA-sample
          (inl (tt, (tt, (le-const-u32 (toU32 1048074) BIAS (toU32 502) refl,
                (le-const-u32 BIAS (toU32 1049285) (toU32 709) refl,
                 (refl, (refl, (le-const-u32 (toU32 736) (toU32 746) (toU32 10) refl,
                   (le-const-u32 (toU32 746) (toU32 756) (toU32 10) refl, (refl, (refl, refl)))))))))))

    def phaseB-infinite : evidence Π (t : Nat) →
        Le (sMag (ksX (rolloutKinPolicy t (kinState (esX phaseB-sample) (esTh phaseB-sample) (esXd phaseB-sample) (esThd phaseB-sample))))) 709 ×
        Le (sMag (ksTh (rolloutKinPolicy t (kinState (esX phaseB-sample) (esTh phaseB-sample) (esXd phaseB-sample) (esThd phaseB-sample))))) 1 :=
      λ (t : Nat) →
        zero-drift-never-falls t phaseB-sample
          (inr (tt, (tt, (le-const-u32 (toU32 1048074) BIAS (toU32 502) refl,
                (le-const-u32 BIAS (toU32 1049285) (toU32 709) refl,
                 (refl, (refl, (le-const-u32 (toU32 721) (toU32 731) (toU32 10) refl,
                   (le-const-u32 (toU32 731) (toU32 741) (toU32 10) refl, (refl, (refl, refl)))))))))))
    """)

    assert Muro.check_file(inst_book) == :ok
  end

  test "refusal cases: wrong tie action and evidence-to-run promotion fail checking" do
    dir = tmp("refuse")
    File.cp!(@env_path, Path.join(dir, "rl_inverted_pendulum.muro"))
    File.cp!(@policy_path, Path.join(dir, "rl_inverted_pendulum_policy.muro"))

    bad_book = Path.join(dir, "bad_cases.muro")

    File.write!(bad_book, """
    import "rl_inverted_pendulum_policy.muro"

    def bad-tie-origin : evidence {policyU32 BIAS BIAS BIAS BIAS ≡ toU32 1 : U32} := refl

    def leak : run AbsCoindHomo absRank := abs-coindHomo
    """)

    assert {:error, msg} = Muro.check_file(bad_book)
    assert msg =~ "bad-tie-origin"
    assert msg =~ "leak"
    assert msg =~ "no promotion"
  end

  # Helper: run one full 0.02 s substep through the emitted WGSL kernels via Muro.IR.Eval.
  defp eval_substep_kernels(funs, xs, ths, xds, thds, dones, f16s) do
    f_m_damp = eval_u32_vec(funs, "batchDamp16Sub", [vec_u32(f16s), vec_u32(xds)])
    cent16 = eval_u32_vec(funs, "batchCent16", [vec_u32(ths), vec_u32(thds)])
    rx16 = eval_u32_vec(funs, "batchFpAdd", [vec_u32(f_m_damp), vec_u32(cent16)])
    rth = eval_u32_vec(funs, "batchRth", [vec_u32(ths), vec_u32(thds)])
    rth_cosp = eval_u32_vec(funs, "batchRthCosP", [vec_u32(ths), vec_u32(rth)])
    xacc_num = eval_u32_vec(funs, "batchXAccNum", [vec_u32(rx16), vec_u32(rth_cosp)])
    rx_cosp16 = eval_u32_vec(funs, "batchRxCosP16", [vec_u32(ths), vec_u32(rx16)])
    thacc_num = eval_u32_vec(funs, "batchThAccNum", [vec_u32(rth), vec_u32(rx_cosp16)])
    xacc = eval_u32_vec(funs, "batchApplyInvRatio", [vec_u32(ths), vec_u32(xacc_num)])
    thacc = eval_u32_vec(funs, "batchApplyInvRatio", [vec_u32(ths), vec_u32(thacc_num)])
    dxd = eval_u32_vec(funs, "batchStepDelta", [vec_u32(dones), vec_u32(xacc)])
    dthd = eval_u32_vec(funs, "batchStepDelta", [vec_u32(dones), vec_u32(thacc)])
    mid_xd = eval_u32_vec(funs, "batchMidVel", [vec_u32(xds), vec_u32(dxd)])
    mid_thd = eval_u32_vec(funs, "batchMidVel", [vec_u32(thds), vec_u32(dthd)])
    dx = eval_u32_vec(funs, "batchStepDelta", [vec_u32(dones), vec_u32(mid_xd)])
    dth = eval_u32_vec(funs, "batchStepDelta", [vec_u32(dones), vec_u32(mid_thd)])
    nx_raw = eval_u32_vec(funs, "batchFpAdd", [vec_u32(xs), vec_u32(dx)])
    nth = eval_u32_vec(funs, "batchFpAdd", [vec_u32(ths), vec_u32(dth)])
    nxd_raw = eval_u32_vec(funs, "batchFpAdd", [vec_u32(xds), vec_u32(dxd)])
    nthd = eval_u32_vec(funs, "batchFpAdd", [vec_u32(thds), vec_u32(dthd)])
    hit = eval_u32_vec(funs, "batchRailHit", [vec_u32(nx_raw), vec_u32(dones)])
    nx = eval_u32_vec(funs, "batchClampX", [vec_u32(nx_raw), vec_u32(hit)])
    nxd = eval_u32_vec(funs, "batchClampXd", [vec_u32(nxd_raw), vec_u32(hit)])
    {nx, nth, nxd, nthd}
  end

  # Independent Elixir Q11 fixed-point reference matching examples/rl_inverted_pendulum.muro.
  defp encode(v), do: @bias + v
  defp decode(u), do: u - @bias

  defp ref_fp_abs(u), do: if(u < @bias, do: @bias - u, else: u - @bias)
  defp ref_fp_from_sign_mag(true, m), do: @bias - m
  defp ref_fp_from_sign_mag(false, m), do: @bias + m
  defp ref_fp_add(a, b), do: a + b - @bias
  defp ref_fp_sub(a, b), do: a + @bias - b
  defp ref_fp_half(a), do: ref_fp_from_sign_mag(a < @bias, ref_fp_abs(a) >>> 1)
  defp ref_fp_mul_pos(v, k), do: ref_fp_from_sign_mag(v < @bias, (ref_fp_abs(v) * k) >>> 11)

  defp ref_sin_mag(th) do
    a = ref_fp_abs(th)
    a2 = (a * a) >>> 11
    a3 = (a2 * a) >>> 11
    a - ((a3 * @inv_6) >>> 11)
  end

  defp ref_cos_mag(th) do
    a = ref_fp_abs(th)
    a2 = (a * a) >>> 11
    @scale - (a2 >>> 1)
  end

  defp ref_inv_ratio_mag(c) do
    c2 = (c * c) >>> 11
    @scale - ((@c_d1_fp * (@scale - c2)) >>> 11)
  end

  defp ref_action_force_u32(0), do: @bias - 6144
  defp ref_action_force_u32(1), do: @bias - 4389
  defp ref_action_force_u32(2), do: @bias - 2633
  defp ref_action_force_u32(3), do: @bias - 878
  defp ref_action_force_u32(4), do: @bias + 878
  defp ref_action_force_u32(5), do: @bias + 2633
  defp ref_action_force_u32(6), do: @bias + 4389
  defp ref_action_force_u32(7), do: @bias + 6144
  defp ref_action_force_u32(_), do: @bias

  defp ref_clamp_force_u32(u) when u > @u_hi, do: @u_hi
  defp ref_clamp_force_u32(u) when u < @u_lo, do: @u_lo
  defp ref_clamp_force_u32(u), do: u

  defp ref_policy_u32(x, th, xd, thd) do
    sx = decode(x)
    sth = decode(th)
    sxd = decode(xd)
    sthd = decode(thd)
    b0 = if -5 * sxd - 2 * sthd + sth < 0, do: 1, else: 0
    b1 = if -6 * sx - 2 * sthd + sxd < 0 and -7 * sx - 2 * sthd + sth < 0, do: 1, else: 0
    b2 = if -8 * sth - sthd + sx < 0, do: 1, else: 0
    b0 + 2 * b1 + 4 * b2
  end

  defp ref_substep_u32({x, th, xd, thd, st, dn}, f16) do
    sm = ref_sin_mag(th)
    cm = ref_cos_mag(th)
    inv_r = ref_inv_ratio_mag(cm)
    f_m_damp = ref_fp_sub(f16, ref_fp_mul_pos(xd, @damp16_fp))
    w = ref_fp_abs(thd)
    w2 = (w * w) >>> 11
    pw = (@p16_fp * w2) >>> 11
    cent16 = ref_fp_from_sign_mag(th < @bias, (pw * sm) >>> 11)
    rx16 = ref_fp_add(f_m_damp, cent16)
    pg_sin = ref_fp_from_sign_mag(th < @bias, (@pg_fp * sm) >>> 11)
    rth = ref_fp_sub(pg_sin, thd)
    rth_cosp = ref_fp_mul_pos(ref_fp_mul_pos(rth, @p_d0_fp), cm)
    xacc_num = ref_fp_sub(ref_fp_mul_pos(rx16, @j16_d0_fp), rth_cosp)
    rx_cosp16 = ref_fp_mul_pos(ref_fp_mul_pos(rx16, @p16_d0_fp), cm)
    thacc_num = ref_fp_sub(ref_fp_mul_pos(rth, @m_d0_fp), rx_cosp16)
    xacc = ref_fp_mul_pos(xacc_num, inv_r)
    thacc = ref_fp_mul_pos(thacc_num, inv_r)

    {dxd, dthd} =
      if dn == 0 do
        {ref_fp_mul_pos(xacc, @tau), ref_fp_mul_pos(thacc, @tau)}
      else
        {@bias, @bias}
      end

    mid_xd = ref_fp_add(xd, ref_fp_half(dxd))
    mid_thd = ref_fp_add(thd, ref_fp_half(dthd))

    {dx, dth} =
      if dn == 0 do
        {ref_fp_mul_pos(mid_xd, @tau), ref_fp_mul_pos(mid_thd, @tau)}
      else
        {@bias, @bias}
      end

    nx_raw = ref_fp_add(x, dx)
    nth = ref_fp_add(th, dth)
    nxd_raw = ref_fp_add(xd, dxd)
    nthd = ref_fp_add(thd, dthd)

    hit =
      cond do
        dn != 0 -> 0
        nx_raw > @x_hi -> 1
        nx_raw < @x_lo -> 2
        true -> 0
      end

    nx =
      case hit do
        1 -> @x_hi
        2 -> @x_lo
        0 -> nx_raw
      end

    nxd =
      case hit do
        1 -> if(nxd_raw > @bias, do: @bias, else: nxd_raw)
        2 -> if(nxd_raw < @bias, do: @bias, else: nxd_raw)
        0 -> nxd_raw
      end

    {nx, nth, nxd, nthd, st, dn}
  end

  defp ref_step_u32({_, _, _, _, _, dn} = s, a) do
    u = ref_action_force_u32(a)
    f16 = ref_fp_mul_pos(ref_clamp_force_u32(u), @f_gain16_fp)
    s1 = ref_substep_u32(s, f16)
    {nx, nth, nxd, nthd, st, _} = ref_substep_u32(s1, f16)
    nst = if dn == 0, do: st + 1, else: st
    failed = if ref_fp_abs(nth) > @th_th, do: 1, else: 0
    ndn0 = if failed == 0 and nst < @horizon, do: 0, else: 1
    ndn = if dn == 0, do: ndn0, else: 1
    rc = if dn == 0, do: 1, else: 0
    rf = if dn == 0, do: @f32_one, else: @f32_zero
    hc = if dn == 0 and failed == 0, do: 1, else: 0
    hf = if hc == 1, do: @f32_one, else: @f32_zero
    {nx, nth, nxd, nthd, nst, ndn, rc, rf, hc, hf}
  end

  # Independent float64 RK4 reference matching MuJoCo inverted_pendulum.xml (frame_skip = 2, dt = 0.02 s).
  defp ref_float64_deriv({_x, th, xd, thd}, u) do
    s = :math.sin(th)
    c = :math.cos(th)
    det = @m_tot * @j_pole - @p_ml * @p_ml * c * c
    rx = 100.0 * u - xd + @p_ml * thd * thd * s
    rth = @p_ml * @g_mj * s - thd
    xacc = (@j_pole * rx - @p_ml * c * rth) / det
    thacc = (@m_tot * rth - @p_ml * c * rx) / det
    {xd, thd, xacc, thacc}
  end

  defp ref_float64_rk4_substep({x, th, xd, thd} = s, u, dt) do
    {k1x, k1th, k1xd, k1thd} = ref_float64_deriv(s, u)

    {k2x, k2th, k2xd, k2thd} =
      ref_float64_deriv(
        {x + 0.5 * dt * k1x, th + 0.5 * dt * k1th, xd + 0.5 * dt * k1xd, thd + 0.5 * dt * k1thd},
        u
      )

    {k3x, k3th, k3xd, k3thd} =
      ref_float64_deriv(
        {x + 0.5 * dt * k2x, th + 0.5 * dt * k2th, xd + 0.5 * dt * k2xd, thd + 0.5 * dt * k2thd},
        u
      )

    {k4x, k4th, k4xd, k4thd} =
      ref_float64_deriv(
        {x + dt * k3x, th + dt * k3th, xd + dt * k3xd, thd + dt * k3thd},
        u
      )

    {
      x + dt / 6.0 * (k1x + 2.0 * k2x + 2.0 * k3x + k4x),
      th + dt / 6.0 * (k1th + 2.0 * k2th + 2.0 * k3th + k4th),
      xd + dt / 6.0 * (k1xd + 2.0 * k2xd + 2.0 * k3xd + k4xd),
      thd + dt / 6.0 * (k1thd + 2.0 * k2thd + 2.0 * k3thd + k4thd)
    }
  end

  defp ref_float64_rk4_step(x, th, xd, thd, u) do
    s1 = ref_float64_rk4_substep({x, th, xd, thd}, u, 0.02)
    ref_float64_rk4_substep(s1, u, 0.02)
  end

  # Strip single-line // comments and verify no WGSL identifier is "_" or starts with "__".
  defp assert_valid_wgsl_idents!(src, file) do
    code =
      src
      |> String.split("\n")
      |> Enum.map_join("\n", fn line ->
        case String.split(line, "//", parts: 2) do
          [before, _] -> before
          [only] -> only
        end
      end)

    idents = Regex.scan(~r/\b[A-Za-z_][A-Za-z0-9_]*\b/, code) |> List.flatten()

    for id <- idents do
      refute id == "_", "invalid WGSL identifier _ in #{file}"
      refute String.starts_with?(id, "__"), "invalid WGSL identifier #{id} in #{file}"
    end
  end

  defp eval_image(path) do
    {:ok, book} = Muro.Load.file(path)
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, funs} = Muro.IR.elaborate(book, closures: true)
    funs
  end

  defp eval_u32_vec(funs, name, args) do
    assert {:ok, value} = Muro.IR.Eval.call(funs, name, args, fuel: 8_000_000)
    flatten_u32(value)
  end

  defp eval_f32_vec(funs, name, args) do
    assert {:ok, value} = Muro.IR.Eval.call(funs, name, args, fuel: 8_000_000)
    flatten_f32(value)
  end

  defp vec_u32(words) do
    Enum.reduce(Enum.reverse(words), {:con, "Vec", "vnil", []}, fn w, tail ->
      {:con, "Vec", "vcons", [{:nat, vlen(tail)}, {:word, :u32, w}, tail]}
    end)
  end

  defp vlen({:con, "Vec", "vnil", []}), do: 0
  defp vlen({:con, "Vec", "vcons", [{:nat, n}, _, _]}), do: n + 1

  defp flatten_u32({:con, "Vec", "vnil", []}), do: []

  defp flatten_u32({:con, "Vec", "vcons", [_, {:word, :u32, w}, tail]}),
    do: [w | flatten_u32(tail)]

  defp flatten_f32({:con, "Vec", "vnil", []}), do: []
  defp flatten_f32({:con, "Vec", "vcons", [_, {:f32, w}, tail]}), do: [w | flatten_f32(tail)]

  defp has_hole?({:hole, _}), do: true
  defp has_hole?(:hole), do: true
  defp has_hole?(t) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.any?(&has_hole?/1)
  defp has_hole?(l) when is_list(l), do: Enum.any?(l, &has_hole?/1)
  defp has_hole?(m) when is_map(m), do: m |> Map.values() |> Enum.any?(&has_hole?/1)
  defp has_hole?(_), do: false

  defp tmp(tag) do
    dir =
      Path.join(
        System.tmp_dir!(),
        "muro_rl_ip_#{tag}_#{System.unique_integer([:positive])}"
      )

    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
