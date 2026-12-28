defmodule Muro.RlCartpoleTest do
  use ExUnit.Case, async: false

  import Bitwise

  @env_path "examples/rl_cartpole.muro"
  @policy_path "examples/rl_cartpole_policy.muro"

  @kernels ~w(
    batchInitConst batchInitFpZero batchInitZeroU32
    batchPolicy
    batchCentrifugal batchTemp batchThetaAcc batchPoleReaction batchXAcc
    batchStepDelta batchFpAdd batchNextStep batchPhysFailed batchNextDone
    batchOrDone batchRewardCodes batchRewards
  )

  # Q11 biased U32 fixed-point constants matching examples/rl_cartpole.muro.
  @scale 2048
  @bias 1_048_576
  @three_bias 3_145_728
  @g_fp 20070
  @f_fp 20480
  @inv_m 1862
  @pml 102
  @pml_inv_m 93
  @tau 41
  @inv_d0 3297
  @c_d1 150
  @inv_6 341
  @x_th 4915
  @th_th 429
  @horizon 500

  @f32_zero 0x00000000
  @f32_one 0x3F800000

  test "rl_cartpole.muro and rl_cartpole_policy.muro check with zero axioms and prove all key theorems" do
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
          sin-taylor-rem-bound cos-taylor-rem-bound
          denom-positive denom-nonzero inv-denom-bounded inv-denom-rem-bound
          cent-bound temp-bound thetaAcc-bound reaction-bound xAcc-bound
          step-survive-valid step-preserves-bounds-or-done step-next-in-envelope
          biased-add-no-overflow step-muls-no-overflow-u32
          policy-sum-no-overflow-u32 thd-sq-no-overflow-u64
          step-done-binary-exact step-reward-bounded-exact
          step-done-binary-u32 reward-code-binary-u32 done-absorbing-exact
          horizon-terminates horizon-500-done
          gmap-lane gzip-lane ggen-lane
          batch-init-const-lane batch-init-fpzero-lane batch-init-zero-u32-lane
          batch-policy-lane batch-centrifugal-lane batch-temp-lane
          batch-thetaacc-lane batch-reaction-lane batch-xacc-lane
          batch-delta-lane batch-fpadd-lane batch-next-step-lane
          batch-phys-failed-lane batch-next-done-lane batch-or-done-lane
          batch-reward-code-lane batch-reward-exact-lane
          batch-reset-lane batch-step-lane
        ) do
      defn = Enum.find(env_parsed, &(&1[:name] == name))
      assert %{mode: :evidence, body: body} = defn, "missing #{name} in #{@env_path}"
      assert body != nil
    end

    for name <- ~w(
          policy-tie-right policy-zero-surface-right policy-biased-exact
          batch-policy-agrees-exact
          pole-invariant-step pole-invariant-forever pole-invariant-no-angle-fail
          gym-reset-in-pole-inv
          orbit-phaseA-step orbit-phaseB-step orbit-4d-survives-500
          zero-drift-step2 zero-drift-cycle-k zero-drift-survives-500
          u32-origin-survives-499 u32-origin-500-done
          u32-corner-pppp-survives-499 u32-corner-mmmm-survives-499
          u32-corner-pmpm-survives-499 u32-corner-mpmp-survives-499
          dom-to-pointwise pointwise-to-dom
          concrete-orbit-return-500 concrete-orbit-dominates-all
          concrete-orbit-dominates-sum
          concrete-zero-drift-return-500 concrete-zero-drift-dominates-all
          abs-section policy-factors-through-abs abs-reward-preserves
          q-coindHomo abs-homo-trans abs-homo-reward
          abs-homo-value-bisim abs-homo-actionValue-bisim
          lift-quotient-coindHomo abs-coindHomo abs-coinductiveHomomorphism
          abs-policy-is-top abs-policy-cshrl-optimal
          abs-policy-subsumes-partial-sum abs-policy-dominates-all-policies
          abs-policy-dominates-returns-sum abs-policy-500-return
          concrete-pole-proj-safe concrete-orbit-proj-qsafe
          concrete-orbit-reward-matches-abs
        ) do
      defn = Enum.find(pol_parsed, &(&1[:name] == name))
      assert %{mode: :evidence, body: body} = defn, "missing #{name} in #{@policy_path}"
      assert body != nil
    end
  end

  test "WGSL emission produces 17 valid shaders accepted by naga with no invalid identifiers" do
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

    reward_codes_src = File.read!(Path.join(pol_dir, "kernels/batchRewardCodes.wgsl"))
    assert reward_codes_src =~ "array<u32>"

    policy_src = File.read!(Path.join(pol_dir, "kernels/batchPolicy.wgsl"))
    assert policy_src =~ "@workgroup_size(64)"
    assert policy_src =~ "var<storage, read> thetas: array<u32>;"
    assert policy_src =~ "var<storage, read> thetadots: array<u32>;"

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

  test "CPU evaluator agrees bit-for-bit with Q11 reference across all batched kernels and stays close to float64 CartPole-v1" do
    env_funs = eval_image(@env_path)
    pol_funs = eval_image(@policy_path)

    # Test lanes covering: origin, tie at 2*th + thd = 0, just-below-zero -1,
    # OrbitRegion4D phase A and B, ZeroDriftSlice4D, Gymnasium corners,
    # horizon step 499 -> 500, physical angle/position failures, and done = 1.
    lanes = [
      {0, 0, 0, 0, 0, 0},
      {0, 0, 50, -100, 0, 0},
      {0, 0, 50, -101, 0, 0},
      {2915, -399, -3, 301, 0, 0},
      {-2915, 399, 3, -300, 0, 0},
      {4911, -200, -3, 301, 0, 0},
      {102, 102, 102, 102, 0, 0},
      {-102, -102, -102, -102, 0, 0},
      {102, -102, 102, -102, 0, 0},
      {-102, 102, -102, 102, 0, 0},
      {0, 0, -3, 301, 499, 0},
      {4920, 0, 0, 0, 10, 0},
      {0, 0, 435, 0, 10, 0},
      {500, -100, 200, -50, 25, 1}
    ]

    xs = Enum.map(lanes, fn {x, _, _, _, _, _} -> encode(x) end)
    xds = Enum.map(lanes, fn {_, xd, _, _, _, _} -> encode(xd) end)
    ths = Enum.map(lanes, fn {_, _, th, _, _, _} -> encode(th) end)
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

    # Full batched GPU step sequence via pol_funs (imports rl_cartpole.muro).
    acts = eval_u32_vec(pol_funs, "batchPolicy", [vec_u32(ths), vec_u32(thds)])
    cents = eval_u32_vec(pol_funs, "batchCentrifugal", [vec_u32(ths), vec_u32(thds)])
    temps = eval_u32_vec(pol_funs, "batchTemp", [vec_u32(cents), vec_u32(acts)])
    thaccs = eval_u32_vec(pol_funs, "batchThetaAcc", [vec_u32(ths), vec_u32(temps)])
    reacts = eval_u32_vec(pol_funs, "batchPoleReaction", [vec_u32(ths), vec_u32(thaccs)])
    xaccs = eval_u32_vec(pol_funs, "batchXAcc", [vec_u32(temps), vec_u32(reacts)])
    dxs = eval_u32_vec(pol_funs, "batchStepDelta", [vec_u32(dones), vec_u32(xds)])
    dxds = eval_u32_vec(pol_funs, "batchStepDelta", [vec_u32(dones), vec_u32(xaccs)])
    dths = eval_u32_vec(pol_funs, "batchStepDelta", [vec_u32(dones), vec_u32(thds)])
    dthds = eval_u32_vec(pol_funs, "batchStepDelta", [vec_u32(dones), vec_u32(thaccs)])
    nxs = eval_u32_vec(pol_funs, "batchFpAdd", [vec_u32(xs), vec_u32(dxs)])
    nxds = eval_u32_vec(pol_funs, "batchFpAdd", [vec_u32(xds), vec_u32(dxds)])
    nths = eval_u32_vec(pol_funs, "batchFpAdd", [vec_u32(ths), vec_u32(dths)])
    nthds = eval_u32_vec(pol_funs, "batchFpAdd", [vec_u32(thds), vec_u32(dthds)])
    nsteps = eval_u32_vec(pol_funs, "batchNextStep", [vec_u32(steps), vec_u32(dones)])
    failed = eval_u32_vec(pol_funs, "batchPhysFailed", [vec_u32(nxs), vec_u32(nths)])
    ndones0 = eval_u32_vec(pol_funs, "batchNextDone", [vec_u32(failed), vec_u32(nsteps)])
    ndones = eval_u32_vec(pol_funs, "batchOrDone", [vec_u32(dones), vec_u32(ndones0)])
    rcodes = eval_u32_vec(pol_funs, "batchRewardCodes", [vec_u32(dones)])
    rewards_f32 = eval_f32_vec(pol_funs, "batchRewards", [vec_u32(dones)])

    # Tie at 2*th + thd == 0 -> action 1 (Right); at -1 -> action 0 (Left).
    assert Enum.at(acts, 0) == 1
    assert Enum.at(acts, 1) == 1
    assert Enum.at(acts, 2) == 0

    for {lane, i} <- Enum.with_index(lanes) do
      {xi, xdi, thi, thdi, sti, dni} = lane
      s = {encode(xi), encode(xdi), encode(thi), encode(thdi), sti, dni}
      exp_a = ref_policy_u32(encode(thi), encode(thdi))

      {exp_nx, exp_nxd, exp_nth, exp_nthd, exp_nst, exp_ndn, exp_rc, exp_rf} =
        ref_step_u32(s, exp_a)

      assert Enum.at(acts, i) == exp_a, "policy mismatch on lane #{i}"
      assert Enum.at(nxs, i) == exp_nx, "nx mismatch on lane #{i}"
      assert Enum.at(nxds, i) == exp_nxd, "nxd mismatch on lane #{i}"
      assert Enum.at(nths, i) == exp_nth, "nth mismatch on lane #{i}"
      assert Enum.at(nthds, i) == exp_nthd, "nthd mismatch on lane #{i}"
      assert Enum.at(nsteps, i) == exp_nst, "nstep mismatch on lane #{i}"
      assert Enum.at(ndones, i) == exp_ndn, "ndone mismatch on lane #{i}"
      assert Enum.at(rcodes, i) == exp_rc, "reward code mismatch on lane #{i}"
      assert Enum.at(rewards_f32, i) == exp_rf, "f32 reward mismatch on lane #{i}"

      # Verify single-env stepStateU32 via Muro.IR.Eval agrees with batched kernels.
      st_term =
        {:con, "U32State", "u32State",
         [
           {:word, :u32, encode(xi)},
           {:word, :u32, encode(xdi)},
           {:word, :u32, encode(thi)},
           {:word, :u32, encode(thdi)},
           {:word, :u32, sti},
           {:word, :u32, dni}
         ]}

      assert {:ok,
              {:con, "U32State", "u32State",
               [
                 {:word, :u32, ^exp_nx},
                 {:word, :u32, ^exp_nxd},
                 {:word, :u32, ^exp_nth},
                 {:word, :u32, ^exp_nthd},
                 {:word, :u32, ^exp_nst},
                 {:word, :u32, ^exp_ndn}
               ]}} =
               Muro.IR.Eval.call(env_funs, "stepStateU32", [st_term, {:word, :u32, exp_a}],
                 fuel: 4_000_000
               )

      # For active in-bounds states, check 1-step agreement against float64 CartPole-v1.
      if dni == 0 and abs(xi) <= @x_th and abs(thi) <= @th_th do
        {fx, fxd, fth, fthd} =
          ref_float64_step(xi / @scale, xdi / @scale, thi / @scale, thdi / @scale, exp_a)

        assert abs(decode(exp_nx) / @scale - fx) < 1.0e-3
        assert abs(decode(exp_nxd) / @scale - fxd) < 5.0e-3
        assert abs(decode(exp_nth) / @scale - fth) < 1.0e-3
        assert abs(decode(exp_nthd) / @scale - fthd) < 1.0e-2
      end
    end

    # Verify finite abstraction operations (project, embed, absPolicy, absToQ) via Muro.IR.Eval.
    sample_abs =
      {:con, "AbsState", "absState",
       [
         {:con, "XBin", "xCore", []},
         {:con, "XDotBin", "xdSlowPos", []},
         {:con, "ThetaBin", "thPos", []},
         {:con, "SigmaBin", "sigSafePos", []},
         {:con, "DoneBin", "dActive", []}
       ]}

    assert {:ok, embedded} = Muro.IR.Eval.call(pol_funs, "embed", [sample_abs], fuel: 4_000_000)

    assert {:ok, ^sample_abs} =
             Muro.IR.Eval.call(pol_funs, "project", [embedded], fuel: 4_000_000)

    assert {:ok, {:con, "Action", "actRight", []}} =
             Muro.IR.Eval.call(pol_funs, "absPolicy", [sample_abs], fuel: 4_000_000)

    assert {:ok, {:con, "QState", "qSafe", []}} =
             Muro.IR.Eval.call(pol_funs, "absToQ", [sample_abs], fuel: 4_000_000)
  end

  test "out-of-range actions (a >= 2) apply zero force and match passive free-fall dynamics" do
    # Documented behavior in rl_cartpole.muro (forceU32): actions 0 and 1 apply
    # -10 N and +10 N respectively; any action a >= 2 applies zero force (BIAS = 0.0 N).
    funs = eval_image(@env_path)
    oob_actions = [2, 3, 7, 255, 1024, 0xFFFFFFFF]
    sample_states = [{0, 0, 0, 0, 0, 0}, {100, -50, 200, 100, 5, 0}, {-200, 80, -150, -60, 12, 0}]

    pairs = for s <- sample_states, a <- oob_actions, do: {s, a}
    ths = Enum.map(pairs, fn {{_, _, th, _, _, _}, _} -> encode(th) end)
    thds = Enum.map(pairs, fn {{_, _, _, thd, _, _}, _} -> encode(thd) end)
    acts = Enum.map(pairs, fn {_, a} -> a end)

    cents = eval_u32_vec(funs, "batchCentrifugal", [vec_u32(ths), vec_u32(thds)])
    temps = eval_u32_vec(funs, "batchTemp", [vec_u32(cents), vec_u32(acts)])

    for {{s, a}, i} <- Enum.with_index(pairs) do
      {xi, xdi, thi, thdi, sti, dni} = s
      exp_cent = ref_centrifugal_u32(encode(thi), encode(thdi))
      # Zero force -> temp = fp_mul_pos(fp_add(BIAS, cent), INV_M) = fp_mul_pos(cent, INV_M).
      exp_temp = ref_fp_mul_pos(exp_cent, @inv_m)
      assert Enum.at(temps, i) == exp_temp, "OOB action #{a} temp mismatch on index #{i}"

      {exp_nx, exp_nxd, exp_nth, exp_nthd, exp_nst, exp_ndn, _, _} =
        ref_step_u32({encode(xi), encode(xdi), encode(thi), encode(thdi), sti, dni}, a)

      st_term =
        {:con, "U32State", "u32State",
         [
           {:word, :u32, encode(xi)},
           {:word, :u32, encode(xdi)},
           {:word, :u32, encode(thi)},
           {:word, :u32, encode(thdi)},
           {:word, :u32, sti},
           {:word, :u32, dni}
         ]}

      assert {:ok,
              {:con, "U32State", "u32State",
               [
                 {:word, :u32, ^exp_nx},
                 {:word, :u32, ^exp_nxd},
                 {:word, :u32, ^exp_nth},
                 {:word, :u32, ^exp_nthd},
                 {:word, :u32, ^exp_nst},
                 {:word, :u32, ^exp_ndn}
               ]}} =
               Muro.IR.Eval.call(funs, "stepStateU32", [st_term, {:word, :u32, a}],
                 fuel: 4_000_000
               )
    end
  end

  test "emitted Elixir omits all spec and evidence declarations and runs exact 500-step rollouts" do
    mod = Module.concat(Muro.RlCartpolePolicyElixir, "N#{System.unique_integer([:positive])}")
    assert {:ok, src} = Muro.emit_file(@policy_path, mod)
    assert {:ok, book} = Muro.Load.file(@policy_path)

    emitted_defs =
      Regex.scan(~r/^[ \t]*defp?[ \t]+([A-Za-z_][A-Za-z0-9_]*[?!]?)/m, src)
      |> Enum.map(&Enum.at(&1, 1))
      |> MapSet.new()

    non_run_names = for d <- book, d[:mode] in [:spec, :evidence], do: d.name

    for expected_proof <- ~w(
          PoleInv OrbitRegion4D ZeroDriftSlice4D StateAbstraction QCoindHomo AbsCoindHomo
          step-preserves-bounds-or-done step-muls-no-overflow-u32
          horizon-terminates batch-step-lane
          pole-invariant-forever orbit-4d-survives-500 zero-drift-survives-500
          concrete-orbit-dominates-all abs-coindHomo abs-policy-dominates-all-policies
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

    # Surviving 500-step rollouts: origin, four Gymnasium corners, OrbitRegion4D, ZeroDriftSlice4D.
    surviving_starts = [
      {0, 0, 0, 0},
      {102, 102, 102, 102},
      {-102, -102, -102, -102},
      {102, -102, 102, -102},
      {-102, 102, -102, 102},
      {2915, -399, -3, 301},
      {-2915, 399, 3, -300},
      {4911, -200, -3, 301},
      {-4911, -200, -3, 301}
    ]

    for {x0, xd0, th0, thd0} <- surviving_starts do
      init_muro = {:u32State, encode(x0), encode(xd0), encode(th0), encode(thd0), 0, 0}
      init_ref = {encode(x0), encode(xd0), encode(th0), encode(thd0), 0, 0}

      {final_muro, final_ref, total_rew} =
        Enum.reduce(1..500, {init_muro, init_ref, 0}, fn t, {ms, rs, acc} ->
          {:u32State, mx, mxd, mth, mthd, mst, mdn} = ms
          a = apply(mod, :policyU32, [mth, mthd])
          assert a == ref_policy_u32(mth, mthd)

          step_out = apply(mod, :envStepU32, [ms, a])
          next_muro = apply(mod, :outNext, [step_out])
          rew = apply(mod, :outReward, [step_out])
          done = apply(mod, :outDone, [step_out])

          assert next_muro == apply(mod, :stepStateU32, [ms, a])
          assert rew == apply(mod, :rewardCodeU32, [mdn])
          assert rew == 1, "expected reward 1 at step #{t} from #{inspect({x0, xd0, th0, thd0})}"

          {rx, rxd, rth, rthd, rst, rdn, rrc, _} = ref_step_u32(rs, a)
          assert next_muro == {:u32State, rx, rxd, rth, rthd, rst, rdn}
          assert rew == rrc
          assert done == rdn

          if t < 500 do
            assert done == 0,
                   "early termination at step #{t} from #{inspect({x0, xd0, th0, thd0})}"
          else
            assert done == 1
            assert rst == 500
          end

          assert mx == elem(rs, 0) and mxd == elem(rs, 1) and mst == elem(rs, 4)
          {next_muro, {rx, rxd, rth, rthd, rst, rdn}, acc + rew}
        end)

      assert total_rew == 500
      assert {:u32State, _, _, _, _, 500, 1} = final_muro
      assert {_, _, _, _, 500, 1} = final_ref

      # Step 501 must be absorbing with reward 0.
      post = apply(mod, :envStepU32, [final_muro, 1])
      assert apply(mod, :outNext, [post]) == final_muro
      assert apply(mod, :outReward, [post]) == 0
      assert apply(mod, :outDone, [post]) == 1
    end

    # Failing start terminates on step 1 and stays frozen afterward with reward 0.
    fail_state = {:u32State, encode(0), encode(0), encode(440), encode(0), 0, 0}
    step1 = apply(mod, :envStepU32, [fail_state, 1])
    assert apply(mod, :outReward, [step1]) == 1
    assert apply(mod, :outDone, [step1]) == 1
    frozen = apply(mod, :outNext, [step1])
    step2 = apply(mod, :envStepU32, [frozen, 0])
    assert apply(mod, :outNext, [step2]) == frozen
    assert apply(mod, :outReward, [step2]) == 0
    assert apply(mod, :outDone, [step2]) == 1

    # Out-of-range action (a = 2, 99) applies zero force in emitted Elixir.
    passive0 = {:u32State, encode(0), encode(0), encode(200), encode(100), 0, 0}
    s_oob2 = apply(mod, :stepStateU32, [passive0, 2])
    s_oob99 = apply(mod, :stepStateU32, [passive0, 99])
    assert s_oob2 == s_oob99

    {rx, rxd, rth, rthd, rst, rdn, _, _} =
      ref_step_u32({encode(0), encode(0), encode(200), encode(100), 0, 0}, 2)

    assert s_oob2 == {:u32State, rx, rxd, rth, rthd, rst, rdn}
  end

  test "refusal cases: wrong tie action and evidence-to-run promotion fail checking" do
    dir = tmp("refuse")
    File.cp!(@env_path, Path.join(dir, "rl_cartpole.muro"))
    File.cp!(@policy_path, Path.join(dir, "rl_cartpole_policy.muro"))

    bad_tie = Path.join(dir, "bad_tie.muro")

    File.write!(bad_tie, """
    import "rl_cartpole_policy.muro"

    def bad-tie-left : evidence {policyU32 BIAS BIAS ≡ toU32 0 : U32} := refl
    """)

    assert {:error, msg} = Muro.check_file(bad_tie)
    assert msg =~ "bad-tie-left"

    bad_wall = Path.join(dir, "bad_wall.muro")

    File.write!(bad_wall, """
    import "rl_cartpole_policy.muro"

    def leak : run AbsCoindHomo absRank := abs-coindHomo
    """)

    assert {:error, msg} = Muro.check_file(bad_wall)
    assert msg =~ "leak"
    assert msg =~ "no promotion"
  end

  # Independent Elixir Q11 fixed-point reference matching examples/rl_cartpole.muro.
  defp encode(v), do: @bias + v
  defp decode(u), do: u - @bias

  defp ref_fp_abs(u), do: if(u < @bias, do: @bias - u, else: u - @bias)
  defp ref_fp_from_sign_mag(true, m), do: @bias - m
  defp ref_fp_from_sign_mag(false, m), do: @bias + m
  defp ref_fp_add(a, b), do: a + b - @bias
  defp ref_fp_sub(a, b), do: a + @bias - b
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

  defp ref_inv_denom_mag(c) do
    c2 = (c * c) >>> 11
    (@inv_d0 * (@scale - ((@c_d1 * (@scale - c2)) >>> 11))) >>> 11
  end

  defp ref_force_u32(1), do: @bias + @f_fp
  defp ref_force_u32(0), do: @bias - @f_fp
  defp ref_force_u32(_), do: @bias

  defp ref_centrifugal_u32(th, thd) do
    w = ref_fp_abs(thd)
    w2 = (w * w) >>> 11
    pw = (@pml * w2) >>> 11
    mag = (pw * ref_sin_mag(th)) >>> 11
    ref_fp_from_sign_mag(th < @bias, mag)
  end

  defp ref_policy_u32(th, thd) do
    if (th <<< 1) + thd < @three_bias, do: 0, else: 1
  end

  defp ref_step_u32({x, xd, th, thd, st, dn}, a) do
    cent = ref_centrifugal_u32(th, thd)
    temp = ref_fp_mul_pos(ref_fp_add(ref_force_u32(a), cent), @inv_m)
    sm = ref_sin_mag(th)
    cm = ref_cos_mag(th)
    g_sin = ref_fp_from_sign_mag(th < @bias, (@g_fp * sm) >>> 11)
    tc = ref_fp_mul_pos(temp, cm)
    thacc = ref_fp_mul_pos(ref_fp_sub(g_sin, tc), ref_inv_denom_mag(cm))
    react = ref_fp_mul_pos(ref_fp_mul_pos(thacc, @pml_inv_m), cm)
    xacc = ref_fp_sub(temp, react)

    {dx, dxd, dth, dthd, nst} =
      if dn == 0 do
        {ref_fp_mul_pos(xd, @tau), ref_fp_mul_pos(xacc, @tau), ref_fp_mul_pos(thd, @tau),
         ref_fp_mul_pos(thacc, @tau), st + 1}
      else
        {@bias, @bias, @bias, @bias, st}
      end

    nx = ref_fp_add(x, dx)
    nxd = ref_fp_add(xd, dxd)
    nth = ref_fp_add(th, dth)
    nthd = ref_fp_add(thd, dthd)
    failed = if ref_fp_abs(nx) > @x_th or ref_fp_abs(nth) > @th_th, do: 1, else: 0
    ndn0 = if failed == 0 and nst < @horizon, do: 0, else: 1
    ndn = if dn == 0, do: ndn0, else: 1
    rc = if dn == 0, do: 1, else: 0
    rf = if dn == 0, do: @f32_one, else: @f32_zero
    {nx, nxd, nth, nthd, nst, ndn, rc, rf}
  end

  # Independent float64 Barto, Sutton and Anderson / Gymnasium CartPole-v1 step.
  defp ref_float64_step(x, xd, th, thd, a) do
    force = if a == 1, do: 10.0, else: -10.0
    costheta = :math.cos(th)
    sintheta = :math.sin(th)
    temp = (force + 0.05 * thd * thd * sintheta) / 1.1

    thacc =
      (9.8 * sintheta - costheta * temp) / (0.5 * (4.0 / 3.0 - 0.1 * costheta * costheta / 1.1))

    xacc = temp - 0.05 * thacc * costheta / 1.1
    {x + 0.02 * xd, xd + 0.02 * xacc, th + 0.02 * thd, thd + 0.02 * thacc}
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
        "muro_rl_cartpole_#{tag}_#{System.unique_integer([:positive])}"
      )

    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
