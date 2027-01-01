defmodule Muro.SynthNumericTest do
  use ExUnit.Case, async: false

  alias Muro.Synth.Numeric.{Book, BookGradedFaithful, Cegar, Cegis, Features, GpuEval, Host}
  alias Muro.Synth.Procedure
  alias Muro.Synth.Procedure.Numeric

  @stabilizer "test/fixtures/numeric_stabilizer.muro"
  @tri_action "test/fixtures/numeric_tri_action.muro"
  @oscillator "test/fixtures/numeric_oscillator.muro"
  @cartpole_env "examples/rl_cartpole_numeric.muro"
  @cartpole_pol "examples/rl_cartpole_synth_policy.muro"
  @swimmer_base "examples/rl_swimmer.muro"
  @swimmer_env "examples/rl_swimmer_numeric.muro"
  @swimmer_pol "examples/rl_swimmer_synth_policy.muro"

  @graded_theorems ~w(
    cegar-init-covered
    concrete-inv-safe concrete-inv-step concrete-inv-step-progress
    concrete-inv-pot-le-max concrete-inv-forever concrete-init-in-inv
    concrete-init-survives concrete-inv-progress-bound
    concrete-init-return-bound concrete-init-period-progress
    concrete-cert-rate-exceeds-target concrete-cert-rate-positive-net
    concrete-init-horizon-net-progress concrete-init-horizon-strictly-positive
    concrete-init-min-periods-positive
    abs-section policy-factors-through-abs
    abs-homo-trans abs-homo-reward abs-homo-policy-correct
    abs-homo-solve-eq abs-homo-actionAt-eq abs-homo-actionValue-bisim
    q-coindHomo lift-quotient-coindHomo abs-coindHomo
    abs-coinductiveHomomorphism
    abs-policy-is-top abs-policy-cshrl-optimal
    abs-policy-subsumes-partial-sum
    abs-policy-dominates-all-policies abs-policy-dominates-returns-sum
    concrete-init-proj-safe concrete-init-tracks-abs-return
  )

  @graded_gpu_theorems ~w(
    next-phase-u32-agrees-all-phases
    batch-next-phase-lane
    synth-policy-u32-agrees-all-phases
    batch-synth-policy-witness-agrees
    batch-synth-policy-lane
  )

  @faithful_swimmer_theorems ~w(
    c-classify-box-sound
    abs-move-sound
    abs-shell-all-actions-safe
    abs-shell-recovery-witness
    abs-shell-reward-sound-0
    abs-shell-reward-sound-1
    abs-shell-reward-sound-2
    abs-shell-reward-sound-3
    abs-shell-reward-sound-4
    abs-safe-reward-sound
    abs-phase-action-reward-lo
    abs-phase-action-reward-hi
    abs-shell-action-reward-lo-0
    abs-shell-action-reward-lo-4
    abs-shell-action-reward-hi-0
    abs-shell-action-reward-hi-4
    abs-safe-action-reward-lo
    abs-safe-action-reward-hi
    safe-corner-exit-witness
    c-tier-safe-le-tube
    c-core-coast-ub-lt-cert
    c-qTierSolve-eq
    c-qSolve-gate
    c-qBestMove-gate
    c-abs-bellman-fixed
    c-absSolve-eq
    concrete-const-return-ub
    concrete-init-beats-all-const-actions
  )

  @gpu_theorems ~w(
    synth-policy-nat-agrees
    synth-policy-u32-no-overflow
    synth-policy-u32-witness-agrees
    batch-synth-policy-witness-agrees
    batch-synth-policy-lane
  )

  @required_theorems ~w(
    policy-eq-eval-policy
    cegar-init-covered cegar-tree-valid
    concrete-inv-safe concrete-inv-step concrete-inv-forever
    concrete-init-survives concrete-inv-return concrete-init-return
    concrete-init-horizon-return concrete-init-dominates-all
    concrete-init-dominates-sum
    abs-section policy-factors-through-abs abs-reward-preserves
    abs-homo-trans abs-homo-reward abs-homo-policy-correct
    abs-homo-solve-eq abs-homo-actionAt-eq abs-homo-actionValue-bisim
    q-coindHomo lift-quotient-coindHomo abs-coindHomo
    abs-coinductiveHomomorphism
    abs-policy-is-top abs-policy-cshrl-optimal
    abs-policy-subsumes-partial-sum
    abs-policy-dominates-all-policies abs-policy-dominates-returns-sum
    concrete-init-proj-safe concrete-init-reward-matches-abs
  )

  test "Numeric.generate/1 returns a lazy stream of generic FTL PredProgs" do
    stream = Numeric.generate(%{num_dims: 2, bias: 1000, max_coeff: 2, depth: 1})
    refute is_list(stream)
    assert Enumerable.impl_for(stream)

    first = Enum.take(stream, 8)
    assert Enum.at(first, 0) == true
    assert Enum.at(first, 1) == false
    assert {:feat, %{kind: :axis}} = Enum.at(first, 2)

    all_depth0 =
      Numeric.generate(%{num_dims: 2, bias: 1000, max_coeff: 3, depth: 0}) |> Enum.to_list()

    assert Enum.any?(all_depth0, &match?({:feat, %{kind: :diag}}, &1))

    assert_raise ArgumentError, fn ->
      Numeric.generate(%{num_dims: 2, bias: 1000, depth: -1})
    end
  end

  test "Numeric.evaluate/2 enforces strict fuel and Numeric.rank/1 drops unfinished runs" do
    f = Features.linear([1, 1], 0, 100, :diag)
    cand = {:feat, f}
    obs = [{[99, 99], true}, {[101, 101], false}]

    assert {:out_of_fuel, %{candidate: ^cand}} =
             Numeric.evaluate(cand, %{fuel: 0, observations: obs})

    assert {:out_of_fuel, %{candidate: ^cand}} =
             Numeric.evaluate(cand, %{fuel: 1, observations: obs})

    assert {:ok, %{agrees: true, fuel_left: 0}} =
             Numeric.evaluate(cand, %{fuel: 2, observations: obs})

    assert {:ok, %{agrees: false}} =
             Numeric.evaluate(cand, %{fuel: 10, observations: [{[101, 101], true}]})

    small_high = {:ok, %{candidate: false, agrees: true, certified: false, score: 100}}
    small_low = {:ok, %{candidate: true, agrees: true, certified: false, score: 0}}
    med_cert = {:ok, %{candidate: {:not, cand}, agrees: true, certified: true, score: 0}}
    med_uncert = {:ok, %{candidate: {:not, true}, agrees: true, certified: false, score: 0}}
    big = {:ok, %{candidate: {:and, cand, cand}, agrees: true, certified: true, score: 10}}
    oof = {:out_of_fuel, %{candidate: cand}}

    ranked = Numeric.rank([oof, big, med_uncert, small_low, med_cert, small_high])

    assert Enum.map(ranked, fn {:ok, d} -> d.candidate end) == [
             false,
             true,
             {:not, cand},
             {:not, true},
             {:and, cand, cand}
           ]
  end

  test "auto-selection chooses numeric on numeric books and refuses --on numeric on non-numeric books" do
    assert {:ok, Numeric} = Procedure.select(@stabilizer, Muro.Check.default_fuel())
    assert {:ok, Numeric} = Procedure.select(@tri_action, Muro.Check.default_fuel())
    assert {:ok, Numeric} = Procedure.select(@oscillator, Muro.Check.default_fuel())
    assert {:ok, Numeric} = Procedure.select(@cartpole_env, Muro.Check.default_fuel())
    assert {:ok, Numeric} = Procedure.select(@swimmer_env, Muro.Check.default_fuel())

    assert {:exit, 2, "", lines} =
             Muro.CLI.Synth.run(["examples/cshrl/envs/two_state.muro", "--on", "numeric"])

    assert Enum.join(lines, "\n") =~ "does not define Box"
  end

  @tag timeout: 120_000
  test "synthesizes and certifies 2D double-integrator stabilizer with zero axioms and proof erasure" do
    dir = tmp("stab")
    out = Path.join(dir, "stab_policy.muro")

    assert {:exit, 0, "", report} =
             Muro.CLI.Synth.run([@stabilizer, "--on", "numeric", "--out", out, "--json"])

    payload = report |> Enum.join("\n") |> JSON.decode!()
    assert payload["status"] == "certified"
    assert payload["certificate"] == "cegar-cshrl"
    assert payload["cegar"]["reachable_leaves"] > 0

    assert Muro.check_file(out) == :ok
    assert Muro.Check.axiom_lines() == []

    # Auto-selection without --on matches --on numeric.
    out_auto = Path.join(dir, "stab_policy_auto.muro")

    assert {:exit, 0, "", report_auto} =
             Muro.CLI.Synth.run([@stabilizer, "--out", out_auto, "--json"])

    payload_auto = report_auto |> Enum.join("\n") |> JSON.decode!()
    assert payload_auto["program"] == payload["program"]
    assert payload_auto["cegar"] == payload["cegar"]

    # Zero axioms/holes and all CSH-RL theorems
    # (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) present as evidence.
    assert {:ok, parsed} = Muro.Parser.parse(File.read!(out))
    refute Enum.any?(parsed, &(&1[:kind] == :axiom))
    refute has_hole?(parsed)

    for name <- @required_theorems do
      assert %{mode: :evidence, body: body} = Enum.find(parsed, &(&1[:name] == name)),
             "missing #{name} in stabilizer certificate"

      assert body != nil
    end

    # Evidence is erased from Elixir emit.
    assert {:ok, ex_src} = Muro.emit_file(out, SynthStabErasureTest)

    for name <- [
          "inv-tree",
          "leaf-valid-bool",
          "box-covered-bool",
          "cegar-init-covered",
          "concrete-inv-forever",
          "abs-coindHomo",
          "abs-policy-cshrl-optimal"
        ] do
      refute ex_src =~ name
      refute ex_src =~ String.replace(name, "-", "_")
    end
  end

  @tag timeout: 120_000
  test "synthesizes and certifies 3-action unstable numeric regulator requiring all three actions" do
    dir = tmp("tri")
    out = Path.join(dir, "tri_policy.muro")

    assert {:exit, 0, "", report} =
             Muro.CLI.Synth.run([@tri_action, "--on", "numeric", "--out", out, "--json"])

    payload = report |> Enum.join("\n") |> JSON.decode!()
    assert payload["status"] == "certified"
    assert payload["certificate"] == "cegar-cshrl"
    assert payload["program"] =~ "actDown"
    assert payload["program"] =~ "actHold"
    assert payload["program"] =~ "actUp"

    assert Muro.check_file(out) == :ok
    assert Muro.Check.axiom_lines() == []

    assert {:ok, parsed} = Muro.Parser.parse(File.read!(out))
    refute Enum.any?(parsed, &(&1[:kind] == :axiom))
    refute has_hole?(parsed)

    for name <- @required_theorems do
      assert %{mode: :evidence, body: body} = Enum.find(parsed, &(&1[:name] == name)),
             "missing #{name} in 3-action certificate"

      assert body != nil
    end

    # Verify deployed eval-policy stabilizes every integer state in init-box [96, 104].
    assert {:ok, host} = Host.open(@tri_action)
    assert {:ok, ex_src} = Muro.emit_file(out, SynthTriExecTest)
    [{mod, _}] = Code.compile_string(ex_src)

    for pos <- 96..104 do
      s0 = host.mk_state.([pos])

      final_s =
        Enum.reduce(1..host.horizon, s0, fn _, s ->
          act = mod.policy(s)
          {s2, r} = host.step.(s, Atom.to_string(act))
          assert r == 1
          [p2] = host.get_coords.(s2)
          assert p2 >= 94 and p2 <= 106
          s2
        end)

      assert final_s != nil
    end
  end

  @tag timeout: 180_000
  test "CartPole numeric synthesis regenerates examples/rl_cartpole_synth_policy.muro, checks with zero axioms, and emits valid WGSL" do
    assert Muro.check_file(@cartpole_env) == :ok
    assert Muro.Check.axiom_lines() == []

    assert Muro.check_file(@cartpole_pol) == :ok
    assert Muro.Check.axiom_lines() == []

    committed = File.read!(@cartpole_pol)
    assert {:ok, parsed} = Muro.Parser.parse(committed)
    refute Enum.any?(parsed, &(&1[:kind] == :axiom))
    refute has_hole?(parsed)

    for name <- @required_theorems ++ @gpu_theorems do
      assert %{mode: :evidence, body: body} = Enum.find(parsed, &(&1[:name] == name)),
             "missing #{name} in #{@cartpole_pol}"

      assert body != nil
    end

    # Regenerate from scratch with the general procedure (zero seeding).
    dir = tmp("cp_regen")
    out = Path.join(dir, "rl_cartpole_synth_policy.muro")

    assert {:exit, 0, "", report} =
             Muro.CLI.Synth.run([@cartpole_env, "--on", "numeric", "--out", out, "--json"])

    payload = report |> Enum.join("\n") |> JSON.decode!()
    assert payload["status"] == "certified"
    assert payload["certificate"] == "cegar-cshrl"
    assert payload["program"] == "if 2*x0 + x1 < 0 then actLeft else actRight"
    assert payload["cegar"]["reachable_leaves"] == 176
    assert payload["cegar"]["splits"] == 210

    regenerated = File.read!(out)
    assert strip_paths(regenerated) == strip_paths(committed)

    # Validate emitted WGSL including batchSynthPolicy.wgsl via naga.
    wgsl_dir = tmp("cp_wgsl")
    assert {:ok, paths} = Muro.emit_wgsl(@cartpole_pol, out: wgsl_dir)
    wgsl_files = Enum.filter(paths, &String.ends_with?(&1, ".wgsl"))
    basenames = Enum.map(wgsl_files, &Path.basename/1)
    assert "batchSynthPolicy.wgsl" in basenames

    synth_wgsl = File.read!(Path.join(wgsl_dir, "kernels/batchSynthPolicy.wgsl"))
    assert synth_wgsl =~ "@workgroup_size(64)"
    assert synth_wgsl =~ "3145728u"

    lib_rs = File.read!(Path.join(wgsl_dir, "src/lib.rs"))
    assert lib_rs =~ "pub fn batchSynthPolicy("
    refute lib_rs =~ "unsafe"

    naga_validate!(wgsl_files)

    # Verify proof erasure on Elixir emit.
    assert {:ok, ex_src} = Muro.emit_file(@cartpole_pol, SynthCartpoleErasureTest)

    for name <- [
          "inv-tree",
          "leaf-valid-bool",
          "box-covered-bool",
          "cegar-init-covered",
          "cegar-tree-valid",
          "concrete-inv-forever",
          "abs-coindHomo",
          "abs-policy-cshrl-optimal",
          "synthPolicyNat",
          "synth-policy-nat-agrees",
          "synth-policy-u32-no-overflow",
          "synth-policy-u32-witness-agrees",
          "batch-synth-policy-witness-agrees",
          "batch-synth-policy-lane"
        ] do
      refute ex_src =~ name
      refute ex_src =~ String.replace(name, "-", "_")
    end

    # Verify Cegar.evaluate / host compatibility on CartPole pole reset corners.
    assert {:ok, host} = Host.open(@cartpole_env)
    compiled = Code.compile_string(ex_src)
    {mod, _} = Enum.find(compiled, fn {m, _} -> m == SynthCartpoleErasureTest end)

    for th <- [-102, 0, 102], thd <- [-102, 0, 102] do
      u0 = host.bias + th
      u1 = host.bias + thd
      s = host.mk_state.([u0, u1])
      act = mod.policy(s)
      u32_act = mod.synthPolicyU32(u0, u1)
      expected_u32 = if act == :actLeft, do: 0, else: 1
      assert u32_act == expected_u32
    end
  end

  @tag timeout: 120_000
  test "proper subset of declared actions keeps absPolicy tied to deployed policy and proves policy-factors-through-abs (no silent fallback)" do
    dir = tmp("subset_actions")
    env_path = Path.join(dir, "stab_extra_action.muro")
    out_path = Path.join(dir, "stab_extra_action_pol.muro")
    File.write!(env_path, stabilizer_with_extra_action())

    assert {:exit, 0, "", report} =
             Muro.CLI.Synth.run([env_path, "--on", "numeric", "--out", out_path, "--json"])

    payload = report |> Enum.join("\n") |> JSON.decode!()
    assert payload["status"] == "certified"
    assert payload["program"] == "if -x0 - 2*x1 < 0 then actNeg else actPos"

    assert Muro.check_file(out_path) == :ok
    assert Muro.Check.axiom_lines() == []

    book_src = File.read!(out_path)
    assert {:ok, parsed} = Muro.Parser.parse(book_src)
    refute Enum.any?(parsed, &(&1[:kind] == :axiom))
    refute has_hole?(parsed)

    for name <- @required_theorems do
      assert %{mode: :evidence, body: body} = Enum.find(parsed, &(&1[:name] == name)),
             "missing #{name} in subset-action certificate"

      assert body != nil
    end

    # AbsState must carry one safe class per witnessed action (never collapsed to a constant).
    assert book_src =~ "absSafe-actNeg : AbsState"
    assert book_src =~ "absSafe-actPos : AbsState"
    refute book_src =~ "absSafe-actIdle"

    # Subcase B: a dead syntactic branch in PolicyProg proved unreachable on inv-tree
    # by hyperplane tightening still proves policy-factors-through-abs with zero axioms.
    assert {:ok, host} = Host.open(env_path)
    dead_feat = Features.linear([1, 0], -50, 1000, :axis)
    good_feat = Features.linear([-1, -2], 0, 1000, :diag)

    pol_dead =
      {:branch, {:feat, dead_feat}, {:action, "actIdle"},
       {:branch, {:feat, good_feat}, {:action, "actNeg"}, {:action, "actPos"}}}

    assert {:safe, cegar_dead} = Cegar.verify(host, pol_dead)
    refute Map.has_key?(cegar_dead.witnesses, "actIdle")
    assert {:ok, dead_src} = Book.render(host, pol_dead, cegar_dead, dir)
    dead_path = Path.join(dir, "stab_dead_branch_pol.muro")
    File.write!(dead_path, dead_src)
    assert Muro.check_file(dead_path) == :ok
    assert Muro.Check.axiom_lines() == []
    assert dead_src =~ "def TreeActionsOk"
    assert dead_src =~ "def policy-factors-through-abs"

    # Honest stop: never silently drop policy-factors-through-abs or emit a constant
    # absPolicy when an action has a non-empty tightened box without a witness, or when
    # witnesses / out_witness are missing.
    bad_missing_act = %{cegar_dead | witnesses: Map.delete(cegar_dead.witnesses, "actPos")}
    assert {:error, msg1} = Book.render(host, pol_dead, bad_missing_act, dir)
    assert msg1 =~ "actPos"

    bad_no_out = %{cegar_dead | out_witness: nil}
    assert {:error, msg2} = Book.render(host, pol_dead, bad_no_out, dir)
    assert msg2 =~ "outside inv-tree"

    bad_empty = %{cegar_dead | witnesses: %{}}
    assert {:error, msg3} = Book.render(host, pol_dead, bad_empty, dir)
    assert msg3 =~ "inside inv-tree"
  end

  @tag timeout: 120_000
  test "interior-only action witnesses are discovered in asymmetric boxes and narrow diagonal slices" do
    # 1. Asymmetric 1D box [93, 106]: leaf midpoint is 99 and corners are 93, 106,
    #    so naive leaf-corner/center sampling misses 100 (where actHold is selected).
    dir = tmp("interior_witness")
    env_path = Path.join(dir, "tri_asym.muro")
    out_path = Path.join(dir, "tri_asym_pol.muro")
    File.write!(env_path, tri_action_asymmetric())

    assert {:exit, 0, "", report} =
             Muro.CLI.Synth.run([env_path, "--on", "numeric", "--out", out_path, "--json"])

    payload = report |> Enum.join("\n") |> JSON.decode!()
    assert payload["status"] == "certified"
    assert payload["program"] =~ "actHold"

    assert Muro.check_file(out_path) == :ok
    assert Muro.Check.axiom_lines() == []

    book_src = File.read!(out_path)
    assert {:ok, parsed} = Muro.Parser.parse(book_src)
    refute Enum.any?(parsed, &(&1[:kind] == :axiom))
    refute has_hole?(parsed)

    for name <- @required_theorems do
      assert %{mode: :evidence, body: body} = Enum.find(parsed, &(&1[:name] == name)),
             "missing #{name} in asymmetric tri-action certificate"

      assert body != nil
    end

    assert book_src =~ "absSafe : Π (+ a : Action) → AbsState"

    # 2. 2D diagonal interior-only slice: 3*x + 7*y == 1 inside box x in [-10, -1],
    #    y in [1, 10] (bias 100 -> [90..99] x [101..110]). Corners, center, clamped bias,
    #    and +/-1 center neighbors all miss the two interior solutions (-2, 1) and (-9, 4),
    #    exercising the sound branch-and-bound bisection witness search.
    fake_host = %{
      actions: ["actA", "actB", "actC"],
      num_dims: 2,
      bias: 100,
      init_box: [{90, 99}, {101, 110}],
      safe_box: [{90, 99}, {101, 110}],
      horizon: 5,
      reward_max: 1,
      mk_state: fn coords -> coords end,
      get_coords: fn coords -> coords end,
      step: fn coords, _act -> {coords, 1} end,
      step_box: fn box, _act -> box end
    }

    f_lt = Features.linear([3, 7], 1, 100, :linear)
    f_gt = Features.linear([-3, -7], -1, 100, :linear)

    diag_pol =
      {:branch, {:feat, f_lt}, {:action, "actA"},
       {:branch, {:feat, f_gt}, {:action, "actB"}, {:action, "actC"}}}

    assert {:safe, cegar_diag} = Cegar.verify(fake_host, diag_pol)
    assert Map.has_key?(cegar_diag.witnesses, "actA")
    assert Map.has_key?(cegar_diag.witnesses, "actB")
    assert Map.has_key?(cegar_diag.witnesses, "actC")

    c_pt = Map.fetch!(cegar_diag.witnesses, "actC")
    assert Cegar.in_tree?(cegar_diag.tree, c_pt)
    assert Cegar.eval_policy(diag_pol, c_pt) == "actC"
    assert c_pt in [[98, 101], [91, 104]]
  end

  test "missing InBoxAt exits 2 with a clear error and Cegar.verify rejects init_box outside safe_box" do
    dir = tmp("missing_in_box_at")
    env_path = Path.join(dir, "no_in_box_at.muro")
    File.write!(env_path, tri_action_without_in_box_at())

    assert Muro.check_file(env_path) == :ok

    for args <- [[env_path, "--on", "numeric"], [env_path]] do
      assert {:exit, 2, "", lines} = Muro.CLI.Synth.run(args)
      assert Enum.join(lines, "\n") =~ "numeric environment book does not define InBoxAt"
    end

    # Direct Cegar.verify/3 call must refuse init_box extending outside safe_box.
    assert {:ok, host} = Host.open(@tri_action)
    bad_host = %{host | init_box: [{90, 104}]}

    assert {:real_cex, %{fail_step: 0, start: [90]}} =
             Cegar.verify(bad_host, {:action, "actHold"})
  end

  test "unwritable directory returns a clean CLI exit 2 storage error without raising File.Error" do
    dir = tmp("unwritable")
    ro = Path.join(dir, "ro")
    File.mkdir_p!(ro)
    File.chmod!(ro, 0o555)

    try do
      assert {:exit, 2, "", lines1} =
               Muro.CLI.Synth.run([
                 @tri_action,
                 "--on",
                 "numeric",
                 "--out",
                 Path.join(ro, "out.muro")
               ])

      assert Enum.join(lines1, "\n") =~ "could not write a temporary book"

      assert {:exit, 2, "", lines2} =
               Muro.CLI.Synth.run([
                 @tri_action,
                 "--on",
                 "numeric",
                 "--out",
                 Path.join([ro, "nested", "out.muro"])
               ])

      assert Enum.join(lines2, "\n") =~ "could not write a temporary book"

      # Simulates stdout mode when the anchor directory is read-only.
      assert {:error, :storage, msg} = Cegis.run(@tri_action, anchor: ro)
      assert msg =~ "could not write a temporary book"
    after
      File.chmod!(ro, 0o755)
    end
  end

  @tag timeout: 180_000
  test "GPU emission respects custom actToU32 encodings, formally proves deployed-policy agreement, validates via naga, and catches tampering" do
    dir = tmp("gpu_custom_act")

    # 1. 2D GPU environment with custom non-constructor-order actToU32 (7, 2, 9) and unused actIdle.
    env2_path = Path.join(dir, "stab3_gpu.muro")
    out2_path = Path.join(dir, "stab3_gpu_pol.muro")

    env2_src =
      stabilizer_with_extra_action()
      |> String.replace(
        "import \"std:word.muro\"\n",
        "import \"std:gpu.muro\"\nimport \"std:word.muro\"\n"
      )
      |> String.replace(
        "  actIdle : Action\n",
        """
          actIdle : Action

        def actToU32 : run Π (a : Action) → U32 :=
          λ (a : Action) →
            match a motive (λ _ → U32)
              | actNeg => toU32 7
              | actPos => toU32 2
              | actIdle => toU32 9
        """
      )

    File.write!(env2_path, env2_src)

    assert {:exit, 0, "", _report} =
             Muro.CLI.Synth.run([env2_path, "--on", "numeric", "--out", out2_path, "--json"])

    assert Muro.check_file(out2_path) == :ok
    assert Muro.Check.axiom_lines() == []

    pol2_src = File.read!(out2_path)
    assert {:ok, parsed2} = Muro.Parser.parse(pol2_src)
    refute Enum.any?(parsed2, &(&1[:kind] == :axiom))
    refute has_hole?(parsed2)

    for name <- @required_theorems ++ @gpu_theorems do
      assert %{mode: :evidence, body: body} = Enum.find(parsed2, &(&1[:name] == name)),
             "missing #{name} in 2D custom actToU32 GPU certificate"

      assert body != nil
    end

    wgsl2_dir = Path.join(dir, "wgsl2")
    assert {:ok, paths2} = Muro.emit_wgsl(out2_path, out: wgsl2_dir)
    wgsl2_files = Enum.filter(paths2, &String.ends_with?(&1, ".wgsl"))
    wgsl2 = File.read!(Path.join(wgsl2_dir, "kernels/batchSynthPolicy.wgsl"))
    assert wgsl2 =~ "select(2u, 7u,"

    naga_validate!(wgsl2_files)

    # Tampering with synthPolicyU32 action code (7 -> 0) must be refused by Muro's checker!
    tampered_path = Path.join(dir, "stab3_gpu_pol_tampered.muro")

    File.write!(
      tampered_path,
      String.replace(pol2_src, "| wtrue => toU32 7", "| wtrue => toU32 0")
    )

    assert {:error, tamper_msg} = Muro.check_file(tampered_path)
    assert tamper_msg =~ "synth-policy-u32-witness-agrees"

    # Tampering with synthPolicyNat action code (7 -> 0) must be refused on synth-policy-nat-agrees!
    tampered_nat_path = Path.join(dir, "stab3_gpu_pol_tampered_nat.muro")

    File.write!(
      tampered_nat_path,
      String.replace(pol2_src, "| true => (toU32 7)", "| true => (toU32 0)")
    )

    assert {:error, tamper_nat_msg} = Muro.check_file(tampered_nat_path)
    assert tamper_nat_msg =~ "synth-policy-nat-agrees"

    # Runtime check on emitted Elixir module: synthPolicyU32 agrees with actToU32(policy(s)).
    assert {:ok, ex2_src} = Muro.emit_file(out2_path, SynthCustomAct2DTest)
    compiled2 = Code.compile_string(ex2_src)
    {mod2, _} = Enum.find(compiled2, fn {m, _} -> m == SynthCustomAct2DTest end)
    assert {:ok, host2} = Host.open(env2_path)

    for p <- [-4, 0, 4], v <- [-4, 0, 4] do
      u0 = host2.bias + p
      u1 = host2.bias + v
      s = host2.mk_state.([u0, u1])
      assert mod2.synthPolicyU32(u0, u1) == mod2.actToU32(mod2.policy(s))
    end

    # Compound PredProg (`andp` / `notp`) GPU certificate checks cleanly with zero axioms.
    f1 = Features.linear([-1, -2], 0, 1000, :diag)
    f_dead = Features.linear([1, 0], -50, 1000, :axis)

    pol_equiv =
      {:branch, {:and, {:feat, f1}, {:not, {:feat, f_dead}}}, {:action, "actNeg"},
       {:action, "actPos"}}

    assert {:safe, cegar_equiv} = Cegar.verify(host2, pol_equiv)
    assert {:ok, comp_src} = Book.render(host2, pol_equiv, cegar_equiv, dir)
    comp_path = Path.join(dir, "stab3_gpu_comp.muro")
    File.write!(comp_path, comp_src)
    assert Muro.check_file(comp_path) == :ok
    assert Muro.Check.axiom_lines() == []

    # 2. 1D GPU environment with custom reversed actToU32 (20, 10, 30) and asymmetric box.
    env1_path = Path.join(dir, "tri_gpu.muro")
    out1_path = Path.join(dir, "tri_gpu_pol.muro")

    env1_src =
      tri_action_asymmetric()
      |> String.replace(
        "import \"std:word.muro\"\n",
        "import \"std:gpu.muro\"\nimport \"std:word.muro\"\n"
      )
      |> String.replace(
        "  actUp   : Action\n",
        """
          actUp   : Action

        def actToU32 : run Π (a : Action) → U32 :=
          λ (a : Action) →
            match a motive (λ _ → U32)
              | actDown => toU32 20
              | actHold => toU32 10
              | actUp   => toU32 30
        """
      )

    File.write!(env1_path, env1_src)

    assert {:exit, 0, "", _report1} =
             Muro.CLI.Synth.run([env1_path, "--on", "numeric", "--out", out1_path, "--json"])

    assert Muro.check_file(out1_path) == :ok
    assert Muro.Check.axiom_lines() == []

    pol1_src = File.read!(out1_path)
    assert {:ok, parsed1} = Muro.Parser.parse(pol1_src)

    for name <- @required_theorems ++ @gpu_theorems do
      assert %{mode: :evidence, body: body} = Enum.find(parsed1, &(&1[:name] == name)),
             "missing #{name} in 1D custom actToU32 GPU certificate"

      assert body != nil
    end

    wgsl1_dir = Path.join(dir, "wgsl1")
    assert {:ok, paths1} = Muro.emit_wgsl(out1_path, out: wgsl1_dir)
    wgsl1_files = Enum.filter(paths1, &String.ends_with?(&1, ".wgsl"))
    wgsl1 = File.read!(Path.join(wgsl1_dir, "kernels/batchSynthPolicy.wgsl"))
    assert wgsl1 =~ "10u" and wgsl1 =~ "20u" and wgsl1 =~ "30u"

    naga_validate!(wgsl1_files)

    # 3. GPU environment importing std:gpu.muro without declaring actToU32 emits synthActToU32
    #    and checks all GPU theorems cleanly with zero axioms.
    env_no_act_path = Path.join(dir, "tri_gpu_no_act.muro")
    out_no_act_path = Path.join(dir, "tri_gpu_no_act_pol.muro")

    env_no_act_src =
      File.read!(@tri_action)
      |> String.replace(
        "import \"std:word.muro\"\n",
        "import \"std:gpu.muro\"\nimport \"std:word.muro\"\n"
      )

    File.write!(env_no_act_path, env_no_act_src)

    assert {:exit, 0, "", _report_na} =
             Muro.CLI.Synth.run([env_no_act_path, "--on", "numeric", "--out", out_no_act_path])

    assert Muro.check_file(out_no_act_path) == :ok
    assert Muro.Check.axiom_lines() == []
    assert File.read!(out_no_act_path) =~ "def synthActToU32 : run"
  end

  @tag timeout: 120_000
  test "synthesizes and certifies 2D factored graded-reward oscillator with zero axioms and proof erasure" do
    assert Muro.check_file(@oscillator) == :ok
    assert Muro.Check.axiom_lines() == []

    dir = tmp("osc")
    out = Path.join(dir, "osc_policy.muro")

    assert {:exit, 0, "", report} =
             Muro.CLI.Synth.run([@oscillator, "--on", "numeric", "--out", out, "--json"])

    payload = report |> Enum.join("\n") |> JSON.decode!()
    assert payload["status"] == "certified"
    assert payload["certificate"] == "cegar-cshrl"
    assert payload["cegar"]["reachable_leaves"] > 0
    assert payload["cegar"]["cert_rate_num"] >= 106 * payload["cegar"]["cert_rate_den"]

    assert Muro.check_file(out) == :ok
    assert Muro.Check.axiom_lines() == []

    assert {:ok, parsed} = Muro.Parser.parse(File.read!(out))
    refute Enum.any?(parsed, &(&1[:kind] == :axiom))
    refute has_hole?(parsed)

    for name <- @graded_theorems do
      assert %{mode: :evidence, body: body} = Enum.find(parsed, &(&1[:name] == name)),
             "missing #{name} in oscillator certificate"

      assert body != nil
    end

    # Evidence is erased from Elixir emit, and deployed policy beats certified bound.
    assert {:ok, ex_src} = Muro.emit_file(out, SynthOscErasureTest)

    for name <- [
          "inv-tree",
          "leaf-valid-bool",
          "cegar-init-covered",
          "concrete-inv-forever",
          "concrete-init-return-bound",
          "abs-coindHomo",
          "abs-policy-cshrl-optimal"
        ] do
      refute ex_src =~ name
      refute ex_src =~ String.replace(name, "-", "_")
    end

    assert {:ok, host} = Host.open(@oscillator)
    compiled = Code.compile_string(ex_src)
    {mod, _} = Enum.find(compiled, fn {m, _} -> m == SynthOscErasureTest end)
    rate_num = payload["cegar"]["cert_rate_num"]
    rate_den = payload["cegar"]["cert_rate_den"]
    phi_max = payload["cegar"]["phi_max"]

    for x0 <- [98, 100, 102], x1 <- [98, 100, 102] do
      s0 = host.mk_state.([x0, x1])

      {_, _, total_ret} =
        Enum.reduce(1..host.horizon, {s0, 0, 0}, fn _, {s, phi, acc} ->
          act = mod.policy_at(phi, s)
          {s2, r} = mod.step(s, act)
          [nx0, nx1] = host.get_coords.(s2)
          assert nx0 >= 80 and nx0 <= 120
          assert nx1 >= 80 and nx1 <= 120
          {s2, mod.next_phase(phi), acc + r}
        end)

      assert rate_den * total_ret + phi_max >= rate_num * host.horizon
      assert total_ret > host.reward_offset * host.horizon
    end
  end

  @tag timeout: 240_000
  test "Swimmer numeric synthesis regenerates examples/rl_swimmer_synth_policy.muro and checks with zero axioms" do
    assert Muro.check_file(@swimmer_base) == :ok
    assert Muro.Check.axiom_lines() == []

    assert Muro.check_file(@swimmer_env) == :ok
    assert Muro.Check.axiom_lines() == []

    assert Muro.check_file(@swimmer_pol) == :ok
    assert Muro.Check.axiom_lines() == []

    committed = File.read!(@swimmer_pol)
    assert {:ok, parsed} = Muro.Parser.parse(committed)
    refute Enum.any?(parsed, &(&1[:kind] == :axiom))
    refute has_hole?(parsed)

    for name <- @graded_theorems ++ @graded_gpu_theorems ++ @faithful_swimmer_theorems do
      assert %{mode: :evidence, body: body} = Enum.find(parsed, &(&1[:name] == name)),
             "missing #{name} in #{@swimmer_pol}"

      assert body != nil
    end

    # Verify walled set-quotient and faithful 9-action structure (no fiat failure, no absPolicy in absActToQ).
    assert committed =~ "def QState : spec Type := Quot AbsState AbsEquiv"
    assert committed =~ "def QNat : spec Type := Quot Nat NatEq"

    assert committed =~
             "def absToQ : evidence Π (s : AbsState) → QState :=\n  λ (s : AbsState) → qcls s"

    assert committed =~ "quotIndPath AbsState AbsEquiv"
    assert committed =~ "quotIndPath2 AbsState AbsEquiv"
    assert committed =~ "def safe-shell-0 : evidence Box :="
    assert committed =~ "def safe-shell-4 : evidence Box := safe-box"

    assert committed =~
             "def absShellReward-0 : evidence Nat :=\n  reward-box-lo safe-shell-0 (mkAct tZero tZero)"

    assert committed =~
             "def absShellReward-4 : evidence Nat :=\n  reward-box-lo safe-shell-4 (mkAct tZero tZero)"

    assert committed =~ "def absSafeReward : evidence Nat :=\n  absShellReward-4"

    assert committed =~ "policy-at (fst (embed s)) (snd (embed s))"
    assert committed =~ "tierToQAct (absTier (absMove s a))"
    refute committed =~ "c-action-eq"

    # Regenerate from scratch using the general synthesizer (zero seeding).
    # CPU-only mode keeps this non-:gpu test deterministic and independent of cold wgpu builds;
    # live GPU-batched Swimmer synthesis and bit-exact GPU-vs-CPU parity run in the :gpu suite.
    dir = tmp("swimmer_regen")
    out = Path.join(dir, "rl_swimmer_synth_policy.muro")

    assert {:exit, 0, "", report} =
             Muro.CLI.Synth.run([@swimmer_env, "--on", "numeric", "--out", out, "--json"],
               gpu: false
             )

    payload = report |> Enum.join("\n") |> JSON.decode!()
    assert payload["status"] == "certified"
    assert payload["certificate"] == "cegar-cshrl"
    assert payload["cegar"]["period"] == 30
    assert payload["cegar"]["cert_rate_num"] == 65_876
    assert payload["cegar"]["cert_rate_den"] == 1
    assert payload["cegar"]["phi_max"] == 29_436

    regenerated = File.read!(out)
    assert strip_paths(regenerated) == strip_paths(committed)
  end

  @tag timeout: 180_000
  test "Swimmer policy book emits valid WGSL via naga and erases evidence in Elixir" do
    # Validate all emitted WGSL shaders (17 Swimmer physics kernels + batchSynthPolicy + batchNextPhase) via naga.
    wgsl_dir = tmp("swimmer_wgsl")
    assert {:ok, paths} = Muro.emit_wgsl(@swimmer_pol, out: wgsl_dir)
    wgsl_files = Enum.filter(paths, &String.ends_with?(&1, ".wgsl"))
    basenames = Enum.map(wgsl_files, &Path.basename/1)
    assert "batchSynthPolicy.wgsl" in basenames
    assert "batchNextPhase.wgsl" in basenames
    assert "batchReward.wgsl" in basenames
    assert "batchJointDrive1.wgsl" in basenames
    assert length(wgsl_files) == 19

    lib_rs = File.read!(Path.join(wgsl_dir, "src/lib.rs"))
    assert lib_rs =~ "pub fn batchSynthPolicy("
    assert lib_rs =~ "pub fn batchNextPhase("
    refute lib_rs =~ "unsafe"

    naga_validate!(wgsl_files)

    # Verify proof erasure on Elixir emit and U32/exact phase-policy agreement.
    assert {:ok, ex_src} = Muro.emit_file(@swimmer_pol, SynthSwimmerErasureTest)

    for name <- [
          "inv-tree",
          "leaf-valid-bool",
          "cegar-init-covered",
          "cegar-leaf-",
          "concrete-inv-forever",
          "concrete-init-return-bound",
          "abs-coindHomo",
          "abs-policy-cshrl-optimal",
          "abs-move-sound",
          "safe-corner-exit-witness",
          "c-tier-safe-le-tube",
          "concrete-init-beats-all-const-actions",
          "synth-policy-u32-agrees-all-phases",
          "next-phase-u32-agrees-all-phases",
          "batch-synth-policy-lane",
          "batch-next-phase-lane"
        ] do
      refute ex_src =~ name
      refute ex_src =~ String.replace(name, "-", "_")
    end

    assert {:ok, host} = Host.open(@swimmer_env)
    compiled = Code.compile_string(ex_src)
    {mod, _} = Enum.find(compiled, fn {m, _} -> m == SynthSwimmerErasureTest end)
    s0 = host.mk_state.([1_048_576, 1_048_576, 1_048_576, 1_048_576, 1_048_576])

    for phi <- 0..29 do
      assert mod.synthPolicyU32(phi) == mod.actToU32(mod.policy_at(phi, s0))
      assert mod.nextPhaseU32(phi) == mod.next_phase(phi)
    end
  end

  @tag timeout: 120_000
  test "Swimmer numeric synthesis catches GPU and rate-bound tampering" do
    committed = File.read!(@swimmer_pol)
    dir = tmp("swimmer_tamper")

    # Tampering with synthPolicyU32 action code must be refused by Muro's checker.
    tampered_gpu = Path.join(dir, "swimmer_tampered_gpu.muro")

    File.write!(
      tampered_gpu,
      committed
      |> String.replace(
        "import \"rl_swimmer_numeric.muro\"",
        "import \"#{Path.expand(@swimmer_env)}\""
      )
      |> String.replace("| wtrue => toU32 0 |", "| wtrue => toU32 1 |")
    )

    assert {:error, msg_gpu} = Muro.check_file(tampered_gpu)
    assert msg_gpu =~ "synth-policy-u32-agrees-all-phases"

    # Tampering with cert-rate-num upward must be refused by Muro's checker.
    tampered_rate = Path.join(dir, "swimmer_tampered_rate.muro")

    File.write!(
      tampered_rate,
      committed
      |> String.replace(
        "import \"rl_swimmer_numeric.muro\"",
        "import \"#{Path.expand(@swimmer_env)}\""
      )
      |> String.replace(
        "def cert-rate-num : run Nat := 65876",
        "def cert-rate-num : run Nat := 65950"
      )
    )

    assert {:error, msg_rate} = Muro.check_file(tampered_rate)
    assert msg_rate =~ "cegar-leaf-"
  end

  @tag timeout: 120_000
  test "Swimmer faithful abstraction refuses cert-rate-num=0 and absPolicy tampering" do
    committed = File.read!(@swimmer_pol)
    dir = tmp("swimmer_faithful_tamper")

    tampered_zero = Path.join(dir, "swimmer_tampered_rate_zero.muro")

    File.write!(
      tampered_zero,
      committed
      |> String.replace(
        "import \"rl_swimmer_numeric.muro\"",
        "import \"#{Path.expand(@swimmer_env)}\""
      )
      |> String.replace(
        "def cert-rate-num : run Nat := 65876",
        "def cert-rate-num : run Nat := 0"
      )
    )

    assert {:error, msg_zero} = Muro.check_file(tampered_zero)
    assert msg_zero =~ "c-tier-safe-le-tube"
    assert msg_zero =~ "c-core-coast-ub-lt-cert"
    assert msg_zero =~ "const-cap-lt-cert"

    tampered_pol = Path.join(dir, "swimmer_tampered_abspolicy.muro")

    File.write!(
      tampered_pol,
      committed
      |> String.replace(
        "import \"rl_swimmer_numeric.muro\"",
        "import \"#{Path.expand(@swimmer_env)}\""
      )
      |> String.replace(
        "| qtSafe-4 => (mkAct tZero tZero)",
        "| qtSafe-4 => (mkAct tPos tZero)"
      )
    )

    assert {:error, msg_pol} = Muro.check_file(tampered_pol)
    assert msg_pol =~ "abs-homo-policy-correct"
    assert msg_pol =~ "abs-shell-reward-sound-4"
  end

  @tag timeout: 60_000
  test "GpuEval checks Muro rollout kernels via naga, extracts generic DAGs, probes cold cache safely, and locks crate staging" do
    # 1. Checked Muro rollout kernels (zero axioms, zero holes) emit naga-valid WGSL,
    #    and zero hand-written WGSL strings remain in lib/muro/synth/numeric/gpu_eval.ex.
    eval_path = GpuEval.eval_kernels_path()
    assert Muro.check_file(eval_path) == :ok
    assert Muro.Check.axiom_lines() == []

    assert {:ok, parsed_eval} = Muro.Parser.parse(File.read!(eval_path))
    refute Enum.any?(parsed_eval, &(&1[:kind] == :axiom))
    refute has_hole?(parsed_eval)

    eval_wgsl_dir = tmp("gpu_eval_kernels_wgsl")
    assert {:ok, eval_paths} = Muro.emit_wgsl(eval_path, out: eval_wgsl_dir)
    eval_wgsls = Enum.filter(eval_paths, &String.ends_with?(&1, ".wgsl"))
    eval_basenames = Enum.map(eval_wgsls, &Path.basename(&1, ".wgsl")) |> Enum.sort()
    assert eval_basenames == Enum.sort(GpuEval.eval_kernel_names())
    naga_validate!(eval_wgsls)

    gpu_eval_src = File.read!("lib/muro/synth/numeric/gpu_eval.ex")
    refute gpu_eval_src =~ "@compute"
    refute gpu_eval_src =~ "@workgroup_size"
    refute gpu_eval_src =~ "var<storage"
    refute gpu_eval_src =~ "SHADER_"

    # 2. Generic DAG extraction on 5D Swimmer (zero hardcoded kernel names or omitted dims).
    assert {:ok, sw_host} = Host.open(@swimmer_env)
    assert {:ok, sw_plan} = GpuEval.extract_plan(sw_host)
    assert sw_plan.num_dims == 5
    assert sw_plan.num_state_fields == 5
    assert length(sw_plan.dim_to_state) == 5
    assert length(Enum.uniq(sw_plan.dim_to_state)) == 5
    assert length(sw_plan.env_kernels) == 14
    assert length(sw_plan.ops) == 22

    # 3. Generic DAG extraction on an independent 2D wide-reward GPU book (proving no Swimmer hardcoding).
    dir = tmp("gpu_eval_2d")
    book_2d = Path.join(dir, "wide_2d.muro")
    File.write!(book_2d, Muro.Test.GpuEvalFixture.wide_2d_book())
    assert Muro.check_file(book_2d) == :ok
    assert Muro.Check.axiom_lines() == []

    assert {:ok, host_2d} = Host.open(book_2d)
    assert {:ok, plan_2d} = GpuEval.extract_plan(host_2d)
    assert plan_2d.num_dims == 2
    assert plan_2d.num_state_fields == 2
    assert plan_2d.dim_to_state == [0, 1]

    assert Enum.sort(Enum.map(plan_2d.env_kernels, &elem(&1, 0))) ==
             ["batchNextX0", "batchNextX1", "batchRew"]

    wgsl_2d_dir = Path.join(dir, "wgsl_2d")
    assert {:ok, paths_2d} = Muro.emit_wgsl(book_2d, out: wgsl_2d_dir)
    naga_validate!(Enum.filter(paths_2d, &String.ends_with?(&1, ".wgsl")))

    # 4. Cold-cache pre-probe skips cargo build cleanly without blocking or timing out.
    cold_dir = tmp("gpu_eval_cold")
    prev_shared = System.get_env("MURO_TEST_SHARED_TMP")

    try do
      System.put_env("MURO_TEST_SHARED_TMP", cold_dir)
      t0 = System.monotonic_time(:millisecond)
      assert :unavailable = GpuEval.open(sw_host, driver_probe: fn -> false end)
      assert :unavailable = GpuEval.open(sw_host, build_runner: false)
      assert :unavailable = GpuEval.open(sw_host, gpu: false)
      elapsed_ms = System.monotonic_time(:millisecond) - t0
      assert elapsed_ms < 5_000
      refute File.exists?(Path.join(cold_dir, "muro_gpu_target"))
    after
      if prev_shared,
        do: System.put_env("MURO_TEST_SHARED_TMP", prev_shared),
        else: System.delete_env("MURO_TEST_SHARED_TMP")
    end

    assert {:ok, osc_host} = Host.open(@oscillator)
    assert :unavailable = GpuEval.open(osc_host)

    # 5. Concurrent crate/cache locking and atomic directory publish.
    lock_base = Path.join(dir, "shared_crate")
    counter = :counters.new(2, [:atomics])

    tasks =
      for _ <- 1..2 do
        Task.async(fn ->
          GpuEval.with_file_lock(lock_base, fn ->
            :counters.add(counter, 1, 1)
            active = :counters.get(counter, 1)
            if active > :counters.get(counter, 2), do: :counters.put(counter, 2, active)
            Process.sleep(40)
            :counters.sub(counter, 1, 1)
            :locked_ok
          end)
        end)
      end

    assert Enum.map(tasks, &Task.await(&1, 10_000)) == [:locked_ok, :locked_ok]
    assert :counters.get(counter, 2) == 1

    # Stale lock held by a dead PID is recovered automatically.
    stale_lock = lock_base <> ".lock"
    File.mkdir_p!(stale_lock)
    File.write!(Path.join(stale_lock, "pid"), "99999999")
    assert :recovered = GpuEval.with_file_lock(lock_base, fn -> :recovered end, 5_000)

    # Atomic publish replaces existing target directory cleanly.
    stage_a = Path.join(dir, "stage_a")
    stage_b = Path.join(dir, "stage_b")
    target = Path.join(dir, "published")
    File.mkdir_p!(stage_a)
    File.write!(Path.join(stage_a, "v.txt"), "v1")
    assert :ok = GpuEval.publish_dir(stage_a, target)
    assert File.read!(Path.join(target, "v.txt")) == "v1"

    File.mkdir_p!(stage_b)
    File.write!(Path.join(stage_b, "v.txt"), "v2")
    assert :ok = GpuEval.publish_dir(stage_b, target)
    assert File.read!(Path.join(target, "v.txt")) == "v2"
  end

  @tag timeout: 180_000
  test "Swimmer faithful abstraction refuses absPolicy qtTube arm and policy-at tampering" do
    committed = File.read!(@swimmer_pol)
    dir = tmp("swimmer_faithful_tamper_tube_policy")

    tampered_tube = Path.join(dir, "swimmer_tampered_abspolicy_qttube.muro")

    File.write!(
      tampered_tube,
      committed
      |> String.replace(
        "import \"rl_swimmer_numeric.muro\"",
        "import \"#{Path.expand(@swimmer_env)}\""
      )
      |> String.replace(
        "| qtTube => policy-at (fst (embed s)) (snd (embed s))",
        "| qtTube => (mkAct tZero tZero)"
      )
    )

    assert {:error, msg_tube} = Muro.check_file(tampered_tube)
    assert msg_tube =~ "policy-factors-through-abs"
    assert msg_tube =~ "abs-homo-policy-correct"
    assert msg_tube =~ "c-abs-bellman-tier"

    tampered_policy_at = Path.join(dir, "swimmer_tampered_policy_at.muro")

    File.write!(
      tampered_policy_at,
      committed
      |> String.replace(
        "import \"rl_swimmer_numeric.muro\"",
        "import \"#{Path.expand(@swimmer_env)}\""
      )
      |> String.replace(
        "mkAct (eval-policy-JointTorque axis-prog-0 phi s) (eval-policy-JointTorque axis-prog-1 phi s)",
        "mkAct (eval-policy-JointTorque axis-prog-1 phi s) (eval-policy-JointTorque axis-prog-0 phi s)"
      )
    )

    assert {:error, msg_pol_at} = Muro.check_file(tampered_policy_at)
    assert msg_pol_at =~ "c-abs-move-sound-3"
    assert msg_pol_at =~ "abs-homo-policy-correct"
    assert msg_pol_at =~ "c-abs-bellman-tier"
    assert msg_pol_at =~ "synth-policy-u32-agrees-all-phases"
    assert msg_pol_at =~ "batch-synth-policy-witness-agrees"
  end

  @tag timeout: 120_000
  test "Host.open guards non-public reward-box-hi and BookGradedFaithful certifies const_chains: nil" do
    dir = tmp("reward_box_hi_guard")

    # 1. Non-public (`run internal`), `evidence`, non-evidence soundness proof,
    #    and wrong-signature `reward-box-hi` all check cleanly in Muro and open
    #    with `has_reward_box_hi: false` and `reward_box_hi: nil` (no crash).
    for variant <- [:run_internal, :evidence, :non_evidence_sound, :bad_type] do
      env_path = Path.join(dir, "flat_faithful_#{variant}.muro")
      File.write!(env_path, flat_faithful_graded_book(variant))

      assert Muro.check_file(env_path) == :ok
      assert Muro.Check.axiom_lines() == []

      assert {:ok, host} = Host.open(env_path)
      assert host.mode == :graded
      assert host.action_spec.kind == :flat
      refute host.has_reward_box_hi
      assert host.reward_box_hi == nil
    end

    # 2. Public `run` `reward-box-hi` paired with `evidence` `reward-box-hi-sound`
    #    is detected and callable.
    pub_path = Path.join(dir, "flat_faithful_public_run.muro")
    File.write!(pub_path, flat_faithful_graded_book(:public_run))
    assert Muro.check_file(pub_path) == :ok
    assert Muro.Check.axiom_lines() == []

    assert {:ok, pub_host} = Host.open(pub_path)
    assert pub_host.has_reward_box_hi
    assert is_function(pub_host.reward_box_hi, 2)
    assert pub_host.reward_box_hi.(pub_host.init_box, "actUp") == 109

    # 3. BookGradedFaithful on a flat-action graded book with `const_chains: nil`
    #    both when `has_reward_box_hi` is false (`run internal`) and when it is
    #    true but constant actions do not contract inside `safe-box`.
    pol_p2 =
      {:periodic,
       {:branch, {:feat, Features.osc(0, 1, 2)}, {:action, "actUp"}, {:action, "actDown"}}, 2}

    for {label, env_path, expect_hi?} <- [
          {"run_internal", Path.join(dir, "flat_faithful_run_internal.muro"), false},
          {"public_run", pub_path, true}
        ] do
      assert {:ok, host} = Host.open(env_path)
      assert host.has_reward_box_hi == expect_hi?
      assert {:safe, cegar} = Cegar.verify_graded(host, pol_p2)
      assert cegar.period == 2
      assert cegar.cert_rate_den == 1

      assert {:ok, plan} = BookGradedFaithful.plan(host, pol_p2, cegar)
      assert plan.const_chains == nil

      assert {:ok, pol_src} = Book.render(host, pol_p2, cegar, dir)
      out_path = Path.join(dir, "flat_faithful_pol_#{label}.muro")
      File.write!(out_path, pol_src)

      assert Muro.check_file(out_path) == :ok
      assert Muro.Check.axiom_lines() == []

      assert {:ok, parsed} = Muro.Parser.parse(pol_src)
      refute Enum.any?(parsed, &(&1[:kind] == :axiom))
      refute has_hole?(parsed)

      for name <-
            @graded_theorems ++
              ~w(
                abs-move-sound
                abs-safe-reward-sound
                abs-phase-action-reward-lo
                abs-safe-action-reward-lo
                safe-corner-exit-witness
                c-tier-safe-le-tube
                c-abs-bellman-fixed
              ) do
        assert %{mode: :evidence, body: body} = Enum.find(parsed, &(&1[:name] == name)),
               "missing #{name} in flat faithful certificate (#{label})"

        assert body != nil
      end

      assert pol_src =~ "def QState : spec Type := Quot AbsState AbsEquiv"
      refute Enum.any?(parsed, &(&1[:name] == "concrete-init-beats-all-const-actions"))
      refute pol_src =~ "def concrete-init-beats-all-const-actions"

      if expect_hi? do
        assert %{mode: :evidence, body: b1} =
                 Enum.find(parsed, &(&1[:name] == "abs-phase-action-reward-hi"))

        assert %{mode: :evidence, body: b2} =
                 Enum.find(parsed, &(&1[:name] == "abs-safe-action-reward-hi"))

        assert b1 != nil and b2 != nil

        assert pol_src =~
                 "abs-shell-action-reward-lo-0\n\ndef abs-phase-action-reward-hi : evidence"
      else
        refute Enum.any?(parsed, &(&1[:name] == "abs-phase-action-reward-hi"))
        refute Enum.any?(parsed, &(&1[:name] == "abs-safe-action-reward-hi"))
        refute pol_src =~ "def abs-phase-action-reward-hi"
        refute pol_src =~ "def abs-safe-action-reward-hi"
      end
    end

    # End-to-end CLI synthesis on the `run internal` `reward-box-hi` book succeeds without crashing.
    cli_out = Path.join(dir, "flat_faithful_cli_out.muro")

    assert {:exit, 0, "", report} =
             Muro.CLI.Synth.run([
               Path.join(dir, "flat_faithful_run_internal.muro"),
               "--on",
               "numeric",
               "--out",
               cli_out,
               "--json"
             ])

    payload = report |> Enum.join("\n") |> JSON.decode!()
    assert payload["status"] == "certified"
    assert Muro.check_file(cli_out) == :ok
  end

  @tag timeout: 120_000
  test "factored-action survival-mode books synthesize and certify with zero axioms (both StayOrMove-only and step-box-moves)" do
    dir = tmp("factored_survival")

    for {label, with_moves?} <- [{"stay_or_move", false}, {"step_box_moves", true}] do
      env_path = Path.join(dir, "factored_surv_#{label}.muro")
      out_path = Path.join(dir, "factored_surv_#{label}_pol.muro")
      File.write!(env_path, factored_survival_book(with_moves?))

      assert Muro.check_file(env_path) == :ok
      assert Muro.Check.axiom_lines() == []

      assert {:ok, host} = Host.open(env_path)
      assert host.mode == :survival
      assert host.action_spec.kind == :factored
      assert host.has_step_box_moves == with_moves?

      assert {:exit, 0, "", report} =
               Muro.CLI.Synth.run([env_path, "--on", "numeric", "--out", out_path, "--json"])

      payload = report |> Enum.join("\n") |> JSON.decode!()
      assert payload["status"] == "certified"
      assert payload["certificate"] == "cegar-cshrl"

      assert Muro.check_file(out_path) == :ok
      assert Muro.Check.axiom_lines() == []

      src = File.read!(out_path)
      refute src =~ "reward-box-lo"
      refute src =~ "reward-offset"
      refute src =~ "target-rate-num"
      refute src =~ "target-rate-den"

      assert {:ok, parsed} = Muro.Parser.parse(src)
      refute Enum.any?(parsed, &(&1[:kind] == :axiom))
      refute has_hole?(parsed)

      for name <-
            @graded_theorems ++
              ~w(concrete-inv-return concrete-init-return concrete-init-horizon-return concrete-init-dominates-all concrete-init-dominates-sum) do
        assert %{mode: :evidence, body: body} = Enum.find(parsed, &(&1[:name] == name)),
               "missing #{name} in factored survival certificate (#{label})"

        assert body != nil
      end

      # Verify proof erasure and exact runtime survival over init-box [98, 102].
      mod_name = Module.concat(SynthFactoredSurvExecTest, Macro.camelize(label))
      assert {:ok, ex_src} = Muro.emit_file(out_path, mod_name)

      for name <- [
            "inv-tree",
            "leaf-valid-bool",
            "cegar-init-covered",
            "concrete-init-dominates-all",
            "abs-policy-cshrl-optimal"
          ] do
        refute ex_src =~ name
        refute ex_src =~ String.replace(name, "-", "_")
      end

      compiled = Code.compile_string(ex_src)
      {mod, _} = Enum.find(compiled, fn {m, _} -> m == mod_name end)

      for pos <- 98..102 do
        s0 = host.mk_state.([pos])

        {_, _, total_ret} =
          Enum.reduce(1..host.horizon, {s0, 0, 0}, fn _, {s, phi, acc} ->
            act = mod.policy_at(phi, s)
            {s2, r} = mod.step(s, act)
            assert r == host.reward_max
            [p2] = host.get_coords.(s2)
            assert p2 >= 94 and p2 <= 106
            {s2, mod.next_phase(phi), acc + r}
          end)

        assert total_ret == host.horizon * host.reward_max
      end
    end
  end

  test "Cegar.verify_graded confirms :fail_safe cycle counterexamples against init_box before aborting" do
    # Sound 1D graded host: init_box = [9, 11], safe_box = [0, 20].
    # Every concrete state in init_box stays at 10 forever with reward 2 >= target 2.
    # Unreachable corner 0 fails safety (step -> 25), and coarse cell [0, 20] yields
    # a bad Bellman-Ford cycle at splits: 0. CEGAR must confirm against init_box,
    # treat corner 0 as spurious, refine, and certify rate >= 2.
    spurious_host = %{
      mode: :graded,
      action_spec: %{kind: :flat, actions: ["actA", "actB"]},
      actions: ["actA", "actB"],
      num_dims: 1,
      bias: 10,
      init_box: [{9, 11}],
      safe_box: [{0, 20}],
      horizon: 32,
      reward_max: nil,
      reward_offset: 0,
      target_rate_num: 2,
      target_rate_den: 1,
      has_step_box_moves: true,
      mk_state: fn
        [x] when x < 5 -> [25]
        [x] -> [x]
      end,
      get_coords: fn coords -> coords end,
      step: fn
        [x], _act when x >= 5 -> {[10], 2}
        _coords, _act -> {[25], 0}
      end,
      step_box: fn
        [{lo, hi}], _act when lo >= 6 and not (lo <= 9 and hi >= 11) -> [{10, 10}]
        [{_lo, _hi}], _act -> [{0, 20}]
      end,
      reward_box_lo: fn
        [{lo, _hi}], _act when lo >= 5 -> 2
        [{_lo, _hi}], _act -> 0
      end
    }

    assert {:safe, cegar} = Cegar.verify_graded(spurious_host, {:action, "actA"}, max_splits: 40)
    assert cegar.splits > 0
    assert cegar.cert_rate_num >= 2
    assert cegar.cert_rate_den == 1

    # Complementary case: when an init_box point itself truly fails safety,
    # verify_graded reports a real counterexample starting inside init_box.
    real_fail_host = %{
      spurious_host
      | mk_state: fn coords -> coords end,
        step: fn
          [x], _act when x == 9 -> {[25], 0}
          [x], _act when x >= 5 -> {[10], 2}
          _coords, _act -> {[25], 0}
        end
    }

    assert {:real_cex, cex} =
             Cegar.verify_graded(real_fail_host, {:action, "actA"}, max_splits: 40)

    assert [start_x] = cex.start
    assert start_x >= 9 and start_x <= 11
  end

  test "Cegar.verify_graded branch-and-bound witness search finds interior-only diagonal witnesses" do
    diag_graded_host = %{
      mode: :graded,
      action_spec: %{kind: :flat, actions: ["actA", "actB", "actC"]},
      actions: ["actA", "actB", "actC"],
      num_dims: 2,
      bias: 100,
      init_box: [{90, 99}, {101, 110}],
      safe_box: [{90, 99}, {101, 110}],
      horizon: 16,
      reward_max: nil,
      reward_offset: 0,
      target_rate_num: 1,
      target_rate_den: 1,
      has_step_box_moves: true,
      mk_state: fn coords -> coords end,
      get_coords: fn coords -> coords end,
      step: fn coords, _act -> {coords, 1} end,
      step_box: fn box, _act -> box end,
      reward_box_lo: fn _box, _act -> 1 end
    }

    f_lt = Features.linear([3, 7], 1, 100, :linear)
    f_gt = Features.linear([-3, -7], -1, 100, :linear)

    diag_pol =
      {:branch, {:feat, f_lt}, {:action, "actA"},
       {:branch, {:feat, f_gt}, {:action, "actB"}, {:action, "actC"}}}

    assert {:safe, cegar_diag} = Cegar.verify_graded(diag_graded_host, diag_pol)
    assert Map.has_key?(cegar_diag.witnesses, {0, "actA"})
    assert Map.has_key?(cegar_diag.witnesses, {0, "actB"})
    assert Map.has_key?(cegar_diag.witnesses, {0, "actC"})

    c_pt = Map.fetch!(cegar_diag.witnesses, {0, "actC"})
    assert c_pt in [[98, 101], [91, 104]]
  end

  @tag timeout: 120_000
  test "flat-action graded books synthesize and certify for period-1 (StayOrMove-only and step-box-moves) and period-4 periodic paths" do
    dir = tmp("flat_graded")

    # 1. Flat-action graded book with step-box-moves:
    #    (a) end-to-end CLI synthesis certifies state-dependent period-1 flat graded policy;
    #    (b) periodic period-4 flat policy certifies phase-pure periodic path in BookGraded.
    env_per = Path.join(dir, "flat_periodic.muro")
    out_per = Path.join(dir, "flat_periodic_pol.muro")
    File.write!(env_per, flat_periodic_graded_book(true))

    assert Muro.check_file(env_per) == :ok
    assert Muro.Check.axiom_lines() == []

    assert {:ok, host_per} = Host.open(env_per)
    assert host_per.mode == :graded
    assert host_per.action_spec.kind == :flat
    assert host_per.has_step_box_moves

    assert {:exit, 0, "", report_per} =
             Muro.CLI.Synth.run([env_per, "--on", "numeric", "--out", out_per, "--json"])

    payload_per = report_per |> Enum.join("\n") |> JSON.decode!()
    assert payload_per["status"] == "certified"
    assert payload_per["cegar"]["cert_rate_num"] >= 102 * payload_per["cegar"]["cert_rate_den"]

    assert Muro.check_file(out_per) == :ok
    assert Muro.Check.axiom_lines() == []

    assert {:ok, parsed_per} = Muro.Parser.parse(File.read!(out_per))
    refute Enum.any?(parsed_per, &(&1[:kind] == :axiom))
    refute has_hole?(parsed_per)

    for name <- @graded_theorems do
      assert %{mode: :evidence, body: body} = Enum.find(parsed_per, &(&1[:name] == name)),
             "missing #{name} in flat period-1 graded certificate"

      assert body != nil
    end

    # (b) Explicit period-4 flat periodic policy certified through BookGraded.
    pol_p4 =
      {:periodic,
       {:branch, {:feat, Features.osc(0, 2, 4)}, {:action, "actUp"}, {:action, "actDown"}}, 4}

    assert {:safe, cegar_p4} = Cegar.verify_graded(host_per, pol_p4)
    assert cegar_p4.period == 4
    assert cegar_p4.cert_rate_num >= 102 * cegar_p4.cert_rate_den
    assert {:ok, src_p4} = Book.render(host_per, pol_p4, cegar_p4, dir)
    out_p4 = Path.join(dir, "flat_p4_pol.muro")
    File.write!(out_p4, src_p4)

    assert Muro.check_file(out_p4) == :ok
    assert Muro.Check.axiom_lines() == []

    assert {:ok, parsed_p4} = Muro.Parser.parse(src_p4)
    refute Enum.any?(parsed_p4, &(&1[:kind] == :axiom))
    refute has_hole?(parsed_p4)

    for name <- @graded_theorems do
      assert %{mode: :evidence, body: body} = Enum.find(parsed_p4, &(&1[:name] == name)),
             "missing #{name} in flat period-4 graded certificate"

      assert body != nil
    end

    # 2. Flat-action period-1 graded book without step-box-moves (StayOrMove-only path in BookGraded).
    env_stay = Path.join(dir, "flat_stay_graded.muro")
    out_stay = Path.join(dir, "flat_stay_graded_pol.muro")
    File.write!(env_stay, flat_stay_or_move_graded_book())

    assert Muro.check_file(env_stay) == :ok
    assert Muro.Check.axiom_lines() == []

    assert {:ok, host_stay} = Host.open(env_stay)
    assert host_stay.mode == :graded
    assert host_stay.action_spec.kind == :flat
    refute host_stay.has_step_box_moves

    assert {:exit, 0, "", report_stay} =
             Muro.CLI.Synth.run([env_stay, "--on", "numeric", "--out", out_stay, "--json"])

    payload_stay = report_stay |> Enum.join("\n") |> JSON.decode!()
    assert payload_stay["status"] == "certified"
    assert payload_stay["cegar"]["period"] == 1
    assert payload_stay["cegar"]["cert_rate_num"] >= 104 * payload_stay["cegar"]["cert_rate_den"]

    assert Muro.check_file(out_stay) == :ok
    assert Muro.Check.axiom_lines() == []

    assert {:ok, parsed_stay} = Muro.Parser.parse(File.read!(out_stay))
    refute Enum.any?(parsed_stay, &(&1[:kind] == :axiom))
    refute has_hole?(parsed_stay)

    for name <- @graded_theorems do
      assert %{mode: :evidence, body: body} = Enum.find(parsed_stay, &(&1[:name] == name)),
             "missing #{name} in StayOrMove-only graded certificate"

      assert body != nil
    end
  end

  @tag timeout: 120_000
  test "BookGraded GPU emission handles state-dependent 2D graded policy with synthActToU32 fallback and validates via naga" do
    dir = tmp("osc_gpu")
    env_path = Path.join(dir, "osc_gpu.muro")
    out_path = Path.join(dir, "osc_gpu_pol.muro")

    env_src =
      File.read!(@oscillator)
      |> String.replace(
        "import \"std:word.muro\"\n",
        "import \"std:gpu.muro\"\nimport \"std:word.muro\"\n"
      )

    File.write!(env_path, env_src)

    assert {:exit, 0, "", _report} =
             Muro.CLI.Synth.run([env_path, "--on", "numeric", "--out", out_path])

    assert Muro.check_file(out_path) == :ok
    assert Muro.Check.axiom_lines() == []

    pol_src = File.read!(out_path)
    assert pol_src =~ "def synthActToU32 : run"
    assert pol_src =~ "def batchSynthPolicy : run"
    assert pol_src =~ "def synth-policy-u32-witness-agrees : evidence"
    assert pol_src =~ "def batch-synth-policy-witness-agrees : evidence"
    assert pol_src =~ "def batch-synth-policy-lane : evidence"

    wgsl_dir = Path.join(dir, "wgsl")
    assert {:ok, paths} = Muro.emit_wgsl(out_path, out: wgsl_dir)
    wgsl_files = Enum.filter(paths, &String.ends_with?(&1, ".wgsl"))
    assert "batchSynthPolicy.wgsl" in Enum.map(wgsl_files, &Path.basename/1)
    naga_validate!(wgsl_files)
  end

  test "Host.open rejects malformed factored Action definitions and zero target-rate-den" do
    dir = tmp("host_errors")

    bad_den_path = Path.join(dir, "osc_zero_den.muro")

    File.write!(
      bad_den_path,
      File.read!(@oscillator)
      |> String.replace(
        "def target-rate-den : run Nat := 1",
        "def target-rate-den : run Nat := 0"
      )
    )

    assert {:error, :usage, msg_den} = Host.open(bad_den_path)
    assert msg_den =~ "target-rate-den must be a positive integer"

    # A 1-constructor axis in a factored Action is rejected.
    bad_axis_min = Path.join(dir, "bad_axis_min.muro")

    File.write!(
      bad_axis_min,
      factored_survival_book(false)
      |> String.replace("  bOn  : AxisB\n", "")
      |> String.replace(~r/\n\s*\| bOn  => mkPos \(minus \(getPos s\) 10\)\)/, ")")
      |> String.replace(~r/\n\s*\| bOn  => mkPos \(plus \(getPos s\) 10\)\)\)/, "))")
      |> String.replace(~r/\n\s*\| bOn  => bcons \(minus lo 10\) \(minus hi 10\) bnil\)/, ")")
      |> String.replace(~r/\n\s*\| bOn  => bcons \(plus lo 10\) \(plus hi 10\) bnil\)\)\)/, ")))")
      |> String.replace(
        ~r/\n\s*\| bOn =>\n\s*moved \(\(fs-minus-mono 10 lo \(getPos s\) hlo, fs-minus-mono 10 \(getPos s\) hi hhi\), tt\)\)/,
        ")"
      )
      |> String.replace(
        ~r/\n\s*\| bOn =>\n\s*moved \(\(plus-mono-left lo \(getPos s\) 10 hlo, plus-mono-left \(getPos s\) hi 10 hhi\), tt\)\)\)\)/,
        ")))"
      )
    )

    assert Muro.check_file(bad_axis_min) == :ok
    assert {:error, :usage, msg_axis} = Host.open(bad_axis_min)
    assert msg_axis =~ "must define at least two nullary constructors"

    # Multi-constructor Action mixing nullary and parameterized constructors is rejected.
    bad_mixed = Path.join(dir, "bad_mixed_action.muro")

    File.write!(
      bad_mixed,
      File.read!(@tri_action)
      |> String.replace(
        "  actUp   : Action",
        "  actUp   : Π (+ n : Nat) → Action"
      )
      |> String.replace("| actUp   =>", "| actUp _ =>")
      |> String.replace("| actUp =>", "| actUp _ =>")
    )

    assert Muro.check_file(bad_mixed) == :ok
    assert {:error, :usage, msg_mixed} = Host.open(bad_mixed)
    assert msg_mixed =~ "nullary or a single product"
  end

  defp naga_validate!(wgsl_files) do
    target = Path.join(Muro.TestTmp.shared_dir(), "muro_naga_target")
    File.mkdir_p!(target)
    env = System.get_env() |> Map.put("CARGO_TARGET_DIR", target) |> Map.to_list()

    {out, status} =
      System.cmd(
        "cargo",
        ["run", "--quiet", "--release", "--locked", "--" | wgsl_files],
        cd: Path.expand("test/support/naga_validate"),
        stderr_to_stdout: true,
        env: env
      )

    assert status == 0, out
  end

  defp factored_survival_book(with_moves?) do
    moves_def =
      if with_moves? do
        """
        def step-box-moves : evidence
            Π (+ b : Box) → Π (+ s : State) → Π (+ a : Action) →
            Π (_ : InBox b s) → Π (_ : InBox safe-box s) →
            InBox (step-box b a) (fst (step s a)) :=
          λ (+ b : Box) →
            match b motive (λ (bx : Box) → Π (+ s : State) → Π (+ a : Action) →
              Π (_ : InBox bx s) → Π (_ : InBox safe-box s) →
              InBox (step-box bx a) (fst (step s a)))
              | bnil => λ (+ s : State) → λ (+ a : Action) → λ (_ : Unit) → λ (_ : InBox safe-box s) → tt
              | bcons lo hi rest => λ (+ s : State) → λ (+ a : Action) →
                  λ (hb : (Le lo (getPos s) × Le (getPos s) hi) × InBoxAt 1 rest s) →
                  λ (_ : InBox safe-box s) →
                    let (hp, _) = hb in
                    let (hlo, hhi) = hp in
                    (match a motive (λ (act : Action) →
                       InBox (step-box (bcons lo hi rest) act) (step-state s act))
                      | mkAct a0 b0 =>
                          (match a0 motive (λ (x0 : AxisA) →
                             InBox (step-box (bcons lo hi rest) (mkAct x0 b0)) (step-state s (mkAct x0 b0)))
                            | aNeg =>
                                (match b0 motive (λ (y0 : AxisB) →
                                   InBox (step-box (bcons lo hi rest) (mkAct aNeg y0)) (step-state s (mkAct aNeg y0)))
                                  | bOff =>
                                      ((fs-minus-mono 1 lo (getPos s) hlo, fs-minus-mono 1 (getPos s) hi hhi), tt)
                                  | bOn =>
                                      ((fs-minus-mono 10 lo (getPos s) hlo, fs-minus-mono 10 (getPos s) hi hhi), tt))
                            | aPos =>
                                (match b0 motive (λ (y0 : AxisB) →
                                   InBox (step-box (bcons lo hi rest) (mkAct aPos y0)) (step-state s (mkAct aPos y0)))
                                  | bOff =>
                                      ((plus-mono-left lo (getPos s) 1 hlo, plus-mono-left (getPos s) hi 1 hhi), tt)
                                  | bOn =>
                                      ((plus-mono-left lo (getPos s) 10 hlo, plus-mono-left (getPos s) hi 10 hhi), tt))))
        """
      else
        ""
      end

    """
    import "std:ord.muro"
    import "std:word.muro"

    data State : Type where
      mkPos : Π (+ pos : Nat) → State

    def getPos : run Π (s : State) → Nat :=
      λ (s : State) → match s motive (λ _ → Nat) | mkPos p => p

    data AxisA : Type where
      aNeg : AxisA
      aPos : AxisA

    data AxisB : Type where
      bOff : AxisB
      bOn  : AxisB

    data Action : Type where
      mkAct : Π (+ a : AxisA) → Π (+ b : AxisB) → Action

    data Box : Type where
      bnil  : Box
      bcons : Π (+ lo : Nat) → Π (+ hi : Nat) → Π (+ rest : Box) → Box

    data NList : Type where
      nnil  : NList
      ncons : Π (+ w : Nat) → Π (+ rest : NList) → NList

    data StayOrMove (A : Type) (B : Type) : Type where
      moved  : A → StayOrMove A B
      stayed : B → StayOrMove A B

    def num-dims   : run Nat := 1
    def state-bias : run Nat := 100
    def horizon    : run Nat := 30
    def reward-max : run Nat := 1

    def get-dim : run Π (+ s : State) → Π (+ d : Nat) → Nat :=
      λ (+ s : State) → λ (+ d : Nat) →
        match d motive (λ _ → Nat)
          | 0 => getPos s
          | suc _ => 0

    def mk-state : run Π (+ coords : NList) → State :=
      λ (+ coords : NList) →
        match coords motive (λ _ → State)
          | nnil => mkPos 100
          | ncons p _ => mkPos p

    def init-box : run Box := bcons 98 102 bnil
    def safe-box : run Box := bcons 94 106 bnil

    def InBoxAt : spec Π (d : Nat) → Π (b : Box) → Π (+ s : State) → Type :=
      λ (d : Nat) → λ (b : Box) → λ (+ s : State) →
        match b motive (λ _ → Type)
          | bnil => Unit
          | bcons lo hi rest =>
              (Le lo (get-dim s d) × Le (get-dim s d) hi) × InBoxAt (suc d) rest s

    def InBox : spec Π (b : Box) → Π (+ s : State) → Type :=
      λ (b : Box) → λ (+ s : State) → InBoxAt 0 b s

    def le-bool-ord : run Π (a : Nat) → Π (b : Nat) → Nat :=
      λ (a : Nat) → λ (b : Nat) →
        match (compare a b) motive (λ _ → Nat)
          | lt => 1
          | eq => 1
          | gt => 0

    def in-safe-nat : run Π (+ s : State) → Nat :=
      λ (+ s : State) →
        match (le-bool-ord 94 (getPos s)) motive (λ _ → Nat)
          | 0 => 0
          | suc _ => le-bool-ord (getPos s) 106

    def step-state : run Π (+ s : State) → Π (a : Action) → State :=
      λ (+ s : State) → λ (a : Action) →
        match a motive (λ _ → State)
          | mkAct a0 b0 =>
              (match a0 motive (λ _ → State)
                | aNeg =>
                    (match b0 motive (λ _ → State)
                      | bOff => mkPos (minus (getPos s) 1)
                      | bOn  => mkPos (minus (getPos s) 10))
                | aPos =>
                    (match b0 motive (λ _ → State)
                      | bOff => mkPos (plus (getPos s) 1)
                      | bOn  => mkPos (plus (getPos s) 10)))

    def step : run Π (+ s : State) → Π (a : Action) → State × Nat :=
      λ (+ s : State) → λ (a : Action) → (step-state s a, in-safe-nat s)

    def step-box : run Π (+ b : Box) → Π (a : Action) → Box :=
      λ (+ b : Box) → λ (a : Action) →
        match b motive (λ _ → Box)
          | bnil => bnil
          | bcons lo hi _ =>
              (match a motive (λ _ → Box)
                | mkAct a0 b0 =>
                    (match a0 motive (λ _ → Box)
                      | aNeg =>
                          (match b0 motive (λ _ → Box)
                            | bOff => bcons (minus lo 1) (minus hi 1) bnil
                            | bOn  => bcons (minus lo 10) (minus hi 10) bnil)
                      | aPos =>
                          (match b0 motive (λ _ → Box)
                            | bOff => bcons (plus lo 1) (plus hi 1) bnil
                            | bOn  => bcons (plus lo 10) (plus hi 10) bnil)))

    def fs-minus-mono : evidence Π (k : Nat) → Π (+ a : Nat) → Π (+ b : Nat) →
                                 Π (_ : Le a b) → Le (minus a k) (minus b k) :=
      λ (k : Nat) →
        match k motive (λ (m : Nat) → Π (+ x : Nat) → Π (+ y : Nat) →
          Π (_ : Le x y) → Le (minus x m) (minus y m))
          | 0 => λ (+ x : Nat) → λ (+ y : Nat) → λ (h : Le x y) → h
          | suc m1 => λ (+ x : Nat) → λ (+ y : Nat) →
              (match x motive (λ (x0 : Nat) → Π (+ y0 : Nat) → Π (_ : Le x0 y0) →
                 Le (minus x0 (suc m1)) (minus y0 (suc m1)))
                | 0 => λ (+ y0 : Nat) → λ (_ : Unit) → tt
                | suc x1 => λ (+ y0 : Nat) →
                    match y0 motive (λ (y1 : Nat) → Π (_ : Le (suc x1) y1) →
                      Le (minus x1 m1) (minus y1 (suc m1)))
                      | 0 => λ (h : Empty) → matchEmpty h motive (λ _ → Le (minus x1 m1) 0)
                      | suc y1 => λ (h : Le x1 y1) → fs-minus-mono m1 x1 y1 h) y

    #{moves_def}

    def step-box-sound : evidence
        Π (+ b : Box) → Π (+ s : State) → Π (+ a : Action) →
        Π (_ : InBox b s) → Π (_ : InBox safe-box s) →
        StayOrMove (InBox (step-box b a) (fst (step s a))) (InBox b (fst (step s a))) :=
      λ (+ b : Box) →
        match b motive (λ (bx : Box) → Π (+ s : State) → Π (+ a : Action) →
          Π (_ : InBox bx s) → Π (_ : InBox safe-box s) →
          StayOrMove (InBox (step-box bx a) (fst (step s a))) (InBox bx (fst (step s a))))
          | bnil => λ (+ s : State) → λ (+ a : Action) → λ (_ : Unit) → λ (_ : InBox safe-box s) →
              moved tt
          | bcons lo hi rest => λ (+ s : State) → λ (+ a : Action) →
              λ (hb : (Le lo (getPos s) × Le (getPos s) hi) × InBoxAt 1 rest s) →
              λ (_ : InBox safe-box s) →
                let (hp, _) = hb in
                let (hlo, hhi) = hp in
                (match a motive (λ (act : Action) →
                   StayOrMove
                     (InBox (step-box (bcons lo hi rest) act) (step-state s act))
                     (InBox (bcons lo hi rest) (step-state s act)))
                  | mkAct a0 b0 =>
                      (match a0 motive (λ (x0 : AxisA) →
                         StayOrMove
                           (InBox (step-box (bcons lo hi rest) (mkAct x0 b0)) (step-state s (mkAct x0 b0)))
                           (InBox (bcons lo hi rest) (step-state s (mkAct x0 b0))))
                        | aNeg =>
                            (match b0 motive (λ (y0 : AxisB) →
                               StayOrMove
                                 (InBox (step-box (bcons lo hi rest) (mkAct aNeg y0)) (step-state s (mkAct aNeg y0)))
                                 (InBox (bcons lo hi rest) (step-state s (mkAct aNeg y0))))
                              | bOff =>
                                  moved ((fs-minus-mono 1 lo (getPos s) hlo, fs-minus-mono 1 (getPos s) hi hhi), tt)
                              | bOn =>
                                  moved ((fs-minus-mono 10 lo (getPos s) hlo, fs-minus-mono 10 (getPos s) hi hhi), tt))
                        | aPos =>
                            (match b0 motive (λ (y0 : AxisB) →
                               StayOrMove
                                 (InBox (step-box (bcons lo hi rest) (mkAct aPos y0)) (step-state s (mkAct aPos y0)))
                                 (InBox (bcons lo hi rest) (step-state s (mkAct aPos y0))))
                              | bOff =>
                                  moved ((plus-mono-left lo (getPos s) 1 hlo, plus-mono-left (getPos s) hi 1 hhi), tt)
                              | bOn =>
                                  moved ((plus-mono-left lo (getPos s) 10 hlo, plus-mono-left (getPos s) hi 10 hhi), tt))))

    def fs-le-not-gt : evidence Π (a : Nat) → Π (b : Nat) →
                                Π (_ : Le a b) → Π (_ : Le (suc b) a) → Empty :=
      λ (a : Nat) →
        match a motive (λ (x : Nat) → Π (b : Nat) → Π (_ : Le x b) → Π (_ : Le (suc b) x) → Empty)
          | 0 => λ (b : Nat) → λ (_ : Unit) → λ (h : Empty) → h
          | suc a1 => λ (b : Nat) →
              match b motive (λ (y : Nat) → Π (_ : Le (suc a1) y) → Π (_ : Le (suc y) (suc a1)) → Empty)
                | 0 => λ (h : Empty) → λ (_ : Unit) → h
                | suc b1 => λ (h1 : Le a1 b1) → λ (h2 : Le (suc b1) a1) → fs-le-not-gt a1 b1 h1 h2

    def fs-le-bool-of-le : evidence Π (+ a : Nat) → Π (+ b : Nat) →
                                    Π (_ : Le a b) → {le-bool-ord a b ≡ 1 : Nat} :=
      λ (+ a : Nat) → λ (+ b : Nat) → λ (hab : Le a b) →
        (match (compare a b) motive (λ (o : Ordering) →
           Π (_ : CompareAt a b o) →
           {(match o motive (λ _ → Nat) | lt => 1 | eq => 1 | gt => 0) ≡ 1 : Nat})
          | lt => λ (_ : Le (suc a) b) → refl
          | eq => λ (_ : {a ≡ b : Nat}) → refl
          | gt => λ (hgt : Le (suc b) a) →
              matchEmpty (fs-le-not-gt a b hab hgt) motive (λ _ → {0 ≡ 1 : Nat})) (compare-sound a b)

    def safe-reward : evidence Π (+ s : State) → Π (+ a : Action) →
                               Π (_ : InBox safe-box s) → {snd (step s a) ≡ reward-max : Nat} :=
      λ (+ s : State) → λ (+ a : Action) →
      λ (hs : (Le 94 (getPos s) × Le (getPos s) 106) × Unit) →
        let (hp, _) = hs in
        let (hlo, hhi) = hp in
        rewrite (fs-le-bool-of-le 94 (getPos s) hlo)
          motive (λ z → {(match z motive (λ _ → Nat) | 0 => 0 | suc _ => le-bool-ord (getPos s) 106) ≡ 1 : Nat}) in
        fs-le-bool-of-le (getPos s) 106 hhi

    def fs-le-bool-le-1 : evidence Π (+ a : Nat) → Π (+ b : Nat) → Le (le-bool-ord a b) 1 :=
      λ (+ a : Nat) → λ (+ b : Nat) →
        match (compare a b) motive (λ (o : Ordering) →
          Le (match o motive (λ _ → Nat) | lt => 1 | eq => 1 | gt => 0) 1)
          | lt => tt
          | eq => tt
          | gt => tt

    def reward-le-max : evidence Π (+ s : State) → Π (+ a : Action) → Le (snd (step s a)) reward-max :=
      λ (+ s : State) → λ (+ a : Action) →
        match (le-bool-ord 94 (getPos s)) motive (λ (z : Nat) →
          Le (match z motive (λ _ → Nat) | 0 => 0 | suc _ => le-bool-ord (getPos s) 106) 1)
          | 0 => tt
          | suc _ => fs-le-bool-le-1 (getPos s) 106
    """
  end

  defp flat_periodic_graded_book(with_moves?) do
    moves_def =
      if with_moves? do
        """
        def step-box-moves : evidence
            Π (+ b : Box) → Π (+ s : State) → Π (+ a : Action) →
            Π (_ : InBox b s) → Π (_ : InBox safe-box s) →
            InBox (step-box b a) (fst (step s a)) :=
          λ (+ b : Box) →
            match b motive (λ (bx : Box) → Π (+ s : State) → Π (+ a : Action) →
              Π (_ : InBox bx s) → Π (_ : InBox safe-box s) →
              InBox (step-box bx a) (fst (step s a)))
              | bnil => λ (+ s : State) → λ (+ a : Action) → λ (_ : Unit) → λ (_ : InBox safe-box s) → tt
              | bcons lo hi rest => λ (+ s : State) → λ (+ a : Action) →
                  λ (hb : (Le lo (getX s) × Le (getX s) hi) × InBoxAt 1 rest s) →
                  λ (_ : InBox safe-box s) →
                    let (hp, _) = hb in
                    let (hlo, hhi) = hp in
                    (match a motive (λ (act : Action) →
                       InBox (step-box (bcons lo hi rest) act) (step-state s act))
                      | actDown =>
                          ((fp-div2-mono (plus lo 84) (plus (getX s) 84) (plus-mono-left lo (getX s) 84 hlo),
                            fp-div2-mono (plus (getX s) 84) (plus hi 84) (plus-mono-left (getX s) hi 84 hhi)), tt)
                      | actUp =>
                          ((fp-div2-mono (plus lo 116) (plus (getX s) 116) (plus-mono-left lo (getX s) 116 hlo),
                            fp-div2-mono (plus (getX s) 116) (plus hi 116) (plus-mono-left (getX s) hi 116 hhi)), tt))
        """
      else
        ""
      end

    # 1D flat-action graded book exercising flat periodic oscillator synthesis:
    #   actUp   moves x' = floor((x + 116)/2), reward = 200 - x (pays > 100 when x < 100)
    #   actDown moves x' = floor((x + 84)/2),  reward = x       (pays > 100 when x > 100)
    # Every constant action saturates below 100, and memoryless feedback near 100
    # earns ~100/step; only a period >= 4 oscillation swings away from 100 before
    # reversing to certify rate >= 102/1.
    """
    import "std:ord.muro"
    import "std:word.muro"

    data State : Type where
      mkP : Π (+ x : Nat) → State

    def getX : run Π (s : State) → Nat :=
      λ (s : State) → match s motive (λ _ → Nat) | mkP x => x

    data Action : Type where
      actDown : Action
      actUp   : Action

    data Box : Type where
      bnil  : Box
      bcons : Π (+ lo : Nat) → Π (+ hi : Nat) → Π (+ rest : Box) → Box

    data NList : Type where
      nnil  : NList
      ncons : Π (+ w : Nat) → Π (+ rest : NList) → NList

    data StayOrMove (A : Type) (B : Type) : Type where
      moved  : A → StayOrMove A B
      stayed : B → StayOrMove A B

    def num-dims        : run Nat := 1
    def state-bias      : run Nat := 100
    def horizon         : run Nat := 40
    def reward-offset   : run Nat := 100
    def target-rate-num : run Nat := 102
    def target-rate-den : run Nat := 1

    def get-dim : run Π (+ s : State) → Π (+ d : Nat) → Nat :=
      λ (+ s : State) → λ (+ d : Nat) →
        match d motive (λ _ → Nat)
          | 0 => getX s
          | suc _ => 0

    def mk-state : run Π (+ coords : NList) → State :=
      λ (+ coords : NList) →
        match coords motive (λ _ → State)
          | nnil => mkP 100
          | ncons x _ => mkP x

    def init-box : run Box := bcons 99 101 bnil
    def safe-box : run Box := bcons 80 120 bnil

    def InBoxAt : spec Π (d : Nat) → Π (b : Box) → Π (+ s : State) → Type :=
      λ (d : Nat) → λ (b : Box) → λ (+ s : State) →
        match b motive (λ _ → Type)
          | bnil => Unit
          | bcons lo hi rest =>
              (Le lo (get-dim s d) × Le (get-dim s d) hi) × InBoxAt (suc d) rest s

    def InBox : spec Π (b : Box) → Π (+ s : State) → Type :=
      λ (b : Box) → λ (+ s : State) → InBoxAt 0 b s

    def div2 : run Π (n : Nat) → Nat :=
      λ (n : Nat) →
        match n motive (λ _ → Nat)
          | 0 => 0
          | suc m =>
              (match m motive (λ _ → Nat)
                | 0 => 0
                | suc k => suc (div2 k))

    def step-state : run Π (+ s : State) → Π (+ a : Action) → State :=
      λ (+ s : State) → λ (+ a : Action) →
        match a motive (λ _ → State)
          | actDown => mkP (div2 (plus (getX s) 84))
          | actUp   => mkP (div2 (plus (getX s) 116))

    def step-reward : run Π (+ s : State) → Π (+ a : Action) → Nat :=
      λ (+ s : State) → λ (+ a : Action) →
        match a motive (λ _ → Nat)
          | actDown => getX s
          | actUp   => minus 200 (getX s)

    def step : run Π (+ s : State) → Π (+ a : Action) → State × Nat :=
      λ (+ s : State) → λ (+ a : Action) → (step-state s a, step-reward s a)

    def step-box : run Π (+ b : Box) → Π (+ a : Action) → Box :=
      λ (+ b : Box) → λ (+ a : Action) →
        match b motive (λ _ → Box)
          | bnil => bnil
          | bcons lo hi _ =>
              (match a motive (λ _ → Box)
                | actDown => bcons (div2 (plus lo 84)) (div2 (plus hi 84)) bnil
                | actUp   => bcons (div2 (plus lo 116)) (div2 (plus hi 116)) bnil)

    def reward-box-lo : run Π (+ b : Box) → Π (+ a : Action) → Nat :=
      λ (+ b : Box) → λ (+ a : Action) →
        match b motive (λ _ → Nat)
          | bnil => 0
          | bcons lo hi _ =>
              (match a motive (λ _ → Nat)
                | actDown => lo
                | actUp   => minus 200 hi)

    def fp-div2-mono : evidence Π (a : Nat) → Π (b : Nat) → Π (_ : Le a b) → Le (div2 a) (div2 b) :=
      λ (a : Nat) →
        match a motive (λ (x : Nat) → Π (b : Nat) → Π (_ : Le x b) → Le (div2 x) (div2 b))
          | 0 => λ (b : Nat) → λ (_ : Unit) → tt
          | suc a1 => λ (b : Nat) →
              (match a1 motive (λ (x1 : Nat) → Π (b0 : Nat) → Π (_ : Le (suc x1) b0) → Le (div2 (suc x1)) (div2 b0))
                | 0 => λ (b0 : Nat) → λ (_ : Le 1 b0) → tt
                | suc a2 => λ (b0 : Nat) →
                    (match b0 motive (λ (y0 : Nat) → Π (_ : Le (suc (suc a2)) y0) → Le (suc (div2 a2)) (div2 y0))
                      | 0 => λ (h : Empty) → matchEmpty h motive (λ _ → Le (suc (div2 a2)) 0)
                      | suc b1 =>
                          (match b1 motive (λ (y1 : Nat) → Π (_ : Le (suc a2) y1) → Le (suc (div2 a2)) (div2 (suc y1)))
                            | 0 => λ (h : Empty) → matchEmpty h motive (λ _ → Le (suc (div2 a2)) 0)
                            | suc b2 => λ (h : Le a2 b2) → fp-div2-mono a2 b2 h))) b

    def fp-le-suc : evidence Π (n : Nat) → Le n (suc n) :=
      λ (n : Nat) →
        match n motive (λ (x : Nat) → Le x (suc x))
          | 0 => tt
          | suc m => fp-le-suc m

    def fp-minus-suc-right : evidence Π (a : Nat) → Π (b : Nat) → Le (minus a (suc b)) (minus a b) :=
      λ (a : Nat) →
        match a motive (λ (x : Nat) → Π (b : Nat) → Le (minus x (suc b)) (minus x b))
          | 0 => λ (b : Nat) → tt
          | suc a1 => λ (b : Nat) →
              match b motive (λ (y : Nat) → Le (minus (suc a1) (suc y)) (minus (suc a1) y))
                | 0 => fp-le-suc a1
                | suc b1 => fp-minus-suc-right a1 b1

    def fp-le-not-gt : evidence Π (a : Nat) → Π (b : Nat) →
                                Π (_ : Le a b) → Π (_ : Le (suc b) a) → Empty :=
      λ (a : Nat) →
        match a motive (λ (x : Nat) → Π (b : Nat) → Π (_ : Le x b) → Π (_ : Le (suc b) x) → Empty)
          | 0 => λ (b : Nat) → λ (_ : Unit) → λ (h : Empty) → h
          | suc a1 => λ (b : Nat) →
              match b motive (λ (y : Nat) → Π (_ : Le (suc a1) y) → Π (_ : Le (suc y) (suc a1)) → Empty)
                | 0 => λ (h : Empty) → λ (_ : Unit) → h
                | suc b1 => λ (h1 : Le a1 b1) → λ (h2 : Le (suc b1) a1) → fp-le-not-gt a1 b1 h1 h2

    def fp-minus-anti-right : evidence Π (+ a : Nat) → Π (b1 : Nat) → Π (b2 : Nat) →
                                       Π (_ : Le b1 b2) → Le (minus a b2) (minus a b1) :=
      λ (+ a : Nat) → λ (b1 : Nat) → λ (b2 : Nat) →
        match b2 motive (λ (y : Nat) → Π (_ : Le b1 y) → Le (minus a y) (minus a b1))
          | 0 => λ (h : Le b1 0) →
              (match b1 motive (λ (x : Nat) → Π (_ : Le x 0) → Le (minus a 0) (minus a x))
                | 0 => λ (_ : Unit) → le-refl a
                | suc x1 => λ (he : Empty) → matchEmpty he motive (λ _ → Le (minus a 0) (minus a (suc x1)))) h
          | suc y1 => λ (h : Le b1 (suc y1)) →
              (match (compare b1 (suc y1)) motive (λ (o : Ordering) →
                 Π (_ : CompareAt b1 (suc y1) o) → Le (minus a (suc y1)) (minus a b1))
                | lt => λ (hlt : Le (suc b1) (suc y1)) →
                    le-trans (minus a (suc y1)) (minus a y1) (minus a b1)
                      (fp-minus-suc-right a y1) (fp-minus-anti-right a b1 y1 hlt)
                | eq => λ (heq : {b1 ≡ suc y1 : Nat}) →
                    rewrite heq motive (λ z → Le (minus a (suc y1)) (minus a z)) in
                    le-refl (minus a (suc y1))
                | gt => λ (hgt : Le (suc (suc y1)) b1) →
                    matchEmpty (fp-le-not-gt b1 (suc y1) h hgt) motive (λ _ → Le (minus a (suc y1)) (minus a b1)))
                (compare-sound b1 (suc y1))

    #{moves_def}

    def step-box-sound : evidence
        Π (+ b : Box) → Π (+ s : State) → Π (+ a : Action) →
        Π (_ : InBox b s) → Π (_ : InBox safe-box s) →
        StayOrMove (InBox (step-box b a) (fst (step s a))) (InBox b (fst (step s a))) :=
      λ (+ b : Box) →
        match b motive (λ (bx : Box) → Π (+ s : State) → Π (+ a : Action) →
          Π (_ : InBox bx s) → Π (_ : InBox safe-box s) →
          StayOrMove (InBox (step-box bx a) (fst (step s a))) (InBox bx (fst (step s a))))
          | bnil => λ (+ s : State) → λ (+ a : Action) → λ (_ : Unit) → λ (_ : InBox safe-box s) →
              moved tt
          | bcons lo hi rest => λ (+ s : State) → λ (+ a : Action) →
              λ (hb : (Le lo (getX s) × Le (getX s) hi) × InBoxAt 1 rest s) →
              λ (_ : InBox safe-box s) →
                let (hp, _) = hb in
                let (hlo, hhi) = hp in
                (match a motive (λ (act : Action) →
                   StayOrMove
                     (InBox (step-box (bcons lo hi rest) act) (step-state s act))
                     (InBox (bcons lo hi rest) (step-state s act)))
                  | actDown =>
                      moved ((fp-div2-mono (plus lo 84) (plus (getX s) 84) (plus-mono-left lo (getX s) 84 hlo),
                              fp-div2-mono (plus (getX s) 84) (plus hi 84) (plus-mono-left (getX s) hi 84 hhi)), tt)
                  | actUp =>
                      moved ((fp-div2-mono (plus lo 116) (plus (getX s) 116) (plus-mono-left lo (getX s) 116 hlo),
                              fp-div2-mono (plus (getX s) 116) (plus hi 116) (plus-mono-left (getX s) hi 116 hhi)), tt))

    def reward-box-lo-sound : evidence
        Π (+ b : Box) → Π (+ s : State) → Π (+ a : Action) →
        Π (_ : InBox b s) → Π (_ : InBox safe-box s) →
        Le (reward-box-lo b a) (snd (step s a)) :=
      λ (+ b : Box) →
        match b motive (λ (bx : Box) → Π (+ s : State) → Π (+ a : Action) →
          Π (_ : InBox bx s) → Π (_ : InBox safe-box s) →
          Le (reward-box-lo bx a) (snd (step s a)))
          | bnil => λ (+ s : State) → λ (+ a : Action) → λ (_ : Unit) → λ (_ : InBox safe-box s) → tt
          | bcons lo hi rest => λ (+ s : State) → λ (+ a : Action) →
              λ (hb : (Le lo (getX s) × Le (getX s) hi) × InBoxAt 1 rest s) →
              λ (_ : InBox safe-box s) →
                let (hp, _) = hb in
                let (hlo, hhi) = hp in
                (match a motive (λ (act : Action) →
                   Le (reward-box-lo (bcons lo hi rest) act) (step-reward s act))
                  | actDown => hlo
                  | actUp   => fp-minus-anti-right 200 (getX s) hi hhi)
    """
  end

  defp flat_faithful_graded_book(hi_variant) do
    hi_section =
      case hi_variant do
        mode when mode in [:public_run, :run_internal, :evidence] ->
          tag =
            case mode do
              :public_run -> "run"
              :run_internal -> "run internal"
              :evidence -> "evidence"
            end

          """
          def reward-box-hi : #{tag} Π (+ b : Box) → Π (+ a : Action) → Nat :=
            λ (+ b : Box) → λ (+ a : Action) →
              match b motive (λ _ → Nat)
                | bnil => 208
                | bcons lo hi _ =>
                    (match a motive (λ _ → Nat)
                      | actDown => hi
                      | actHold => 90
                      | actUp   => minus 208 lo)

          def reward-box-hi-sound : evidence
              Π (+ b : Box) → Π (+ s : State) → Π (+ a : Action) →
              Π (_ : InBox b s) → Π (_ : InBox safe-box s) →
              Le (snd (step s a)) (reward-box-hi b a) :=
            λ (+ b : Box) →
              match b motive (λ (bx : Box) → Π (+ s : State) → Π (+ a : Action) →
                Π (_ : InBox bx s) → Π (_ : InBox safe-box s) →
                Le (snd (step s a)) (reward-box-hi bx a))
                | bnil => λ (+ s : State) → λ (+ a : Action) → λ (_ : Unit) →
                    λ (hs : (Le 80 (getX s) × Le (getX s) 120) × Unit) →
                      let (hsp, _) = hs in
                      let (_, hshi) = hsp in
                      (match a motive (λ (act : Action) → Le (step-reward s act) 208)
                        | actDown => le-trans (getX s) 120 208 hshi tt
                        | actHold => tt
                        | actUp   => ff-minus-le-self (getX s) 208)
                | bcons lo hi rest => λ (+ s : State) → λ (+ a : Action) →
                    λ (hb : (Le lo (getX s) × Le (getX s) hi) × InBoxAt 1 rest s) →
                    λ (_ : InBox safe-box s) →
                      let (hp, _) = hb in
                      let (hlo, hhi) = hp in
                      (match a motive (λ (act : Action) →
                         Le (step-reward s act) (reward-box-hi (bcons lo hi rest) act))
                        | actDown => hhi
                        | actHold => tt
                        | actUp   => ff-minus-anti-right 208 lo (getX s) hlo)
          """

        :non_evidence_sound ->
          """
          def reward-box-hi : run Π (+ b : Box) → Π (+ a : Action) → Nat :=
            λ (+ b : Box) → λ (+ a : Action) →
              match b motive (λ _ → Nat)
                | bnil => 208
                | bcons lo hi _ =>
                    (match a motive (λ _ → Nat)
                      | actDown => hi
                      | actHold => 90
                      | actUp   => minus 208 lo)

          def reward-box-hi-sound : spec Type := Unit
          """

        :bad_type ->
          """
          def reward-box-hi : run Nat := 208

          def reward-box-hi-sound : evidence Unit := tt
          """
      end

    """
    import "std:ord.muro"
    import "std:word.muro"

    data State : Type where
      mkP : Π (+ x : Nat) → State

    def getX : run Π (s : State) → Nat :=
      λ (s : State) → match s motive (λ _ → Nat) | mkP x => x

    data Action : Type where
      actDown : Action
      actHold : Action
      actUp   : Action

    data Box : Type where
      bnil  : Box
      bcons : Π (+ lo : Nat) → Π (+ hi : Nat) → Π (+ rest : Box) → Box

    data NList : Type where
      nnil  : NList
      ncons : Π (+ w : Nat) → Π (+ rest : NList) → NList

    data StayOrMove (A : Type) (B : Type) : Type where
      moved  : A → StayOrMove A B
      stayed : B → StayOrMove A B

    def num-dims        : run Nat := 1
    def state-bias      : run Nat := 100
    def horizon         : run Nat := 40
    def reward-offset   : run Nat := 100
    def target-rate-num : run Nat := 102
    def target-rate-den : run Nat := 1

    def get-dim : run Π (+ s : State) → Π (+ d : Nat) → Nat :=
      λ (+ s : State) → λ (+ d : Nat) →
        match d motive (λ _ → Nat)
          | 0 => getX s
          | suc _ => 0

    def mk-state : run Π (+ coords : NList) → State :=
      λ (+ coords : NList) →
        match coords motive (λ _ → State)
          | nnil => mkP 100
          | ncons x _ => mkP x

    def init-box : run Box := bcons 99 101 bnil
    def safe-box : run Box := bcons 80 120 bnil

    def InBoxAt : spec Π (d : Nat) → Π (b : Box) → Π (+ s : State) → Type :=
      λ (d : Nat) → λ (b : Box) → λ (+ s : State) →
        match b motive (λ _ → Type)
          | bnil => Unit
          | bcons lo hi rest =>
              (Le lo (get-dim s d) × Le (get-dim s d) hi) × InBoxAt (suc d) rest s

    def InBox : spec Π (b : Box) → Π (+ s : State) → Type :=
      λ (b : Box) → λ (+ s : State) → InBoxAt 0 b s

    def step-state : run Π (+ s : State) → Π (+ a : Action) → State :=
      λ (+ s : State) → λ (+ a : Action) →
        match a motive (λ _ → State)
          | actDown => mkP (minus (getX s) 6)
          | actHold => mkP (getX s)
          | actUp   => mkP (plus (getX s) 6)

    def step-reward : run Π (+ s : State) → Π (+ a : Action) → Nat :=
      λ (+ s : State) → λ (+ a : Action) →
        match a motive (λ _ → Nat)
          | actDown => getX s
          | actHold => 90
          | actUp   => minus 208 (getX s)

    def step : run Π (+ s : State) → Π (+ a : Action) → State × Nat :=
      λ (+ s : State) → λ (+ a : Action) → (step-state s a, step-reward s a)

    def step-box : run Π (+ b : Box) → Π (+ a : Action) → Box :=
      λ (+ b : Box) → λ (+ a : Action) →
        match b motive (λ _ → Box)
          | bnil => bnil
          | bcons lo hi _ =>
              (match a motive (λ _ → Box)
                | actDown => bcons (minus lo 6) (minus hi 6) bnil
                | actHold => bcons lo hi bnil
                | actUp   => bcons (plus lo 6) (plus hi 6) bnil)

    def reward-box-lo : run Π (+ b : Box) → Π (+ a : Action) → Nat :=
      λ (+ b : Box) → λ (+ a : Action) →
        match b motive (λ _ → Nat)
          | bnil => 0
          | bcons lo hi _ =>
              (match a motive (λ _ → Nat)
                | actDown => lo
                | actHold => 90
                | actUp   => minus 208 hi)

    def ff-minus-mono : evidence Π (k : Nat) → Π (+ a : Nat) → Π (+ b : Nat) →
                                 Π (_ : Le a b) → Le (minus a k) (minus b k) :=
      λ (k : Nat) →
        match k motive (λ (m : Nat) → Π (+ x : Nat) → Π (+ y : Nat) →
          Π (_ : Le x y) → Le (minus x m) (minus y m))
          | 0 => λ (+ x : Nat) → λ (+ y : Nat) → λ (h : Le x y) → h
          | suc m1 => λ (+ x : Nat) → λ (+ y : Nat) →
              (match x motive (λ (x0 : Nat) → Π (+ y0 : Nat) → Π (_ : Le x0 y0) →
                 Le (minus x0 (suc m1)) (minus y0 (suc m1)))
                | 0 => λ (+ y0 : Nat) → λ (_ : Unit) → tt
                | suc x1 => λ (+ y0 : Nat) →
                    match y0 motive (λ (y1 : Nat) → Π (_ : Le (suc x1) y1) →
                      Le (minus x1 m1) (minus y1 (suc m1)))
                      | 0 => λ (h : Empty) → matchEmpty h motive (λ _ → Le (minus x1 m1) 0)
                      | suc y1 => λ (h : Le x1 y1) → ff-minus-mono m1 x1 y1 h) y

    def ff-le-suc : evidence Π (n : Nat) → Le n (suc n) :=
      λ (n : Nat) →
        match n motive (λ (x : Nat) → Le x (suc x))
          | 0 => tt
          | suc m => ff-le-suc m

    def ff-minus-suc-right : evidence Π (a : Nat) → Π (b : Nat) → Le (minus a (suc b)) (minus a b) :=
      λ (a : Nat) →
        match a motive (λ (x : Nat) → Π (b : Nat) → Le (minus x (suc b)) (minus x b))
          | 0 => λ (b : Nat) → tt
          | suc a1 => λ (b : Nat) →
              match b motive (λ (y : Nat) → Le (minus (suc a1) (suc y)) (minus (suc a1) y))
                | 0 => ff-le-suc a1
                | suc b1 => ff-minus-suc-right a1 b1

    def ff-minus-le-self : evidence Π (d : Nat) → Π (a : Nat) → Le (minus a d) a :=
      λ (d : Nat) →
        match d motive (λ (y : Nat) → Π (a : Nat) → Le (minus a y) a)
          | 0 => λ (a : Nat) → le-refl a
          | suc d1 => λ (a : Nat) →
              le-trans (minus a (suc d1)) (minus a d1) a
                (ff-minus-suc-right a d1) (ff-minus-le-self d1 a)

    def ff-le-not-gt : evidence Π (a : Nat) → Π (b : Nat) →
                                Π (_ : Le a b) → Π (_ : Le (suc b) a) → Empty :=
      λ (a : Nat) →
        match a motive (λ (x : Nat) → Π (b : Nat) → Π (_ : Le x b) → Π (_ : Le (suc b) x) → Empty)
          | 0 => λ (b : Nat) → λ (_ : Unit) → λ (h : Empty) → h
          | suc a1 => λ (b : Nat) →
              match b motive (λ (y : Nat) → Π (_ : Le (suc a1) y) → Π (_ : Le (suc y) (suc a1)) → Empty)
                | 0 => λ (h : Empty) → λ (_ : Unit) → h
                | suc b1 => λ (h1 : Le a1 b1) → λ (h2 : Le (suc b1) a1) → ff-le-not-gt a1 b1 h1 h2

    def ff-minus-anti-right : evidence Π (+ a : Nat) → Π (b1 : Nat) → Π (b2 : Nat) →
                                       Π (_ : Le b1 b2) → Le (minus a b2) (minus a b1) :=
      λ (+ a : Nat) → λ (b1 : Nat) → λ (b2 : Nat) →
        match b2 motive (λ (y : Nat) → Π (_ : Le b1 y) → Le (minus a y) (minus a b1))
          | 0 => λ (h : Le b1 0) →
              (match b1 motive (λ (x : Nat) → Π (_ : Le x 0) → Le (minus a 0) (minus a x))
                | 0 => λ (_ : Unit) → le-refl a
                | suc x1 => λ (he : Empty) → matchEmpty he motive (λ _ → Le (minus a 0) (minus a (suc x1)))) h
          | suc y1 => λ (h : Le b1 (suc y1)) →
              (match (compare b1 (suc y1)) motive (λ (o : Ordering) →
                 Π (_ : CompareAt b1 (suc y1) o) → Le (minus a (suc y1)) (minus a b1))
                | lt => λ (hlt : Le (suc b1) (suc y1)) →
                    le-trans (minus a (suc y1)) (minus a y1) (minus a b1)
                      (ff-minus-suc-right a y1) (ff-minus-anti-right a b1 y1 hlt)
                | eq => λ (heq : {b1 ≡ suc y1 : Nat}) →
                    rewrite heq motive (λ z → Le (minus a (suc y1)) (minus a z)) in
                    le-refl (minus a (suc y1))
                | gt => λ (hgt : Le (suc (suc y1)) b1) →
                    matchEmpty (ff-le-not-gt b1 (suc y1) h hgt) motive (λ _ → Le (minus a (suc y1)) (minus a b1)))
                (compare-sound b1 (suc y1))

    def step-box-moves : evidence
        Π (+ b : Box) → Π (+ s : State) → Π (+ a : Action) →
        Π (_ : InBox b s) → Π (_ : InBox safe-box s) →
        InBox (step-box b a) (fst (step s a)) :=
      λ (+ b : Box) →
        match b motive (λ (bx : Box) → Π (+ s : State) → Π (+ a : Action) →
          Π (_ : InBox bx s) → Π (_ : InBox safe-box s) →
          InBox (step-box bx a) (fst (step s a)))
          | bnil => λ (+ s : State) → λ (+ a : Action) → λ (_ : Unit) → λ (_ : InBox safe-box s) → tt
          | bcons lo hi rest => λ (+ s : State) → λ (+ a : Action) →
              λ (hb : (Le lo (getX s) × Le (getX s) hi) × InBoxAt 1 rest s) →
              λ (_ : InBox safe-box s) →
                let (hp, _) = hb in
                let (hlo, hhi) = hp in
                (match a motive (λ (act : Action) →
                   InBox (step-box (bcons lo hi rest) act) (step-state s act))
                  | actDown =>
                      ((ff-minus-mono 6 lo (getX s) hlo, ff-minus-mono 6 (getX s) hi hhi), tt)
                  | actHold =>
                      ((hlo, hhi), tt)
                  | actUp =>
                      ((plus-mono-left lo (getX s) 6 hlo, plus-mono-left (getX s) hi 6 hhi), tt))

    def step-box-sound : evidence
        Π (+ b : Box) → Π (+ s : State) → Π (+ a : Action) →
        Π (_ : InBox b s) → Π (_ : InBox safe-box s) →
        StayOrMove (InBox (step-box b a) (fst (step s a))) (InBox b (fst (step s a))) :=
      λ (+ b : Box) → λ (+ s : State) → λ (+ a : Action) →
      λ (hb : InBox b s) → λ (hs : InBox safe-box s) →
        moved (step-box-moves b s a hb hs)

    def reward-box-lo-sound : evidence
        Π (+ b : Box) → Π (+ s : State) → Π (+ a : Action) →
        Π (_ : InBox b s) → Π (_ : InBox safe-box s) →
        Le (reward-box-lo b a) (snd (step s a)) :=
      λ (+ b : Box) →
        match b motive (λ (bx : Box) → Π (+ s : State) → Π (+ a : Action) →
          Π (_ : InBox bx s) → Π (_ : InBox safe-box s) →
          Le (reward-box-lo bx a) (snd (step s a)))
          | bnil => λ (+ s : State) → λ (+ a : Action) → λ (_ : Unit) → λ (_ : InBox safe-box s) → tt
          | bcons lo hi rest => λ (+ s : State) → λ (+ a : Action) →
              λ (hb : (Le lo (getX s) × Le (getX s) hi) × InBoxAt 1 rest s) →
              λ (_ : InBox safe-box s) →
                let (hp, _) = hb in
                let (hlo, hhi) = hp in
                (match a motive (λ (act : Action) →
                   Le (reward-box-lo (bcons lo hi rest) act) (step-reward s act))
                  | actDown => hlo
                  | actHold => tt
                  | actUp   => ff-minus-anti-right 208 (getX s) hi hhi)

    #{hi_section}
    """
  end

  defp flat_stay_or_move_graded_book do
    flat_periodic_graded_book(false)
    |> String.replace(
      "def target-rate-num : run Nat := 102",
      "def target-rate-num : run Nat := 104"
    )
    |> String.replace(
      "def init-box : run Box := bcons 99 101 bnil",
      "def init-box : run Box := bcons 106 110 bnil"
    )
    |> String.replace("| actDown => getX s", "| actDown => minus 200 (getX s)")
    |> String.replace("| actUp   => minus 200 (getX s)", "| actUp   => getX s")
    |> String.replace("| actDown => lo", "| actDown => minus 200 hi")
    |> String.replace("| actUp   => minus 200 hi", "| actUp   => lo")
    |> String.replace("| actDown => hlo", "| actDown => fp-minus-anti-right 200 (getX s) hi hhi")
    |> String.replace(
      "| actUp   => fp-minus-anti-right 200 (getX s) hi hhi",
      "| actUp   => hlo"
    )
  end

  defp stabilizer_with_extra_action do
    File.read!(@stabilizer)
    |> String.replace("  actPos : Action\n", "  actPos : Action\n  actIdle : Action\n")
    |> String.replace(
      "| actPos => mkStab (minus (plus (stPos s) (stVel s)) 1000) (plus (stVel s) 2)",
      "| actPos => mkStab (minus (plus (stPos s) (stVel s)) 1000) (plus (stVel s) 2)\n      | actIdle => mkStab (minus (plus (stPos s) (stVel s)) 1000) (stVel s)"
    )
    |> String.replace(
      "bcons (plus vLo 2) (plus vHi 2) bnil)))",
      "bcons (plus vLo 2) (plus vHi 2) bnil)\n                  | actIdle =>\n                      bcons (minus (plus pLo vLo) 1000) (minus (plus pHi vHi) 1000)\n                        (bcons vLo vHi bnil)))"
    )
    |> String.replace(
      "plus-mono-left (stVel s) vHi 2 hvHi2),\n                            tt))))",
      "plus-mono-left (stVel s) vHi 2 hvHi2),\n                            tt))\n                    | actIdle =>\n                        moved\n                          ((stab-minus-mono 1000 (plus pLo vLo) (plus (stPos s) (stVel s))\n                              (stab-plus-mono pLo (stPos s) vLo (stVel s) hpLo hvLo1),\n                            stab-minus-mono 1000 (plus (stPos s) (stVel s)) (plus pHi vHi)\n                              (stab-plus-mono (stPos s) pHi (stVel s) vHi hpHi hvHi1)),\n                           ((hvLo2, hvHi2),\n                            tt))))"
    )
  end

  defp tri_action_asymmetric do
    File.read!(@tri_action)
    |> String.replace("bcons 94 106 bnil", "bcons 93 106 bnil")
    |> String.replace("le-bool-ord 94 (getPos s)", "le-bool-ord 93 (getPos s)")
    |> String.replace("Le 94 (getPos s)", "Le 93 (getPos s)")
    |> String.replace("tri-le-bool-of-le 94 (getPos s)", "tri-le-bool-of-le 93 (getPos s)")
  end

  defp tri_action_without_in_box_at do
    File.read!(@tri_action)
    |> String.replace(
      """
      def InBoxAt : spec Π (d : Nat) → Π (b : Box) → Π (+ s : State) → Type :=
        λ (d : Nat) → λ (b : Box) → λ (+ s : State) →
          match b motive (λ _ → Type)
            | bnil => Unit
            | bcons lo hi rest =>
                (Le lo (get-dim s d) × Le (get-dim s d) hi) × InBoxAt (suc d) rest s

      def InBox : spec Π (b : Box) → Π (+ s : State) → Type :=
        λ (b : Box) → λ (+ s : State) → InBoxAt 0 b s
      """
      |> String.trim_trailing(),
      """
      def InBox : spec Π (b : Box) → Π (+ s : State) → Type :=
        λ (b : Box) → λ (+ s : State) →
          match b motive (λ _ → Type)
            | bnil => Unit
            | bcons lo hi _ => Le lo (getPos s) × Le (getPos s) hi
      """
      |> String.trim_trailing()
    )
    |> String.replace(
      "λ (hb : (Le lo (getPos s) × Le (getPos s) hi) × InBoxAt 1 rest s) →",
      "λ (hb : Le lo (getPos s) × Le (getPos s) hi) →"
    )
    |> String.replace(
      "let (hp, _) = hb in\n            let (hlo, hhi) = hp in",
      "let (hlo, hhi) = hb in"
    )
    |> String.replace("((tri-minus-mono 108", "(tri-minus-mono 108")
    |> String.replace("((tri-minus-mono 100", "(tri-minus-mono 100")
    |> String.replace("((tri-minus-mono 92", "(tri-minus-mono 92")
    |> String.replace("hhi)), tt)", "hhi))")
    |> String.replace(
      "λ (hs : (Le 94 (getPos s) × Le (getPos s) 106) × Unit) →\n    let (hp, _) = hs in\n    let (hlo, hhi) = hp in",
      "λ (hs : Le 94 (getPos s) × Le (getPos s) 106) →\n    let (hlo, hhi) = hs in"
    )
  end

  defp strip_paths(text) do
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

  defp has_hole?({:hole, _}), do: true
  defp has_hole?(t) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.any?(&has_hole?/1)
  defp has_hole?(l) when is_list(l), do: Enum.any?(l, &has_hole?/1)
  defp has_hole?(m) when is_map(m), do: m |> Map.values() |> Enum.any?(&has_hole?/1)
  defp has_hole?(_), do: false

  defp tmp(label) do
    path =
      Path.join(
        System.tmp_dir!(),
        "muro_synth_numeric_#{label}_#{System.unique_integer([:positive])}_#{System.system_time(:nanosecond)}"
      )

    File.rm_rf!(path)
    File.mkdir_p!(path)
    on_exit(fn -> File.rm_rf!(path) end)
    path
  end
end
