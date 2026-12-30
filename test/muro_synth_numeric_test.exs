defmodule Muro.SynthNumericTest do
  use ExUnit.Case, async: false

  alias Muro.Synth.Numeric.{Book, Cegar, Cegis, Features, Host}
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

    {naga_out, naga_status} =
      System.cmd(
        "cargo",
        ["run", "--quiet", "--release", "--locked", "--" | wgsl_files],
        cd: Path.expand("test/support/naga_validate"),
        stderr_to_stdout: true
      )

    assert naga_status == 0, naga_out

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

    {naga_out2, naga_status2} =
      System.cmd(
        "cargo",
        ["run", "--quiet", "--release", "--locked", "--" | wgsl2_files],
        cd: Path.expand("test/support/naga_validate"),
        stderr_to_stdout: true
      )

    assert naga_status2 == 0, naga_out2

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

    {naga_out1, naga_status1} =
      System.cmd(
        "cargo",
        ["run", "--quiet", "--release", "--locked", "--" | wgsl1_files],
        cd: Path.expand("test/support/naga_validate"),
        stderr_to_stdout: true
      )

    assert naga_status1 == 0, naga_out1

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
  test "Swimmer numeric synthesis regenerates examples/rl_swimmer_synth_policy.muro, checks with zero axioms, validates WGSL via naga, and catches tampering" do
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

    for name <- @graded_theorems ++ @graded_gpu_theorems do
      assert %{mode: :evidence, body: body} = Enum.find(parsed, &(&1[:name] == name)),
             "missing #{name} in #{@swimmer_pol}"

      assert body != nil
    end

    # Regenerate from scratch using the general synthesizer (zero seeding).
    dir = tmp("swimmer_regen")
    out = Path.join(dir, "rl_swimmer_synth_policy.muro")

    assert {:exit, 0, "", report} =
             Muro.CLI.Synth.run([@swimmer_env, "--on", "numeric", "--out", out, "--json"])

    payload = report |> Enum.join("\n") |> JSON.decode!()
    assert payload["status"] == "certified"
    assert payload["certificate"] == "cegar-cshrl"
    assert payload["cegar"]["period"] == 12
    assert payload["cegar"]["cert_rate_num"] == 65_753
    assert payload["cegar"]["cert_rate_den"] == 1
    assert payload["cegar"]["phi_max"] == 22_900

    regenerated = File.read!(out)
    assert strip_paths(regenerated) == strip_paths(committed)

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

    {naga_out, naga_status} =
      System.cmd(
        "cargo",
        ["run", "--quiet", "--release", "--locked", "--" | wgsl_files],
        cd: Path.expand("test/support/naga_validate"),
        stderr_to_stdout: true
      )

    assert naga_status == 0, naga_out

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

    for phi <- 0..11 do
      assert mod.synthPolicyU32(phi) == mod.actToU32(mod.policy_at(phi, s0))
      assert mod.nextPhaseU32(phi) == mod.next_phase(phi)
    end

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
        "def cert-rate-num : run Nat := 65753",
        "def cert-rate-num : run Nat := 65900"
      )
    )

    assert {:error, msg_rate} = Muro.check_file(tampered_rate)
    assert msg_rate =~ "cegar-leaf-"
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
