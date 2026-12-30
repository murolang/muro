defmodule Muro.SynthNumericTest do
  use ExUnit.Case, async: false

  alias Muro.Synth.Numeric.{Features, Host}
  alias Muro.Synth.Procedure
  alias Muro.Synth.Procedure.Numeric

  @stabilizer "test/fixtures/numeric_stabilizer.muro"
  @tri_action "test/fixtures/numeric_tri_action.muro"
  @cartpole_env "examples/rl_cartpole_numeric.muro"
  @cartpole_pol "examples/rl_cartpole_synth_policy.muro"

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
    assert {:ok, Numeric} = Procedure.select(@cartpole_env, Muro.Check.default_fuel())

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

    # Zero axioms/holes and all CSH-RL theorems present as evidence.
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

    for name <- @required_theorems ++ ["batch-synth-policy-lane"] do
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
