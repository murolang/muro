defmodule Muro.RlGridTest do
  use ExUnit.Case, async: false

  @env_path "examples/rl_grid.muro"
  @policy_path "examples/rl_grid_policy.muro"

  @env_kernels ~w(batchNextStates batchRewards batchRewardCodes batchDones batchInitStart)
  @policy_kernels ~w(batchPolicy batchNextStates batchRewards batchRewardCodes batchDones batchInitStart)

  @walls MapSet.new([1, 5, 11, 13])
  @goal 15
  @valid_cells [0, 2, 3, 4, 6, 7, 8, 9, 10, 12, 14, 15]

  @f32_zero 0x00000000
  @f32_neg_one 0xBF800000

  test "rl_grid.muro and rl_grid_policy.muro check with zero axioms and prove all theorems" do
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
          cell-valid move-agrees reward-agrees step-preserves-valid
          step-reward-bounded goal-absorbing-state goal-absorbing-reward
          goal-absorbing-done goal-absorbing-step step-done-binary
          gmap-lane gzip-lane vlookup-map-fsuc vlookup-fins ggen-lane
          step-reward-code-agrees batch-next-lane batch-done-lane
          batch-reward-lane batch-reward-code-lane batch-init-lane
          batch-next-preserves-valid
        ) do
      defn = Enum.find(env_parsed, &(&1[:name] == name))
      assert %{mode: :evidence, body: body} = defn, "missing #{name} in #{@env_path}"
      assert body != nil
    end

    for name <- ~w(
          dom-to-pointwise pointwise-to-dom dijkstra-agrees
          policy-computed-by-dijkstra policy-u32-agrees policy-u32-is-dijkstra
          batch-policy-lane qSolve-closed q-coindHomo q-value-is-neg-dist
          homo-trans homo-reward homo-policy-closer
          homo-solve-eq homo-value-bisim homo-actionValue-bisim
          grid-value-is-neg-dist lift-quotient-coindHomo grid-coindHomo
          restricted-coindHomo grid-coinductiveHomomorphism policy-is-top
          policy-cshrl-optimal policy-subsumes-partial-sum
          policy-dominates-all-policies policy-dominates-returns-sum
          policy-reaches-goal no-shorter-action-seq no-faster-policy
        ) do
      defn = Enum.find(pol_parsed, &(&1[:name] == name))
      assert %{mode: :evidence, body: body} = defn, "missing #{name} in #{@policy_path}"
      assert body != nil
    end
  end

  test "WGSL emission produces valid shaders accepted by naga with no invalid identifiers" do
    env_dir = tmp("env_wgsl")
    assert {:ok, env_paths} = Muro.emit_wgsl(@env_path, out: env_dir)
    env_wgsl = Enum.filter(env_paths, &String.ends_with?(&1, ".wgsl"))

    assert env_wgsl |> Enum.map(&Path.basename/1) |> Enum.sort() ==
             Enum.sort(Enum.map(@env_kernels, &(&1 <> ".wgsl")))

    pol_dir = tmp("pol_wgsl")
    assert {:ok, pol_paths} = Muro.emit_wgsl(@policy_path, out: pol_dir)
    pol_wgsl = Enum.filter(pol_paths, &String.ends_with?(&1, ".wgsl"))

    assert pol_wgsl |> Enum.map(&Path.basename/1) |> Enum.sort() ==
             Enum.sort(Enum.map(@policy_kernels, &(&1 <> ".wgsl")))

    rewards_src = File.read!(Path.join(pol_dir, "kernels/batchRewards.wgsl"))
    assert rewards_src =~ "array<f32>"
    assert rewards_src =~ "bitcast<f32>(0xBF800000u)"
    assert rewards_src =~ "bitcast<f32>(0x00000000u)"

    reward_codes_src = File.read!(Path.join(pol_dir, "kernels/batchRewardCodes.wgsl"))
    assert reward_codes_src =~ "array<u32>"
    assert reward_codes_src =~ "select(1u, 0u"

    policy_src = File.read!(Path.join(pol_dir, "kernels/batchPolicy.wgsl"))
    assert policy_src =~ "@workgroup_size(64)"
    assert policy_src =~ "var<storage, read> states: array<u32>;"

    lib_src = File.read!(Path.join(pol_dir, "src/lib.rs"))

    assert lib_src =~
             "pub fn batchPolicy(gpu: &Gpu, states: &[u32]) -> Result<Vec<u32>, GpuError>"

    assert lib_src =~
             "pub fn batchNextStates(gpu: &Gpu, states: &[u32], actions: &[u32]) -> Result<Vec<u32>, GpuError>"

    assert lib_src =~
             "pub fn batchRewards(gpu: &Gpu, states: &[u32], actions: &[u32]) -> Result<Vec<f32>, GpuError>"

    assert lib_src =~
             "pub fn batchRewardCodes(gpu: &Gpu, states: &[u32], actions: &[u32]) -> Result<Vec<u32>, GpuError>"

    assert lib_src =~
             "pub fn batchDones(gpu: &Gpu, states: &[u32], actions: &[u32]) -> Result<Vec<u32>, GpuError>"

    assert lib_src =~ "pub fn batchInitStart(gpu: &Gpu, n: u64) -> Result<Vec<u32>, GpuError>"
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

  test "CPU evaluator batched rollout reaches the goal in exact shortest-path steps from every valid start" do
    funs = eval_image(@policy_path)
    dists = bfs_shortest_distances()

    # Check all 48 (valid state, action) transitions against the independent oracle.
    pairs = for s <- @valid_cells, a <- 0..3, do: {s, a}
    st_in = Enum.map(pairs, &elem(&1, 0))
    ac_in = Enum.map(pairs, &elem(&1, 1))

    got_next = eval_u32_vec(funs, "batchNextStates", [vec_u32(st_in), vec_u32(ac_in)])
    got_rew = eval_f32_vec(funs, "batchRewards", [vec_u32(st_in), vec_u32(ac_in)])
    got_rew_code = eval_u32_vec(funs, "batchRewardCodes", [vec_u32(st_in), vec_u32(ac_in)])
    got_done = eval_u32_vec(funs, "batchDones", [vec_u32(st_in), vec_u32(ac_in)])

    for {{s, a}, i} <- Enum.with_index(pairs) do
      {exp_next, exp_rew, exp_done} = ref_step(s, a)
      exp_code = if s == @goal, do: 0, else: 1
      assert Enum.at(got_next, i) == exp_next, "next mismatch at (#{s}, #{a})"
      assert Enum.at(got_rew, i) == exp_rew, "reward mismatch at (#{s}, #{a})"
      assert Enum.at(got_rew_code, i) == exp_code, "reward code mismatch at (#{s}, #{a})"
      assert Enum.at(got_done, i) == exp_done, "done mismatch at (#{s}, #{a})"
      assert exp_next < 16 and not MapSet.member?(@walls, exp_next)
    end

    # Check batchInitStart kernel.
    assert eval_u32_vec(funs, "batchInitStart", [{:nat, 12}]) == List.duplicate(0, 12)

    # Full 12-lane simultaneous batched rollout starting from every valid cell.
    init_states = @valid_cells
    init_reached = Enum.map(init_states, fn s -> if s == @goal, do: 0, else: nil end)
    init_returns = List.duplicate(0, length(init_states))

    {final_states, reached_at, returns} =
      Enum.reduce(1..8, {init_states, init_reached, init_returns}, fn step_idx,
                                                                      {states, reached, rets} ->
        actions = eval_u32_vec(funs, "batchPolicy", [vec_u32(states)])
        rewards = eval_f32_vec(funs, "batchRewards", [vec_u32(states), vec_u32(actions)])
        dones = eval_u32_vec(funs, "batchDones", [vec_u32(states), vec_u32(actions)])
        nexts = eval_u32_vec(funs, "batchNextStates", [vec_u32(states), vec_u32(actions)])

        for {s, r, d, ns} <- Enum.zip([states, rewards, dones, nexts]) do
          assert ns < 16 and not MapSet.member?(@walls, ns)
          assert d == if(ns == @goal, do: 1, else: 0)
          assert r == if(s == @goal, do: @f32_zero, else: @f32_neg_one)
          if s == @goal, do: assert(ns == @goal)
        end

        new_reached =
          Enum.zip_with(reached, nexts, fn prev, ns ->
            if prev == nil and ns == @goal, do: step_idx, else: prev
          end)

        new_rets =
          Enum.zip_with(rets, rewards, fn acc, r ->
            delta = if r == @f32_neg_one, do: -1, else: 0
            acc + delta
          end)

        {nexts, new_reached, new_rets}
      end)

    assert final_states == List.duplicate(@goal, length(@valid_cells))

    for {start, steps, ret} <- Enum.zip([@valid_cells, reached_at, returns]) do
      expected_dist = Map.fetch!(dists, start)

      assert steps == expected_dist,
             "start #{start}: took #{steps} steps, expected #{expected_dist}"

      assert ret == -expected_dist, "start #{start}: return #{ret}, expected #{-expected_dist}"
    end
  end

  test "out-of-range actions (a >= 4) leave state unchanged and reward depends only on goal" do
    # Documented behavior in rl_grid.muro (moveU32, stepRewardU32, stepRewardCodeU32,
    # stepDoneU32): actions outside 0..3 leave the state unchanged (no movement),
    # reward depends solely on whether the current state is the goal (0.0 / code 0 at
    # cell 15, -1.0 / code 1 on non-goal states), and done is 1 iff the resulting
    # state is the goal.
    funs = eval_image(@policy_path)
    oob_actions = [4, 5, 7, 15, 255, 1024, 0xFFFFFFFF]
    pairs = for s <- @valid_cells, a <- oob_actions, do: {s, a}
    st_in = Enum.map(pairs, &elem(&1, 0))
    ac_in = Enum.map(pairs, &elem(&1, 1))

    got_next = eval_u32_vec(funs, "batchNextStates", [vec_u32(st_in), vec_u32(ac_in)])
    got_rew = eval_f32_vec(funs, "batchRewards", [vec_u32(st_in), vec_u32(ac_in)])
    got_rew_code = eval_u32_vec(funs, "batchRewardCodes", [vec_u32(st_in), vec_u32(ac_in)])
    got_rew_exact = eval_reward_vec(funs, "batchRewardsExact", [vec_u32(st_in), vec_u32(ac_in)])
    got_done = eval_u32_vec(funs, "batchDones", [vec_u32(st_in), vec_u32(ac_in)])

    for {{s, a}, i} <- Enum.with_index(pairs) do
      exp_rew = if s == @goal, do: @f32_zero, else: @f32_neg_one
      exp_code = if s == @goal, do: 0, else: 1
      exp_done = if s == @goal, do: 1, else: 0

      assert Enum.at(got_next, i) == s, "expected unchanged state for (#{s}, #{a})"
      assert Enum.at(got_rew, i) == exp_rew, "unexpected F32 reward for (#{s}, #{a})"
      assert Enum.at(got_rew_code, i) == exp_code, "unexpected U32 reward code for (#{s}, #{a})"
      assert Enum.at(got_rew_exact, i) == exp_code, "unexpected Reward for (#{s}, #{a})"
      assert Enum.at(got_done, i) == exp_done, "unexpected done flag for (#{s}, #{a})"
    end
  end

  test "emitted Elixir module omits proofs and matches the shortest-path oracle" do
    mod = Module.concat(Muro.RlGridPolicyElixir, "N#{System.unique_integer([:positive])}")
    assert {:ok, src} = Muro.emit_file(@policy_path, mod)
    assert {:ok, book} = Muro.Load.file(@policy_path)

    # Extract every emitted def/defp name and verify no spec or evidence
    # declaration from the loaded book (or its emitted spelling) is emitted.
    emitted_defs =
      Regex.scan(~r/^[ \t]*defp?[ \t]+([A-Za-z_][A-Za-z0-9_]*[?!]?)/m, src)
      |> Enum.map(&Enum.at(&1, 1))
      |> MapSet.new()

    non_run_names =
      for d <- book, d[:mode] in [:spec, :evidence], do: d.name

    assert "CoindHomo" in non_run_names
    assert "grid-coindHomo" in non_run_names
    assert "dijkstra-optimal-le" in non_run_names
    assert "policy-dominates-all-policies" in non_run_names
    assert "batch-reward-lane" in non_run_names
    assert "batch-reward-code-lane" in non_run_names
    assert "batch-init-lane" in non_run_names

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

    refute src =~ "muro__CoindHomo"
    refute src =~ "grid_coindHomo"
    refute src =~ "dijkstra_optimal"
    refute src =~ "policy_dominates_all_policies"

    compiled = Code.compile_string(src)
    assert Enum.any?(compiled, fn {m, _} -> m == mod end)
    dists = bfs_shortest_distances()

    for start <- @valid_cells do
      {final_s, steps, total_cost} =
        Enum.reduce(1..8, {start, if(start == @goal, do: 0, else: nil), 0}, fn t,
                                                                               {s, hit, cost} ->
          a = apply(mod, :policyU32, [s])
          step = apply(mod, :envStep, [s, a])
          ns = apply(mod, :outNext, [step])
          rew = apply(mod, :outReward, [step])
          done = apply(mod, :outDone, [step])

          assert ns == apply(mod, :moveU32, [s, a])
          assert rew == apply(mod, :stepRewardU32, [s, a])
          assert done == apply(mod, :stepDoneU32, [s, a])
          assert done == if(ns == @goal, do: 1, else: 0)

          step_cost = apply(mod, :rewardNeg, [rew])
          assert rew == {:negNat, step_cost}
          assert apply(mod, :rewardToCodeU32, [rew]) == apply(mod, :stepRewardCodeU32, [s, a])
          assert apply(mod, :stepRewardCodeU32, [s, a]) == step_cost

          new_hit = if hit == nil and ns == @goal, do: t, else: hit
          {ns, new_hit, cost + step_cost}
        end)

      expected = Map.fetch!(dists, start)
      assert final_s == @goal
      assert steps == expected
      assert total_cost == expected
    end
  end

  test "refusal cases: false shorter rollout and evidence-to-run promotion fail checking" do
    dir = tmp("refuse")
    File.cp!(@env_path, Path.join(dir, "rl_grid.muro"))
    File.cp!("examples/dijkstra.muro", Path.join(dir, "dijkstra.muro"))
    File.cp!(@policy_path, Path.join(dir, "rl_grid_policy.muro"))

    bad_short = Path.join(dir, "bad_short.muro")

    File.write!(bad_short, """
    import "rl_grid_policy.muro"

    def impossible-five : evidence {rolloutCell policyCell 5 c0 ≡ c15 : Cell} := refl
    """)

    assert {:error, msg} = Muro.check_file(bad_short)
    assert msg =~ "impossible-five"

    bad_wall = Path.join(dir, "bad_wall.muro")

    File.write!(bad_wall, """
    import "rl_grid_policy.muro"

    def leak : run CoindHomo gridRank := grid-coindHomo
    """)

    assert {:error, msg} = Muro.check_file(bad_wall)
    assert msg =~ "leak"
    assert msg =~ "no promotion"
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

  defp ref_step(s, _a) when s == @goal, do: {@goal, @f32_zero, 1}

  defp ref_step(s, a) do
    row = div(s, 4)
    col = rem(s, 4)

    {nr, nc} =
      case a do
        0 -> {max(row - 1, 0), col}
        1 -> {min(row + 1, 3), col}
        2 -> {row, max(col - 1, 0)}
        3 -> {row, min(col + 1, 3)}
        _ -> {row, col}
      end

    cand = nr * 4 + nc
    ns = if MapSet.member?(@walls, cand), do: s, else: cand
    {ns, @f32_neg_one, if(ns == @goal, do: 1, else: 0)}
  end

  # Independent BFS shortest-path oracle on the 4x4 gridworld.
  defp bfs_shortest_distances do
    rev_adj =
      Enum.reduce(@valid_cells, %{}, fn s, acc ->
        Enum.reduce(0..3, acc, fn a, acc2 ->
          {ns, _, _} = ref_step(s, a)
          Map.update(acc2, ns, [s], &[s | &1])
        end)
      end)

    bfs(:queue.from_list([@goal]), %{@goal => 0}, rev_adj)
  end

  defp bfs(q, dists, rev_adj) do
    case :queue.out(q) do
      {:empty, _} ->
        dists

      {{:value, u}, q1} ->
        du = Map.fetch!(dists, u)

        {q2, dists2} =
          Enum.reduce(Map.get(rev_adj, u, []), {q1, dists}, fn v, {qa, da} ->
            if Map.has_key?(da, v) do
              {qa, da}
            else
              {:queue.in(v, qa), Map.put(da, v, du + 1)}
            end
          end)

        bfs(q2, dists2, rev_adj)
    end
  end

  defp eval_image(path) do
    {:ok, book} = Muro.Load.file(path)
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, funs} = Muro.IR.elaborate(book, closures: true)
    funs
  end

  defp eval_u32_vec(funs, name, args) do
    assert {:ok, value} = Muro.IR.Eval.call(funs, name, args, fuel: 4_000_000)
    flatten_u32(value)
  end

  defp eval_f32_vec(funs, name, args) do
    assert {:ok, value} = Muro.IR.Eval.call(funs, name, args, fuel: 4_000_000)
    flatten_f32(value)
  end

  defp eval_reward_vec(funs, name, args) do
    assert {:ok, value} = Muro.IR.Eval.call(funs, name, args, fuel: 4_000_000)
    flatten_reward(value)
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

  defp flatten_reward({:con, "Vec", "vnil", []}), do: []

  defp flatten_reward({:con, "Vec", "vcons", [_, {:con, "Reward", "negNat", [{:nat, k}]}, tail]}),
    do: [k | flatten_reward(tail)]

  defp has_hole?({:hole, _}), do: true
  defp has_hole?(:hole), do: true
  defp has_hole?(t) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.any?(&has_hole?/1)
  defp has_hole?(l) when is_list(l), do: Enum.any?(l, &has_hole?/1)
  defp has_hole?(m) when is_map(m), do: m |> Map.values() |> Enum.any?(&has_hole?/1)
  defp has_hole?(_), do: false

  defp tmp(tag) do
    dir =
      Path.join(System.tmp_dir!(), "muro_rl_grid_#{tag}_#{System.unique_integer([:positive])}")

    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
