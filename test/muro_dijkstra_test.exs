defmodule Muro.DijkstraTest do
  use ExUnit.Case, async: true

  test "examples/dijkstra.muro checks with no axioms and proves reachability and optimality" do
    assert Muro.check_file("examples/dijkstra.muro") == :ok
    assert Muro.Check.axiom_lines() == []

    assert {:ok, parsed} = Muro.Parser.parse(File.read!("examples/dijkstra.muro"))
    refute Enum.any?(parsed, &(&1[:kind] == :axiom))

    assert Enum.any?(parsed, fn
             %{kind: :import, path: "std:pq.muro"} -> true
             _ -> false
           end)

    for {name, head} <- [
          {"dijkstra-reach", "HasPath"},
          {"dijkstra-reach-spec", "ReachSpec"},
          {"dijkstra-optimal", "DistLe"},
          {"dijkstra-optimal-le", "Le"},
          {"dijkstra-unreachable", :empty},
          {"dijkstra-src-zero", :idt}
        ] do
      defn = Enum.find(parsed, &(&1[:name] == name))
      assert %{mode: :evidence, body: body, type: type} = defn, "missing #{name}"
      assert body != nil
      assert type_head(type) == head
    end

    assert {:ok, book} = Muro.Load.file("examples/dijkstra.muro")
    names = Enum.map(book, & &1.name)
    assert "PQ" in names
    assert "popMin-spec" in names
    assert "dijkstra" in names
    assert "shortestDist" in names
  end

  test "emitted Elixir computes exact shortest distances on ties, unreachable nodes, zero weights, self-loops, cycles, and large weights" do
    mod = Module.concat(Muro.DijkstraEval, "N#{System.unique_integer([:positive])}")
    assert {:ok, src} = Muro.emit_file("examples/dijkstra.muro", mod)

    # Spec and evidence stay out of emitted code.
    refute src =~ "def ispath"
    refute src =~ "def haspath"
    refute src =~ "def distle"
    refute src =~ "def dijkstrainv"
    refute src =~ "dijkstra_reach"
    refute src =~ "dijkstra_optimal"

    [{^mod, _bin}] = Code.compile_string(src)

    # 1. Empty graph: source has distance 0, every other node is unreachable.
    assert shortest(mod, [], 0, 0) == {:just, 0}
    assert shortest(mod, [], 7, 7) == {:just, 0}
    assert shortest(mod, [], 7, 0) == :nothing

    # 2. Single-node graph with zero-weight and positive-weight self-loops.
    self_only = [{3, 3, 0}, {3, 3, 5}]
    assert shortest(mod, self_only, 3, 3) == {:just, 0}
    assert shortest(mod, self_only, 3, 0) == :nothing

    # 3. Sample graph from the book (diamond ties, parallel edges, self-loops,
    #    zero-weight edge and cycle, unreachable node 5).
    sample = apply(mod, :sampleGraph, [])
    sample_dists = apply(mod, :dijkstra, [sample, 0])
    assert apply(mod, :distOf, [0, sample_dists]) == {:just, 0}
    assert apply(mod, :distOf, [1, sample_dists]) == {:just, 1}
    assert apply(mod, :distOf, [2, sample_dists]) == {:just, 2}
    assert apply(mod, :distOf, [3, sample_dists]) == {:just, 4}
    assert apply(mod, :distOf, [4, sample_dists]) == {:just, 4}
    assert apply(mod, :distOf, [5, sample_dists]) == :nothing
    assert apply(mod, :distOf, [99, sample_dists]) == :nothing

    # 4. Multi-way ties and indirect shorter path beating direct edge.
    ties = [
      {0, 1, 2},
      {1, 4, 3},
      {0, 2, 1},
      {2, 4, 4},
      {0, 3, 5},
      {3, 4, 0},
      {0, 4, 9},
      {4, 5, 2}
    ]

    assert_matches_oracle(mod, ties, 0, 0..6)

    assert Enum.map(0..6, &shortest(mod, ties, 0, &1)) == [
             {:just, 0},
             {:just, 2},
             {:just, 1},
             {:just, 5},
             {:just, 5},
             {:just, 7},
             :nothing
           ]

    # 5. Zero-weight cycles and zero-weight chains interleaved with positive edges.
    zero_cycles = [
      {0, 1, 0},
      {1, 2, 0},
      {2, 0, 0},
      {2, 3, 4},
      {3, 4, 0},
      {4, 3, 0},
      {4, 5, 0},
      {1, 5, 10},
      {6, 7, 0},
      {7, 6, 0}
    ]

    assert_matches_oracle(mod, zero_cycles, 0, 0..7)

    assert Enum.map(0..7, &shortest(mod, zero_cycles, 0, &1)) == [
             {:just, 0},
             {:just, 0},
             {:just, 0},
             {:just, 4},
             {:just, 4},
             {:just, 4},
             :nothing,
             :nothing
           ]

    # 6. Parallel edges in both orders (heavier first and lighter first) + self-loops.
    parallel = [
      {0, 0, 0},
      {0, 0, 10},
      {0, 1, 10},
      {0, 1, 3},
      {0, 1, 7},
      {1, 2, 2},
      {1, 2, 8},
      {0, 2, 6},
      {2, 2, 0},
      {2, 3, 1},
      {1, 3, 12}
    ]

    assert_matches_oracle(mod, parallel, 0, 0..4)

    assert Enum.map(0..4, &shortest(mod, parallel, 0, &1)) == [
             {:just, 0},
             {:just, 3},
             {:just, 5},
             {:just, 6},
             :nothing
           ]

    # 7. Directed asymmetry: path exists 0 -> 1 -> 2 but not 2 -> 0.
    directed = [{0, 1, 2}, {1, 2, 3}]
    assert shortest(mod, directed, 0, 2) == {:just, 5}
    assert shortest(mod, directed, 2, 0) == :nothing
    assert shortest(mod, directed, 2, 1) == :nothing
    assert shortest(mod, directed, 2, 2) == {:just, 0}

    # 8. Non-contiguous vertex IDs and large Nat weights.
    big = 10_000_000_000_000

    large_weights = [
      {42, 100, big},
      {100, 7, big},
      {42, 7, 3 * big},
      {7, 999, 0}
    ]

    assert shortest(mod, large_weights, 42, 42) == {:just, 0}
    assert shortest(mod, large_weights, 42, 100) == {:just, big}
    assert shortest(mod, large_weights, 42, 7) == {:just, 2 * big}
    assert shortest(mod, large_weights, 42, 999) == {:just, 2 * big}
    assert shortest(mod, large_weights, 42, 1) == :nothing

    # 9. Deterministic random small graphs checked against Bellman-Ford reference.
    :rand.seed(:exsss, {514, 1, 2})

    for _ <- 1..30 do
      n = 6
      m = :rand.uniform(14)

      edges =
        for _ <- 1..m do
          {:rand.uniform(n) - 1, :rand.uniform(n) - 1, :rand.uniform(6) - 1}
        end

      src_node = :rand.uniform(n) - 1
      assert_matches_oracle(mod, edges, src_node, 0..(n - 1))
    end
  end

  test "downstream consumer book cites reachability, optimality, unreachability, and source-zero theorems" do
    dir = tmp()
    File.cp!("examples/dijkstra.muro", Path.join(dir, "dijkstra.muro"))
    path = Path.join(dir, "dijkstra_client.muro")

    File.write!(path, """
    import "dijkstra.muro"

    def use-reach-3 : evidence HasPath sampleGraph 0 3 4 :=
      dijkstra-reach sampleGraph 0 3 4 sample-dist-3

    def witness-path-3 : evidence List Edge :=
      use-reach-3 (List Edge)
        (λ (p : List Edge) → λ (_ : IsPath sampleGraph 0 3 p) → λ (_ : {pathWeight p ≡ 4 : Nat}) → p)

    def directPath03 : evidence List Edge :=
      cons (edge 0 3 9) nil

    def directPath03-valid : evidence IsPath sampleGraph 0 3 directPath03 :=
      (refl, (no (no (no (yes refl))), refl))

    def use-opt-direct : evidence Le 4 9 :=
      dijkstra-optimal-le sampleGraph 0 3 4 sample-dist-3 directPath03 directPath03-valid

    def use-unreach-5 : evidence Π (p : List Edge) → Π (_ : IsPath sampleGraph 0 5 p) → Empty :=
      dijkstra-unreachable sampleGraph 0 5 sample-dist-5-unreach

    def use-src-zero : evidence Π (+g : List Edge) → Π (+s : Nat) → {distOf s (dijkstra g s) ≡ just 0 : Maybe Nat} :=
      dijkstra-src-zero
    """)

    assert Muro.check_file(path) == :ok
  end

  test "refusal cases: false distance, false reachability, and mode wall violation" do
    dir = tmp()
    File.cp!("examples/dijkstra.muro", Path.join(dir, "dijkstra.muro"))

    bad_dist = Path.join(dir, "bad_dist.muro")

    File.write!(bad_dist, """
    import "dijkstra.muro"

    def wrong-dist : evidence {shortestDist sampleGraph 0 3 ≡ just 3 : Maybe Nat} := refl
    """)

    assert {:error, msg} = Muro.check_file(bad_dist)
    assert msg =~ "wrong-dist"

    bad_reach = Path.join(dir, "bad_reach.muro")

    File.write!(bad_reach, """
    import "dijkstra.muro"

    def wrong-unreach : evidence {shortestDist sampleGraph 0 5 ≡ just 1 : Maybe Nat} := refl
    """)

    assert {:error, msg} = Muro.check_file(bad_reach)
    assert msg =~ "wrong-unreach"

    bad_wall = Path.join(dir, "bad_wall.muro")

    File.write!(bad_wall, """
    import "dijkstra.muro"

    def leak : run Π (+g : List Edge) → Π (+s : Nat) → {distOf s (dijkstra g s) ≡ just 0 : Maybe Nat} :=
      dijkstra-src-zero
    """)

    assert {:error, msg} = Muro.check_file(bad_wall)
    assert msg =~ "leak"
    assert msg =~ "no promotion"
  end

  test "examples/dijkstra.muro emits cleanly to C, Rust, and ExUnit" do
    dir = tmp()
    copy = Path.join(dir, "dijkstra.muro")
    File.cp!("examples/dijkstra.muro", copy)

    assert {:ok, [h, c]} = Muro.emit_c(copy, nif: false)
    assert File.regular?(h) and File.regular?(c)

    assert {:ok, [rs]} = Muro.emit_rust(copy)
    assert File.regular?(rs)

    assert {:ok, %{source: exunit_src, tests: n}} =
             Muro.emit_exunit("examples/dijkstra.muro", Muro.DijkstraEqTest)

    assert n >= 8
    assert exunit_src =~ "sample-dist-3"
  end

  defp encode_edges(edges) do
    edges
    |> Enum.reverse()
    |> Enum.reduce(nil, fn {u, v, w}, acc -> {:cons, {:edge, u, v, w}, acc} end)
  end

  defp shortest(mod, edges, src, target) do
    apply(mod, :shortestDist, [encode_edges(edges), src, target])
  end

  defp assert_matches_oracle(mod, edges, src, nodes) do
    table = apply(mod, :dijkstra, [encode_edges(edges), src])
    expected = bellman_ford(edges, src, Enum.to_list(nodes))

    for v <- nodes do
      got = apply(mod, :distOf, [v, table])
      want = Map.get(expected, v, :nothing)

      assert got == want,
             "mismatch for node #{v} from src #{src} on #{inspect(edges)}: got #{inspect(got)}, want #{inspect(want)}"
    end
  end

  # Independent nonnegative shortest-path oracle (Bellman-Ford over all nodes).
  defp bellman_ford(edges, src, extra_nodes) do
    all_nodes =
      edges
      |> Enum.flat_map(fn {u, v, _} -> [u, v] end)
      |> Kernel.++([src | extra_nodes])
      |> Enum.uniq()

    init = %{src => {:just, 0}}
    rounds = max(length(all_nodes), 1)

    Enum.reduce(1..rounds, init, fn _, dists ->
      Enum.reduce(edges, dists, fn {u, v, w}, acc ->
        case Map.get(acc, u) do
          {:just, du} ->
            cand = du + w

            case Map.get(acc, v) do
              {:just, dv} when dv <= cand -> acc
              _ -> Map.put(acc, v, {:just, cand})
            end

          _ ->
            acc
        end
      end)
    end)
  end

  defp type_head({:pi, _, _, _, body}), do: type_head(body)
  defp type_head({:app, fun, _}), do: type_head(fun)
  defp type_head({:var, name}), do: name
  defp type_head(:empty), do: :empty
  defp type_head({:idt, _, _, _}), do: :idt

  defp tmp do
    dir = Path.join(System.tmp_dir!(), "muro_dijkstra_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
