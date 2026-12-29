defmodule Muro.BmsspTest do
  use ExUnit.Case, async: true

  # The book is large. A full check under a parallel suite exceeds the
  # default 60s budget.
  @moduletag timeout: 180_000

  test "examples/bmssp.muro checks with no axioms and proves the partial-sorting interface and the optimal label table" do
    assert Muro.check_file("examples/bmssp.muro") == :ok
    assert Muro.Check.axiom_lines() == []

    assert {:ok, parsed} = Muro.Parser.parse(File.read!("examples/bmssp.muro"))
    refute Enum.any?(parsed, &(&1[:kind] == :axiom))
    refute Enum.any?(parsed, fn defn -> defn[:body] == :hole end)

    assert Enum.any?(parsed, fn
             %{kind: :import, path: "dijkstra.muro"} -> true
             _ -> false
           end)

    for {name, head} <- [
          {"dsInit-inv", "PartDSInv"},
          {"dsPull-spec", "PullOutSpec"},
          {"optLabel-optimal", "LabelMaybeLe"},
          {"optLabel-src", :idt},
          {"optLabel-unreachable", :empty},
          {"optDist-agrees-dijkstra", :idt},
          {"optTable-estInv", "EstInv"}
        ] do
      defn = Enum.find(parsed, &(&1[:name] == name))
      assert %{mode: :evidence, body: body, type: type} = defn, "missing #{name}"
      assert body != nil
      assert type_head(type) == head
    end

    for name <- [
          "PartDSInv",
          "OptChain",
          "EstInv",
          "sparsePath",
          "denseQuad",
          "zeroWeight",
          "sparse-opt-1",
          "sparse-opt-4-unreach",
          "dense-opt-3",
          "zero-opt-1",
          "zero-opt-6-unreach",
          "sample-opt-5-unreach",
          "empty-opt-other"
        ] do
      assert Enum.any?(parsed, &(&1[:name] == name)), "missing #{name}"
    end
  end

  test "emitted Elixir runs the partial-sorting structure and the reference distances on sparse, dense, and zero-weight graphs" do
    mod = Module.concat(Muro.BmsspEval, "N#{System.unique_integer([:positive])}")
    assert {:ok, src} = Muro.emit_file("examples/bmssp.muro", mod)

    refute src =~ "def optLabel"
    refute src =~ "def optDist"
    refute src =~ "def optTable"
    refute src =~ "def dsPull_spec"
    refute src =~ "def dsInit_inv"
    refute src =~ "PartDSInv"

    [{^mod, _bin}] = Code.compile_string(src)

    empty = apply(mod, :dsInit, [4, :bInf])
    assert apply(mod, :dsIsEmpty, [empty]) == true
    assert apply(mod, :dsBound, [empty]) == :bInf
    assert apply(mod, :dsBlockCap, [empty]) == 4
    assert apply(mod, :dsSize, [empty]) == 0
    assert apply(mod, :dsLookup, [1, empty]) == :nothing

    l0 = apply(mod, :initLabel, [0])
    l1 = apply(mod, :initLabel, [1])
    worse = apply(mod, :extendLabel, [l0, 1, 5])

    one = apply(mod, :dsInsert, [1, l1, empty])
    assert apply(mod, :dsLookup, [1, one]) == {:just, l1}
    assert apply(mod, :dsSize, [one]) == 1
    assert apply(mod, :dsIsEmpty, [one]) == false

    both = apply(mod, :dsInsert, [1, l1, apply(mod, :dsInsert, [0, l0, empty])])
    assert apply(mod, :dsLookup, [0, both]) == {:just, l0}
    assert apply(mod, :dsLookup, [1, both]) == {:just, l1}

    decreased = apply(mod, :dsInsert, [1, l1, apply(mod, :dsInsert, [1, worse, empty])])
    assert apply(mod, :dsLookup, [1, decreased]) == {:just, l1}

    ignored = apply(mod, :dsInsert, [1, worse, apply(mod, :dsInsert, [1, l1, empty])])
    assert apply(mod, :dsLookup, [1, ignored]) == {:just, l1}

    zero_step = apply(mod, :extendLabel, [l0, 1, 0])
    assert apply(mod, :labelDist, [zero_step]) == 0
    assert apply(mod, :labelHops, [zero_step]) == 1
    assert apply(mod, :labelLtBool, [l0, zero_step]) == true

    cap1 = apply(mod, :dsInit, [1, :bInf])

    pulled =
      apply(mod, :pullPulled, [
        apply(mod, :dsPull, [
          apply(mod, :dsInsert, [1, l1, apply(mod, :dsInsert, [0, l0, cap1])])
        ])
      ])

    assert apply(mod, :kvHeadKey, [pulled]) == {:just, 0}
    assert apply(mod, :length, [pulled]) == 1

    batch = {:cons, {:kv, 2, apply(mod, :initLabel, [2])}, nil}
    prepended = apply(mod, :dsBatchPrepend, [batch, empty])
    assert apply(mod, :dsLookup, [2, prepended]) == {:just, apply(mod, :initLabel, [2])}

    removed =
      apply(mod, :dsRemoveKeys, [
        {:cons, {:kv, 2, apply(mod, :initLabel, [2])}, nil},
        prepended
      ])

    assert apply(mod, :dsLookup, [2, removed]) == :nothing
    assert apply(mod, :dsBound, [removed]) == :bInf

    assert dists(mod, :sparsePath, 0, 0..5) == [
             {:just, 0},
             {:just, 2},
             {:just, 5},
             {:just, 5},
             :nothing,
             :nothing
           ]

    assert dists(mod, :denseQuad, 0, 0..3) == [
             {:just, 0},
             {:just, 4},
             {:just, 1},
             {:just, 4}
           ]

    assert dists(mod, :zeroWeight, 0, [0, 1, 2, 3, 4, 5, 6, 7]) == [
             {:just, 0},
             {:just, 0},
             {:just, 0},
             {:just, 4},
             {:just, 4},
             :nothing,
             :nothing,
             :nothing
           ]

    assert apply(mod, :distOf, [7, apply(mod, :dijkstra, [nil, 7])]) == {:just, 0}
    assert apply(mod, :distOf, [0, apply(mod, :dijkstra, [nil, 7])]) == :nothing

    sample = apply(mod, :sampleGraph, [])
    sample_ds = apply(mod, :dijkstra, [sample, 0])
    assert apply(mod, :distOf, [3, sample_ds]) == {:just, 4}
    assert apply(mod, :distOf, [5, sample_ds]) == :nothing
  end

  test "closed run equations of the partial-sorting structure are ExUnit tests" do
    assert {:ok, %{source: src, tests: n, skips: skips}} =
             Muro.emit_exunit("examples/bmssp.muro", Muro.BmsspEqTest)

    assert n == 9

    for name <- [
          "ds-init-empty-eq",
          "ds-init-bound-eq",
          "ds-init-cap-eq",
          "ds-insert-lookup-eq",
          "ds-insert-keeps-other-eq",
          "ds-insert-decrease-eq",
          "ds-insert-ignores-worse-eq",
          "ds-insert-size-eq",
          "ds-pull-min-eq"
        ] do
      assert src =~ name, name
    end

    assert Enum.any?(skips, fn skip ->
             skip.name == "ds-pull-len-eq" and skip.reason =~ "erased binder of length"
           end)

    for name <- [
          "sparse-opt-0",
          "dense-opt-2",
          "zero-opt-1",
          "sample-opt-5-unreach",
          "empty-opt-src"
        ] do
      assert Enum.any?(skips, &(&1.name == name and &1.reason =~ "not a run definition")), name
    end
  end

  test "a consumer cites the source label and the Dijkstra agreement" do
    dir = tmp()
    File.cp!("examples/dijkstra.muro", Path.join(dir, "dijkstra.muro"))
    File.cp!("examples/bmssp.muro", Path.join(dir, "bmssp.muro"))
    path = Path.join(dir, "bmssp_client.muro")

    File.write!(path, """
    import "bmssp.muro"

    def use-src : evidence Π (+g : List Edge) → Π (+s : Nat) → {optDist g s s ≡ just 0 : Maybe Nat} :=
      optDist-src

    def use-agree : evidence Π (+g : List Edge) → Π (+s : Nat) → Π (+v : Nat) →
                             {optDist g s v ≡ distOf v (dijkstra g s) : Maybe Nat} :=
      optDist-agrees-dijkstra

    def use-sparse-1 : evidence {optDist sparsePath 0 1 ≡ just 2 : Maybe Nat} :=
      sparse-opt-1
    """)

    assert Muro.check_file(path) == :ok
  end

  test "refusal cases: a false distance and a run that reaches evidence" do
    dir = tmp()
    File.cp!("examples/dijkstra.muro", Path.join(dir, "dijkstra.muro"))
    File.cp!("examples/bmssp.muro", Path.join(dir, "bmssp.muro"))

    bad_dist = Path.join(dir, "bad_dist.muro")

    File.write!(bad_dist, """
    import "bmssp.muro"

    def wrong-sparse : evidence {optDist sparsePath 0 1 ≡ just 9 : Maybe Nat} := refl
    """)

    assert {:error, msg} = Muro.check_file(bad_dist)
    assert msg =~ "wrong-sparse"

    bad_unreach = Path.join(dir, "bad_unreach.muro")

    File.write!(bad_unreach, """
    import "bmssp.muro"

    def wrong-unreach : evidence {optDist sparsePath 0 4 ≡ just 0 : Maybe Nat} := refl
    """)

    assert {:error, msg} = Muro.check_file(bad_unreach)
    assert msg =~ "wrong-unreach"

    bad_wall = Path.join(dir, "bad_wall.muro")

    File.write!(bad_wall, """
    import "bmssp.muro"

    def leak : run Π (+g : List Edge) → Π (+s : Nat) → {optDist g s s ≡ just 0 : Maybe Nat} :=
      optDist-src
    """)

    assert {:error, msg} = Muro.check_file(bad_wall)
    assert msg =~ "leak"
    assert msg =~ "no promotion"
  end

  defp dists(mod, graph, src, nodes) do
    g = apply(mod, graph, [])
    table = apply(mod, :dijkstra, [g, src])
    Enum.map(nodes, &apply(mod, :distOf, [&1, table]))
  end

  defp type_head({:pi, _, _, _, body}), do: type_head(body)
  defp type_head({:app, fun, _}), do: type_head(fun)
  defp type_head({:var, name}), do: name
  defp type_head(:empty), do: :empty
  defp type_head({:idt, _, _, _}), do: :idt

  defp tmp do
    dir = Path.join(System.tmp_dir!(), "muro_bmssp_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
