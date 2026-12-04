defmodule Muro.EmitLeanTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 600_000

  # Resolved when this file is compiled. The Lean runs are skipped when
  # `lean` is not on PATH, including in CI. The text checks always run.
  @lean System.find_executable("lean")
  @lean_skip if(@lean, do: false, else: "lean is not available")

  @utf8 Path.expand("fixtures/lean/utf8.muro", __DIR__)

  alias Muro.Emit.Lean

  defp write_book!(name, text) do
    dir = Path.join(System.tmp_dir!(), "muro-lean-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, name)
    File.write!(path, text)
    path
  end

  defp render!(path, opts \\ []) do
    {:ok, book} = Muro.Load.file(path)
    {:ok, src} = Lean.render(book, path, opts)
    src
  end

  defp funs!(path) do
    {:ok, book} = Muro.Load.file(path)
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, funs} = Muro.IR.elaborate(book, closures: true)
    funs
  end

  # `System.cmd/3` needs a binary. `@lean` is `nil` when `lean` is not on
  # PATH, so pass `"lean"` then. Those tests are skipped; without this
  # Elixir 1.20 warns `System.cmd(nil, …)` and `--warnings-as-errors`
  # aborts a green run, as CI does.
  defp lean!(src) do
    dir = Path.join(System.tmp_dir!(), "muro-lean-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    file = Path.join(dir, "Book.lean")
    File.write!(file, src)
    {out, code} = System.cmd(@lean || "lean", [file], stderr_to_stdout: true)
    File.rm_rf!(dir)
    {out, code}
  end

  # A `#guard` per row: the Lean call equals the evaluator's value.
  defp guards(path, rows) do
    funs = funs!(path)

    Enum.map_join(rows, "\n", fn {call, name, args} ->
      {:ok, value} = Muro.IR.Eval.call(funs, name, args)
      "#guard (#{call}) == (#{lit(value)})"
    end)
  end

  defp lit({:nat, n}), do: Integer.to_string(n)
  defp lit(true), do: "true"
  defp lit(false), do: "false"
  defp lit(:tt), do: "()"
  defp lit({:word, k, n}), do: Lean.Pure.word_lit(k, n)
  defp lit(:none), do: "none"
  defp lit({:some, v}), do: "some (#{lit(v)})"
  defp lit({:str, s}), do: Lean.Name.string_lit(s)
  defp lit({:bytes, b}), do: "muroBytes [#{Enum.join(:binary.bin_to_list(b), ", ")}]"
  defp lit({:pair, a, b}), do: "(#{lit(a)}, #{lit(b)})"

  defp lit({:con, d, c, fields}),
    do: Enum.join(["#{d}.#{c}" | Enum.map(fields, &"(#{lit(&1)})")], " ")

  defp with_guards(src, guards) do
    [_, close] = Regex.run(~r/\n(end [A-Za-z.]+\n)\z/, src)
    String.replace_suffix(src, close, guards <> "\n\n" <> close)
  end

  test "data, runs, and evidence theorems have a fixed shape" do
    src = render!("examples/tree.muro")
    assert src == render!("examples/tree.muro")
    assert src =~ "namespace Tree\n"
    assert src =~ "inductive Tree : Type where\n  | leaf : Tree\n  | node : Tree → Tree → Tree\n"
    assert src =~ "deriving Repr, BEq, DecidableEq, Inhabited"
    assert src =~ "def size (t : Tree) : Nat :="

    assert src =~
             "theorem «size-t2» : size (Tree.node Tree.leaf (Tree.node Tree.leaf Tree.leaf)) = 2 := rfl"

    assert String.ends_with?(src, "end Tree\n")
    refute src =~ ~r/\b(sorry|partial|unsafe)\b/
  end

  test "--namespace sets the namespace and a bad one is refused" do
    assert render!("examples/tree.muro", namespace: "My.Book") =~ "namespace My.Book\n"
    {:ok, book} = Muro.Load.file("examples/tree.muro")

    assert {:error, "lean: namespace" <> _} =
             Lean.render(book, "examples/tree.muro", namespace: "a-b")

    assert {:error, "lean: namespace" <> _} =
             Lean.render(book, "examples/tree.muro", namespace: "def")
  end

  test "names that are not Lean identifiers keep their spelling" do
    assert Lean.Name.ident("size-t2") == "«size-t2»"
    assert Lean.Name.ident("match") == "«match»"
    assert Lean.Name.ident("x'") == "x'"
  end

  test "a stream and an opaque run are refused by name" do
    {:ok, book} = Muro.Load.file("examples/zeros.muro")
    assert {:error, "lean: stream in zeros"} = Lean.render(book, "examples/zeros.muro")
    {:ok, book} = Muro.Load.file("examples/maybe.muro")
    assert {:error, "lean: opaque in fromMaybe"} = Lean.render(book, "examples/maybe.muro")
  end

  test "a temporal declaration or a family with nothing to drive is refused" do
    {:ok, book} = Muro.Load.file("examples/tree.muro")
    temporal = book ++ [%{kind: :temporal, name: "always-ok"}]

    assert {:error, "lean: temporal always-ok is not emitted"} =
             Lean.render(temporal, "examples/tree.muro")

    family = book ++ [%{kind: :family, name: "box"}]

    assert {:error, "lean: family box is not emitted"} =
             Lean.render(family, "examples/tree.muro")
  end

  test "the CLI writes <stem>.lean and refuses --namespace elsewhere" do
    dir = Path.join(System.tmp_dir!(), "muro-lean-cli-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    path = Path.join(dir, "tree.muro")
    File.cp!("examples/tree.muro", path)
    assert {:ok, out, _} = Muro.CLI.Emit.run([path, "--backend", "lean", "--namespace", "T"])
    assert out =~ "tree.lean"
    assert File.read!(Path.join(dir, "tree.lean")) =~ "namespace T\n"

    assert {:raise, _, "--namespace is only valid with --backend lean"} =
             Muro.CLI.Emit.run([path, "--namespace", "T"])

    File.rm_rf!(dir)
  end

  test "an evidence name that clashes with Repr is claimed" do
    src = clash_repr_src()
    assert src =~ "theorem Repr_2 :"
    refute src =~ "theorem Repr :"
  end

  test "a run that clashes with a constructor is claimed" do
    src = clash_ctor_src()
    assert src =~ "| leaf : Tree"
    assert src =~ "def leaf_2 : Tree :="
    refute src =~ "def leaf : Tree :="
  end

  test "a run that clashes with Repr is claimed" do
    src = clash_core_src()
    assert src =~ "def Repr_2 : Nat :="
    refute src =~ "def Repr : Nat :="
  end

  test "a run that clashes with muroBLen is claimed" do
    src = clash_helper_src()
    assert src =~ "def muroBLen_2 : Nat :="
    refute src =~ "def muroBLen : Nat :="
  end

  test "every bare ident in an emitted Lean book is reserved or defined" do
    {ok, skipped, paths} =
      Enum.reduce(lean_books(), {0, 0, []}, fn path, {ok, skipped, paths} ->
        case render_ok(path) do
          {:ok, src} ->
            assert_closed(src, path)
            {ok + 1, skipped, [path | paths]}

          {:error, _} ->
            {ok, skipped + 1, paths}
        end
      end)

    assert ok > 0
    # Streams and other refusals are skipped. Sessions, monitors, and
    # families emit on this backend, so those books must be scanned.
    assert skipped > 0

    for path <- [
          "examples/ping.muro",
          "examples/meet.muro",
          "examples/release-plan.muro",
          "examples/two-phase-commit.muro",
          "examples/release-rollout.muro",
          "examples/keyed-release.muro"
        ] do
      assert path in paths, "#{path} was not scanned"
    end
  end

  test "the reserved set does not swallow binder names" do
    locals = ~w(n x y z w a b s o l c acc step rest xs off len i)
    taken = Enum.filter(locals, &MapSet.member?(Lean.Pure.reserved(), &1))
    assert taken == []
    assert MapSet.member?(Lean.Pure.reserved(), "rfl")
    assert MapSet.member?(Lean.Pure.reserved(), "min")
    assert MapSet.member?(Lean.Pure.reserved(), "linter")
    # Session, choreography, and family wrappers use bare `not`.
    assert MapSet.member?(Lean.Pure.reserved(), "not")
    refute MapSet.member?(Lean.Pure.reserved(), "True")
    refute MapSet.member?(Lean.Pure.reserved(), "False")

    source = Lean.Idents.emitter_source()
    bound = MapSet.new(Lean.Idents.bound(source))

    # Binders that interpolation or destructuring used to miss.
    for name <- ~w(p2 more kindIds sessionDone outcome shared _st _id) do
      assert MapSet.member?(bound, name), name
      refute MapSet.member?(Lean.Pure.reserved(), name), name
    end

    # Class-wide: a name the emitter itself binds, and that is not a
    # Lean core or runtime name, must not be reserved.
    env = MapSet.new(Lean.Name.core() ++ Lean.Runtime.names() ++ Lean.Name.keywords())

    leaked =
      bound
      |> Enum.reject(&MapSet.member?(env, &1))
      |> Enum.filter(&MapSet.member?(Lean.Pure.reserved(), &1))
      |> Enum.sort()

    assert leaked == []
  end

  test "a destructuring let and an anonymous def still bind" do
    pair = "let (p2, rest) := muroFamFoldGo p gs"
    assert "p2" in Lean.Idents.bound(pair)
    assert "rest" in Lean.Idents.bound(pair)

    more = "let (st1, more) := muroFamOpenReady st1 rules.length"
    assert "st1" in Lean.Idents.bound(more)
    assert "more" in Lean.Idents.bound(more)

    ids = "let (kindIds, ids) := xs"
    assert "kindIds" in Lean.Idents.bound(ids)
    assert "ids" in Lean.Idents.bound(ids)

    rec = "let rec put : List (String × State) → List (String × State)"
    assert "put" in Lean.Idents.bound(rec)

    angle = "let ⟨x, y⟩ := v"
    assert "x" in Lean.Idents.bound(angle)
    assert "y" in Lean.Idents.bound(angle)

    anon_def =
      "def  (_st : muroFamState) (_id : Int) : Except muroFamErr muroFamState :=\n  .error (.unmarked .revert)"

    assert "_st" in Lean.Idents.bound(anon_def)
    assert "_id" in Lean.Idents.bound(anon_def)

    finish =
      "def  (st : muroFamState) (id : Int) (sessionDone : Bool) (outcome : muroFamOutcome) : Except muroFamErr muroFamState := st"

    assert "sessionDone" in Lean.Idents.bound(finish)
    assert "outcome" in Lean.Idents.bound(finish)

    struct = """
    structure  where
      shared : PlanState
      keys : List (String × PlanState)
    """

    assert "shared" in Lean.Idents.bound(struct)
    assert "keys" in Lean.Idents.bound(struct)

    # An interpolated `namespace` name must not swallow the next
    # `structure` as the namespace identifier.
    ns_src = """
    namespace  
    structure  where
      shared : PlanState
      keys : List (String × PlanState)
    """

    assert "shared" in Lean.Idents.bound(ns_src)
    assert "keys" in Lean.Idents.bound(ns_src)
    refute "structure" in Lean.Idents.bound(ns_src)
  end

  test "a run named rfl, not, or min is claimed" do
    for name <- ~w(rfl not min) do
      src = clash_run_src(name)
      assert src =~ "def #{name}_2 : Nat :=", name
      refute src =~ "def #{name} : Nat :=", name
    end
  end

  test "a new lean* file retriggers the reserved-set compile" do
    refute Lean.Idents.__mix_recompile__?()
    path = Path.join(File.cwd!(), "lib/muro/emit/lean_recompile_probe.lean")

    try do
      File.write!(path, "example : Nat := uniqueProbeIdent")
      assert Lean.Idents.__mix_recompile__?()
    after
      File.rm(path)
    end

    refute Lean.Idents.__mix_recompile__?()
  end

  test "a long bar or a pipe is not a pattern bar" do
    or_else = "def f (x y : Nat) : Nat := x ||| min y 0"
    assert "min" in Lean.Idents.external(or_else)
    refute "min" in Lean.Idents.bound(or_else)

    pipe = "def f (x : Nat) : Nat := f <| g"
    assert "g" in Lean.Idents.external(pipe)
    refute "g" in Lean.Idents.bound(pipe)

    fwd = "def f (x : Nat) : Nat := g |> f"
    assert "g" in Lean.Idents.external(fwd)
    refute "g" in Lean.Idents.bound(fwd)
  end

  test "a type arrow does not bind the types it joins" do
    for arrow <- ["→", "->", "↦"] do
      src = "| some_2 : Nat #{arrow} Wrap"
      refute "Nat" in Lean.Idents.bound(src), arrow
      refute "Wrap" in Lean.Idents.bound(src), arrow
    end

    assert "x" in Lean.Idents.bound("fun x → Nat")
    refute "Nat" in Lean.Idents.bound("fun x → Nat")
    assert "n" in Lean.Idents.bound("| suc n => n")

    # Binders in a typed telescope are still bound; the types are not.
    tele = "| msg (fr to : PlanRole) (lab : PlanMsg)"

    for name <- ~w(fr to lab) do
      assert name in Lean.Idents.bound(tele), name
    end

    refute "PlanRole" in Lean.Idents.bound(tele)
    refute "PlanMsg" in Lean.Idents.bound(tele)

    # List cons is `::`, not a type `:`.
    cons = "| _ :: rest => rest"
    assert "rest" in Lean.Idents.bound(cons)
    refute "Nat" in Lean.Idents.bound(cons)
  end

  test "a dotted path is not a binder" do
    src = "| Tree.node l r => l"
    assert "l" in Lean.Idents.bound(src)
    assert "r" in Lean.Idents.bound(src)
    refute "Tree" in Lean.Idents.bound(src)
    refute "node" in Lean.Idents.bound(src)

    src = "| s, (.msg Role.a Role.b Msg.m) => s"
    assert "s" in Lean.Idents.bound(src)
    refute "Role" in Lean.Idents.bound(src)
    refute "Msg" in Lean.Idents.bound(src)

    # A misspelled prefix is bare and not bound, so closedness reports it.
    typo = "| Trea.node l r => l"
    refute "Trea" in Lean.Idents.bound(typo)
    assert "Trea" in Lean.Idents.bare(typo)

    allowed =
      Lean.Pure.reserved()
      |> MapSet.union(MapSet.new(Lean.Idents.bound(typo)))
      |> MapSet.union(MapSet.new(Lean.Name.keywords()))

    stray = Enum.reject(Lean.Idents.bare(typo), &MapSet.member?(allowed, &1))
    assert "Trea" in stray
  end

  test "a constructor named some, true, or muroBLen is claimed" do
    src = ctor_reserved_src("Wrap", "some")
    assert src =~ "| some_2 :"
    assert src =~ "Wrap.some_2"
    refute src =~ "| some :"

    src = ctor_reserved_src("Flag", "true")
    assert src =~ "| true_2 :"
    assert src =~ "Flag.true_2"
    refute src =~ "| true :"

    src = ctor_reserved_src("Box", "muroBLen")
    assert src =~ "| muroBLen_2 :"
    assert src =~ "Box.muroBLen_2"
    refute src =~ "| muroBLen :"
  end

  test "two inductives may share a constructor short name" do
    tree = %{name: "Tree", ctors: [%{name: "leaf"}, %{name: "node"}]}
    bush = %{name: "Bush", ctors: [%{name: "leaf"}, %{name: "node"}]}
    ctors = Lean.Pure.claimed_ctors([tree, bush])
    assert Lean.Name.raw(ctors[{"Tree", "leaf"}]) == "leaf"
    assert Lean.Name.raw(ctors[{"Bush", "leaf"}]) == "leaf"
    assert Lean.Name.raw(ctors[{"Tree", "node"}]) == "node"
    assert Lean.Name.raw(ctors[{"Bush", "node"}]) == "node"

    wrap = %{name: "Wrap", ctors: [%{name: "some"}]}
    other = %{name: "Other", ctors: [%{name: "some"}]}
    ctors = Lean.Pure.claimed_ctors([wrap, other])
    assert Lean.Name.raw(ctors[{"Wrap", "some"}]) == "some_2"
    assert Lean.Name.raw(ctors[{"Other", "some"}]) == "some_2"
  end

  test "a family-only book is refused as lean: family" do
    book = [%{kind: :family, name: "slots"}]
    assert {:error, "lean: family slots" <> _} = Lean.render(book, "slots.muro")
  end

  test "a shadowed size binder and a size_l binder stay distinct" do
    src = shadow_src()
    assert src =~ "def add (size_l : Nat) (size_l_l : Nat) : Nat :="
    refute src =~ "def add (size_l : Nat) (size_l : Nat)"
  end

  # Muro itself refuses a source file where a run and a constructor share
  # a name, so this book is loaded as `leaf0` and the run is renamed
  # before emit. The Lean image is what a colliding run would write.
  defp clash_ctor_src do
    path =
      write_book!("ctor.muro", """
      data Tree : Type where
        leaf : Tree
        node : Tree → Tree → Tree

      def leaf0 : run Tree := leaf
      """)

    {:ok, book} = Muro.Load.file(path)

    book =
      Enum.map(book, fn
        %{name: "leaf0"} = d -> %{d | name: "leaf"}
        d -> d
      end)

    emit_image!(book, path)
  end

  defp emit_image!(book, path) do
    emit = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, image} = Lean.Pure.compile(emit, MapSet.new())
    ns = Lean.Name.camel(Path.basename(path, ".muro"))
    text = Enum.join(Enum.reject([image.data, image.runs], &(&1 == "")), "\n")
    helpers = Lean.Runtime.source(text)
    version = Application.spec(:muro, :vsn) |> to_string()

    Enum.join(
      [
        "-- Generated by muro #{version}. Do not edit.\n",
        "set_option linter.unusedVariables false\n",
        "namespace #{ns}\n",
        helpers,
        text,
        "end #{ns}\n"
      ],
      "\n"
    )
  end

  defp clash_core_src do
    path =
      write_book!("core.muro", """
      def Repr : run Nat := 0
      """)

    render!(path)
  end

  defp clash_helper_src do
    path =
      write_book!("helper.muro", """
      def muroBLen : run Nat := 0
      """)

    render!(path)
  end

  defp clash_run_src(name) do
    path =
      write_book!("#{name}.muro", """
      def #{name} : run Nat := 0
      """)

    render!(path)
  end

  defp clash_repr_src do
    path =
      write_book!("repr.muro", """
      data Box : Type where
        wrap : Nat → Box

      def wrap0 : run Box := wrap 0

      def Repr : evidence {wrap0 ≡ wrap 0 : Box} := refl
      """)

    render!(path)
  end

  defp lean_books do
    ["examples/**/*.muro", "test/fixtures/**/*.muro"]
    |> Enum.flat_map(&Path.wildcard/1)
    |> Enum.sort()
  end

  defp render_ok(path) do
    with {:ok, book} <- Muro.Load.file(path) do
      Lean.render(book, path)
    end
  end

  defp assert_closed(src, path) do
    allowed =
      Lean.Pure.reserved()
      |> MapSet.union(MapSet.new(Lean.Idents.bound(src)))
      |> MapSet.union(MapSet.new(Lean.Name.keywords()))

    stray = Enum.reject(Lean.Idents.bare(src), &MapSet.member?(allowed, &1))
    assert stray == [], "#{path}: unreserved bare identifiers: #{inspect(stray)}"
  end

  defp ctor_reserved_src(tname, cname) do
    path =
      write_book!("ctor-#{cname}.muro", """
      data #{tname} : Type where
        #{cname} : Nat → #{tname}

      def mk : run #{tname} := #{cname} 0
      """)

    render!(path)
  end

  defp shadow_src do
    path =
      write_book!("shadow.muro", """
      def size : run Π (n : Nat) → Nat :=
        λ (n : Nat) → n

      def add : run Π (size : Nat) → Π (size_l : Nat) → Nat :=
        λ (size : Nat) → λ (size_l : Nat) → plus size size_l

      def add-ok : evidence {add 0 (suc 0) ≡ suc 0 : Nat} := refl
      """)

    render!(path)
  end

  describe "lean" do
    @describetag skip: @lean_skip

    test "an evidence name that clashes with Repr type-checks in Lean" do
      assert {"", 0} == lean!(clash_repr_src())
    end

    test "a run that clashes with a constructor type-checks in Lean" do
      assert {"", 0} == lean!(clash_ctor_src())
    end

    test "a run that clashes with Repr type-checks in Lean" do
      assert {"", 0} == lean!(clash_core_src())
    end

    test "a run that clashes with muroBLen type-checks in Lean" do
      assert {"", 0} == lean!(clash_helper_src())
    end

    test "a run named rfl, not, or min type-checks in Lean" do
      for name <- ~w(rfl not min) do
        assert {"", 0} == lean!(clash_run_src(name)), name
      end
    end

    test "a constructor named some, true, or muroBLen type-checks in Lean" do
      assert {"", 0} == lean!(ctor_reserved_src("Wrap", "some"))
      assert {"", 0} == lean!(ctor_reserved_src("Flag", "true"))
      assert {"", 0} == lean!(ctor_reserved_src("Box", "muroBLen"))
    end

    test "a shadowed size binder and a size_l binder type-check in Lean" do
      assert {"", 0} == lean!(shadow_src())
    end

    test "examples type-check and agree with the evaluator" do
      leaf = {:con, "Tree", "leaf", []}
      node = {:con, "Tree", "node", [leaf, {:con, "Tree", "node", [leaf, leaf]}]}

      cases = [
        {"examples/tree.muro",
         [
           {"size (Tree.node Tree.leaf (Tree.node Tree.leaf (Tree.node Tree.leaf Tree.leaf)))",
            "size", [{:con, "Tree", "node", [leaf, node]}]},
           {"plus 2 3", "plus", [{:nat, 2}, {:nat, 3}]}
         ]},
        {"examples/half_ok.muro",
         [
           {"half 0", "half", [{:nat, 0}]},
           {"half 7", "half", [{:nat, 7}]},
           {"half 10", "half", [{:nat, 10}]}
         ]},
        {"examples/either_run.muro",
         [
           {"fromLeft (Either.left 3)", "fromLeft", [{:con, "Either", "left", [{:nat, 3}]}]},
           {"fromLeft (Either.right ())", "fromLeft", [{:con, "Either", "right", [:tt]}]}
         ]},
        {"examples/pair.muro",
         [
           {"addPair (1, 2)", "addPair", [{:pair, {:nat, 1}, {:nat, 2}}]},
           {"swap (1, 2)", "swap", [{:pair, {:nat, 1}, {:nat, 2}}]}
         ]},
        {"examples/fnv_slice.muro",
         [{"hash (muroBytes [104, 105])", "hash", [{:bytes, "hi"}]}, {"hashA", "hashA", []}]},
        {"examples/word_match.muro",
         [
           {"unwrap (some 9)", "unwrap", [{:some, {:word, :u64, 9}}]},
           {"unwrap none", "unwrap", [:none]},
           {"headByte (muroBytes [97, 98])", "headByte", [{:bytes, "ab"}]},
           {"headByte (muroBytes [])", "headByte", [{:bytes, ""}]},
           {"eqBytes (muroBytes [97]) (muroBytes [98])", "eqBytes",
            [{:bytes, "a"}, {:bytes, "b"}]}
         ]}
      ]

      for {path, rows} <- cases do
        src = with_guards(render!(path), guards(path, rows))
        assert {"", 0} == lean!(src), path
      end
    end

    test "every word operation agrees with Muro.Word" do
      path = "examples/word_kind.muro"
      assert {"", 0} == lean!(render!(path)), path
    end

    test "a muro-http book type-checks with its evidence" do
      src = render!(@utf8)
      assert src =~ "theorem "
      assert {"", 0} == lean!(src)
    end
  end
end
