defmodule Muro.EmitNatTest do
  use ExUnit.Case, async: true

  alias Muro.{Emit, Parser, Prelude}

  # The library runs whose Elixir body is the integer operation, with the
  # book that defines each one.
  @prims [
    {"pred", :prelude},
    {"plus", :prelude},
    {"max", "le.muro"},
    {"min", "le.muro"},
    {"minus", "le.muro"},
    {"compare", "ord.muro"},
    {"times", :arith},
    {"quot", :arith},
    {"rem", :arith}
  ]

  # `times`, `quot`, and `rem` from word.muro, exported so the test can
  # call them. The whole word book is not compiled here: `wlink` requires
  # the binding to be named `times`, and the renamed copy would fail.
  @arith """
  def times : run Π (+n : Nat) → Π (m : Nat) → Nat :=
    λ (+n : Nat) → λ (m : Nat) →
      match m motive (λ _ → Nat)
        | 0 => 0
        | suc mp => plus n (times n mp)
  def quotGo : run Π (k : Nat) → Π (+m : Nat) → Π (n : Nat) → Π (j : Nat) → Nat :=
    λ (k : Nat) → λ (+m : Nat) → λ (n : Nat) → λ (j : Nat) →
      match n motive (λ _ → Nat)
        | 0 => k
        | suc n1 =>
            (match j motive (λ _ → Nat)
              | 0 => quotGo (suc k) m n1 m
              | suc j1 => quotGo k m n1 j1)
  def remGo : run Π (k : Nat) → Π (+m : Nat) → Π (n : Nat) → Π (j : Nat) → Nat :=
    λ (k : Nat) → λ (+m : Nat) → λ (n : Nat) → λ (j : Nat) →
      match n motive (λ _ → Nat)
        | 0 => k
        | suc n1 =>
            (match j motive (λ _ → Nat)
              | 0 => remGo 0 m n1 m
              | suc j1 => remGo (suc k) m n1 j1)
  def quot : run Π (n : Nat) → Π (+d : Nat) → Nat :=
    λ (n : Nat) → λ (+d : Nat) →
      match d motive (λ _ → Nat)
        | 0 => 0
        | suc d1 => quotGo 0 d1 n d1
  def rem : run Π (n : Nat) → Π (+d : Nat) → Nat :=
    λ (n : Nat) → λ (+d : Nat) →
      match d motive (λ _ → Nat)
        | 0 => 0
        | suc d1 => remGo 0 d1 n d1
  """

  test "a Nat is a host integer: numerals, suc, and a match on zero and suc" do
    mod =
      compile!("""
      def three : run Nat := suc (suc (suc 0))
      def half : run Π (n : Nat) → Nat :=
        λ (n : Nat) →
          match n motive (λ _ → Nat)
            | 0 => 0
            | suc m =>
                (match m motive (λ _ → Nat)
                  | 0 => 0
                  | suc k => suc (half k))
      """)

    assert mod.three() == 3
    assert mod.half(9) == 4
    assert mod.half(2_000_001) == 1_000_000
  end

  test "a match on the result of a match on zero and suc compiles" do
    mod =
      compile!("""
      import "std:maybe.muro"
      def pick : run Π (n : Nat) → Π (m : Nat) → Nat :=
        λ (n : Nat) → λ (m : Nat) →
          match (match n motive (λ _ → Nat) | 0 => 0 | suc p => p) motive (λ _ → Nat)
            | 0 => m
            | suc q => q
      def before : run Π (n : Nat) → Nat :=
        λ (n : Nat) →
          match (match n motive (λ _ → Maybe Nat) | 0 => nothing | suc p => just p)
            motive (λ _ → Nat)
            | nothing => 9
            | just p => p
      def isZero : run Π (n : Nat) → Nat :=
        λ (n : Nat) →
          match (match n motive (λ _ → WBool) | 0 => wtrue | suc p => wfalse)
            motive (λ _ → Nat)
            | wtrue => 1
            | wfalse => 0
      def tagZero : run Π (n : Nat) → Nat :=
        λ (n : Nat) →
          match (match n motive (λ _ → Atom) | 0 => :z | suc p => :s)
            motive (λ _ → Nat)
            | :z => 10
            | :s => 20
      def optPred : run Π (n : Nat) → Nat :=
        λ (n : Nat) →
          match (match n motive (λ _ → Opt Nat) | 0 => wnone | suc p => wsome p)
            motive (λ _ → Nat)
            | wsome p => p
            | wnone => 9
      """)

    assert Enum.map(0..4, &mod.pick(&1, 7)) == [7, 7, 0, 1, 2]
    assert Enum.map(0..3, &mod.before/1) == [9, 0, 1, 2]
    assert Enum.map(0..2, &mod.isZero/1) == [1, 0, 0]
    assert Enum.map(0..2, &mod.tagZero/1) == [10, 20, 20]
    assert Enum.map(0..3, &mod.optPred/1) == [9, 0, 1, 2]
  end

  # A host that passes something other than a Nat gets an error, not a
  # predecessor that keeps going down.
  test "a match on zero and suc refuses a negative integer and a float" do
    mod =
      compile!("""
      def half : run Π (n : Nat) → Nat :=
        λ (n : Nat) →
          match n motive (λ _ → Nat)
            | 0 => 0
            | suc m =>
                (match m motive (λ _ → Nat)
                  | 0 => 0
                  | suc k => suc (half k))
      def isZero : run Π (n : Nat) → Nat :=
        λ (n : Nat) →
          match n motive (λ _ → Nat)
            | 0 => suc 0
            | suc m => 0
      """)

    assert_raise CaseClauseError, fn -> mod.half(-1) end
    assert_raise CaseClauseError, fn -> mod.half(1.5) end
    assert_raise CaseClauseError, fn -> mod.half({:suc, 0}) end
    assert_raise CaseClauseError, fn -> mod.isZero(-3) end
    assert mod.isZero(7) == 0
  end

  test "library Nat runs are the integer operation at any size" do
    mod =
      compile!("""
      import "std:ord.muro"
      def overage : run Π (used : Nat) → Π (+ cost : Nat) → Π (limit : Nat) → Nat :=
        λ (used : Nat) → λ (+ cost : Nat) → λ (limit : Nat) →
          min cost (minus (plus used cost) limit)
      """)

    big = 10_000_000_000
    assert mod.overage(big, 3, big) == 3
    assert mod.overage(big - 2, 3, big) == 1
    assert mod.overage(5, 3, big) == 0
    assert mod.compare(big, big + 1) == :lt
    assert mod.max(big, 0) == big
  end

  # The replacement is trusted; agda/Muro/NatPrim.agda is the proof. This is
  # the regression test: each operation is compared with its own recursion,
  # emitted under another name so the replacement does not apply, on every
  # argument up to 40 and on seeded pairs up to 50_000.
  for {name, src} <- @prims do
    @name name
    @src src

    test "#{name} agrees with the recursion it replaces" do
      fast = compile!(library_source(@src))
      slow = compile!(renamed(library_source(@src), @name))
      fun = String.to_atom(Emit.elixir_base(@name))
      ref = String.to_atom(Emit.elixir_base(@name <> "-ref"))

      arity = arity(slow, ref)

      for args <- args(arity) do
        assert apply(fast, fun, args) == apply(slow, ref, args), "#{@name}#{inspect(args)}"
      end

      for bad <- [-1, 1.5, {:suc, 0}] do
        args = List.duplicate(bad, arity)
        assert_raise FunctionClauseError, fn -> apply(fast, fun, args) end
      end

      assert source!(library_source(@src)) =~
               ~r/def(p)? #{Regex.escape(to_string(fun))}\(x0(, x1)?\) when [^\n]* do\n    [^\n]*(Kernel|\+|\*|cond|div\(|rem\()/
    end
  end

  test "a definition that only shares a library name keeps its own body" do
    source =
      source!("""
      def plus : run Π (n : Nat) → Π (m : Nat) → Nat :=
        λ (n : Nat) → λ (m : Nat) → n
      """)

    refute source =~ "x0 + x1"

    assert compile!(
             "def plus : run Π (n : Nat) → Π (m : Nat) → Nat :=\n  λ (n : Nat) → λ (m : Nat) → n\n"
           ).plus(2, 5) == 2
  end

  test "a mutant of a library body keeps the emitted recursion" do
    {:ok, std} = Muro.Std.source("le.muro")
    mutant = String.replace(std, "| suc q => suc (min p q))", "| suc q => min p q)")
    refute mutant == std

    source = source!(mutant)
    refute source =~ "Kernel.min(x0, x1)"
    assert source =~ "Kernel.max(x0, x1)"
  end

  test "the bundled library Nat definitions match their NatPrim pins" do
    assert Muro.Emit.NatPrim.verify_pins!() == :ok
    lib = Muro.Emit.NatPrim.library_defs()

    assert Enum.sort(Map.keys(lib)) ==
             Enum.sort(~w(pred plus max min minus compare times quot rem))
  end

  # A change to the type or the body of a pinned definition must fail
  # loudly and point at the Agda transcription. The bundled files are
  # not edited: the test supplies a drifted copy to `verify_pins/1`.
  for name <- ~w(pred plus max min minus compare times quot rem) do
    @name name

    test "a changed type of #{name} fails the pin and points at NatPrim.agda" do
      assert_pin_drift(@name, fn {ty, body, src} -> {{:su, ty}, body, src} end)
    end

    test "a changed body of #{name} fails the pin and points at NatPrim.agda" do
      assert_pin_drift(@name, fn {ty, body, src} -> {ty, {:su, body}, src} end)
    end
  end

  defp assert_pin_drift(name, fun) do
    lib = Muro.Emit.NatPrim.library_defs()
    drifted = Map.update!(lib, name, fun)
    assert {:error, msg} = Muro.Emit.NatPrim.verify_pins(drifted)
    assert msg =~ name
    assert msg =~ "agda/Muro/NatPrim.agda"
    assert_raise ArgumentError, msg, fn -> Muro.Emit.NatPrim.verify_pins!(drifted) end
  end

  test "times emits its clauses when plus is not the pinned plus" do
    text = bad_plus() <> times_body()
    refute source!(text) =~ "x0 * x1"
    assert compile!(text).times(3, 4) == 0
    refute backend!(text, :js) =~ "return (n * m);"
    refute backend!(text, :rust) =~ "checked_mul"
  end

  test "quot emits its clauses when quotGo is not the pinned helper" do
    text = bad_quot()
    refute source!(text) =~ "div(x0, x1)"
    assert compile!(text).quot(10, 3) == 7
    refute js_host_div?(backend!(text, :js))
    refute backend!(text, :rust) =~ "== 0 { 0 } else"
  end

  test "rem emits its clauses when remGo is not the pinned helper" do
    text = bad_rem()
    refute source!(text) =~ "Kernel.rem(x0, x1)"
    assert compile!(text).rem(10, 3) == 7
    refute js_host_div?(backend!(text, :js))
    refute backend!(text, :rust) =~ "== 0 { 0 } else"
  end

  test "the standard times, quot, and rem still emit the host operation" do
    assert source!(times_body()) =~ "x0 * x1"
    assert compile!(times_body()).times(3, 4) == 12
    assert backend!(times_body(), :js) =~ "return (n * m);"
    assert backend!(times_body(), :rust) =~ "checked_mul"

    div = standard_div()
    assert source!(div) =~ "div(x0, x1)"
    assert source!(div) =~ "Kernel.rem(x0, x1)"
    mod = compile!(div)
    assert mod.quot(10, 3) == 3
    assert mod.rem(10, 3) == 1
    assert js_host_div?(backend!(div, :js))
    assert backend!(div, :rust) =~ "== 0 { 0 } else"
  end

  test "an imported times emits its clauses when the importer redefines plus" do
    dir = tmp!()
    File.write!(Path.join(dir, "times0.muro"), times_body())
    path = Path.join(dir, "use.muro")

    File.write!(path, """
    #{bad_plus()}
    import "times0.muro"
    """)

    assert Muro.check_file(path) == :ok
    mod = Module.concat(Muro, "EmitNatImp#{System.unique_integer([:positive])}")
    assert {:ok, src} = Muro.emit_file(path, mod)
    refute src =~ "x0 * x1"
    [{^mod, _}] = Code.compile_string(src)
    assert mod.times(3, 4) == 0
    refute backend_path!(path, :js) =~ "return (n * m);"
    refute backend_path!(path, :rust) =~ "checked_mul"
  end

  # The library's longest run chain is one hop: `times` calls `plus`,
  # and `quot` and `rem` call `quotGo` and `remGo`, which call only
  # themselves. This table is three definitions deep, so the shared
  # walker is tested past that hop. The checker does not read the table.
  test "a pinned run reaches a helper two steps down" do
    alias Muro.Emit.NatPrim

    leaf = %{name: "leaf", type: :nat, body: :ze}
    mid = %{name: "mid", type: :nat, body: {:def, "leaf"}}
    top = %{name: "top", mode: :run, type: :nat, body: {:def, "mid"}}

    pins = %{
      prims: %{"top" => {:nat, {:def, "mid"}, "x0 + x1"}},
      helpers: %{"mid" => {:nat, {:def, "leaf"}}, "leaf" => {:nat, :ze}},
      data: %{},
      ctors: %{}
    }

    assert NatPrim.op_db(top, [leaf, mid, top], pins) == {:ok, :plus}

    bad_leaf = %{leaf | body: {:su, :ze}}
    assert NatPrim.op_db(top, [bad_leaf, mid, top], pins) == :error

    cyc_mid = %{name: "mid", type: :nat, body: {:def, "top"}}
    cyc_top = %{name: "top", mode: :run, type: :nat, body: {:def, "mid"}}

    cyc = %{
      pins
      | prims: %{"top" => {:nat, {:def, "mid"}, "x0 + x1"}},
        helpers: %{"mid" => {:nat, {:def, "top"}}}
    }

    assert NatPrim.op_db(cyc_top, [cyc_mid, cyc_top], cyc) == {:ok, :plus}

    lonely = %{name: "top", mode: :run, type: :nat, body: {:def, "missing"}}

    lonely_pins = %{
      prims: %{"top" => {:nat, {:def, "missing"}, "x0 + x1"}},
      helpers: %{},
      data: %{},
      ctors: %{}
    }

    assert NatPrim.op_db(lonely, [lonely], lonely_pins) == :error

    dotted = %{name: "top", mode: :run, type: :nat, body: {:def, "Other.plus"}}

    dotted_pins = %{
      prims: %{"top" => {:nat, {:def, "Other.plus"}, "x0 + x1"}},
      helpers: %{"plus" => {:nat, :ze}},
      data: %{},
      ctors: %{}
    }

    assert NatPrim.op_db(dotted, [dotted, %{name: "plus", type: :nat, body: :ze}], dotted_pins) ==
             :error

    other = %{name: "Other.plus", type: :nat, body: :ze}

    found = %{dotted_pins | helpers: Map.put(dotted_pins.helpers, "Other.plus", {:nat, :ze})}

    assert NatPrim.op_db(dotted, [dotted, other], found) == {:ok, :plus}
  end

  test "compare stays pinned on the library Ordering and not on a shadowed one" do
    alias Muro.Emit.NatPrim
    {:ok, src} = Muro.Std.source("ord.muro")
    book = src |> parse!() |> Enum.reject(&(Map.get(&1, :kind) == :import))
    assert NatPrim.op_of("compare", book) == {:ok, :compare}

    {:ok, db} = Muro.Ast.book_to_db(book)
    decl = Enum.find(db, &(Map.get(&1, :name) == "compare"))
    assert NatPrim.op_db(decl, db) == {:ok, :compare}

    mutant =
      String.replace(src, "gt : Ordering", "gt : Ordering\n  oops : Ordering", global: false)

    bad = mutant |> parse!() |> Enum.reject(&(Map.get(&1, :kind) == :import))
    assert NatPrim.op_of("compare", bad) == :error
    {:ok, bad_db} = Muro.Ast.book_to_db(bad)
    bad_decl = Enum.find(bad_db, &(Map.get(&1, :name) == "compare"))
    assert NatPrim.op_db(bad_decl, bad_db) == :error
  end

  test "a copy of times is pinned only while plus is" do
    alias Muro.Emit.NatPrim
    {:ok, book} = Parser.parse(times_renamed())
    book = Prelude.for_emit(book)
    mult = Enum.find(book, &(Map.get(&1, :name) == "mult"))
    assert NatPrim.pinned_as(mult, book, "times") == {:ok, :times}
    assert NatPrim.op_of("times", book) == :error

    {:ok, odd} = Parser.parse(bad_plus() <> times_body())
    odd = Prelude.for_emit(odd)
    times = Enum.find(odd, &(Map.get(&1, :name) == "times"))
    assert NatPrim.op_of("times", odd) == :error
    assert NatPrim.pinned_as(times, odd, "times") == :error
  end

  defp parse!(text) do
    assert {:ok, book} = Parser.parse(text)
    book
  end

  defp bad_plus do
    """
    def plus : run Π (n : Nat) → Π (m : Nat) → Nat := λ (n : Nat) → λ (m : Nat) → 0
    """
  end

  defp times_body do
    """
    def times : run Π (+n : Nat) → Π (m : Nat) → Nat :=
      λ (+n : Nat) → λ (m : Nat) →
        match m motive (λ _ → Nat)
          | 0 => 0
          | suc mp => plus n (times n mp)
    """
  end

  defp times_renamed do
    """
    def mult : run Π (+n : Nat) → Π (m : Nat) → Nat :=
      λ (+n : Nat) → λ (m : Nat) →
        match m motive (λ _ → Nat)
          | 0 => 0
          | suc mp => plus n (mult n mp)
    """
  end

  defp bad_quot do
    """
    def quotGo : run Π (k : Nat) → Π (+m : Nat) → Π (n : Nat) → Π (j : Nat) → Nat :=
      λ (k : Nat) → λ (+m : Nat) → λ (n : Nat) → λ (j : Nat) → 7
    def quot : run Π (n : Nat) → Π (+d : Nat) → Nat :=
      λ (n : Nat) → λ (+d : Nat) →
        match d motive (λ _ → Nat)
          | 0 => 0
          | suc d1 => quotGo 0 d1 n d1
    """
  end

  defp bad_rem do
    """
    def remGo : run Π (k : Nat) → Π (+m : Nat) → Π (n : Nat) → Π (j : Nat) → Nat :=
      λ (k : Nat) → λ (+m : Nat) → λ (n : Nat) → λ (j : Nat) → 7
    def rem : run Π (n : Nat) → Π (+d : Nat) → Nat :=
      λ (n : Nat) → λ (+d : Nat) →
        match d motive (λ _ → Nat)
          | 0 => 0
          | suc d1 => remGo 0 d1 n d1
    """
  end

  defp standard_div, do: @arith

  defp tmp! do
    dir = Path.join(System.tmp_dir!(), "muro-emit-nat-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    dir
  end

  # The host `quot` and `rem` are one return of a zero test. `muro__pred`
  # is `n === 0n ? 0n`, without that return.
  defp js_host_div?(source), do: source =~ ~r/return \([^)]*=== 0n \? 0n :/

  defp backend!(text, which) do
    dir = tmp!()
    path = Path.join(dir, "probe.muro")
    File.write!(path, text)
    backend_path!(path, which)
  end

  defp backend_path!(path, :js) do
    assert {:ok, [mjs | _]} = Muro.emit_js(path)
    File.read!(mjs)
  end

  defp backend_path!(path, :rust) do
    assert {:ok, [rs]} = Muro.emit_rust(path)
    File.read!(rs)
  end

  # Prelude runs are `run internal`; exported here so the test can call them.
  defp library_source(:prelude), do: String.replace(Prelude.source(), "run internal", "run")
  defp library_source(:arith), do: @arith

  defp library_source(name) do
    {:ok, source} = Muro.Std.source(name)
    imports = if name == "ord.muro", do: elem(Muro.Std.source("le.muro"), 1), else: ""
    imports <> "\n" <> String.replace(source, ~s(import "le.muro"\n), "")
  end

  # Every whole-word use of `name` becomes `name-ref`. Muro names may
  # contain `-`, so `le-max-left` is not a use of `max`.
  defp renamed(source, name) do
    Regex.replace(~r/(?<![\w-])#{Regex.escape(name)}(?![\w-])/u, source, name <> "-ref")
  end

  defp arity(mod, fun) do
    Enum.find_value([1, 2], fn n -> if function_exported?(mod, fun, n), do: n end)
  end

  @wide 50_000

  defp args(1), do: for(a <- 0..40, do: [a]) ++ for(a <- sample(64, 1), do: [a])

  defp args(2) do
    for(a <- 0..40, b <- 0..40, do: [a, b]) ++
      Enum.zip_with(sample(64, 1), sample(64, 2), &[&1, &2]) ++
      for(a <- sample(16, 3), do: [a, a])
  end

  # Seeded, so a failure names the same pair on every run.
  defp sample(k, salt) do
    :rand.seed(:exsss, {7, 11, salt})
    for _ <- 1..k, do: :rand.uniform(@wide)
  end

  defp source!(text) do
    {:ok, book} = Parser.parse(text)
    Emit.emit_module(Muro.EmitNatProbe, Prelude.for_emit(book))
  end

  defp compile!(text) do
    dir = Path.join(System.tmp_dir!(), "muro-emit-nat-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    path = Path.join(dir, "probe.muro")
    File.write!(path, text)
    assert Muro.check_file(path) == :ok
    mod = Module.concat(Muro, "EmitNat#{System.unique_integer([:positive])}")
    assert {:ok, src} = Muro.emit_file(path, mod)
    [{^mod, _}] = Code.compile_string(src)
    mod
  end
end
