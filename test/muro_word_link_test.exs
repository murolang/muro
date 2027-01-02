defmodule Muro.WordLinkTest do
  use ExUnit.Case, async: true

  alias Muro.{Agree, Ast, Axiom, Check, Load, Parser, Prelude}

  @val_u8 """
  Π (a : U8) → Π (b : U8) → Π (c : U8) →
  Π (h : {addc a b ≡ wsome c : Opt U8}) →
  {toNat c ≡ plus (toNat a) (toNat b) : Nat}
  """

  test "std:word.muro checks, including the closed bounds and the centidollar sum" do
    assert Muro.check_file("lib/muro/std/word.muro") == :ok
  end

  test "a book imports the unsigned lemmas and cites one" do
    src = """
    import "std:word.muro"
    def use : evidence #{@val_u8} :=
      λ (a : U8) → λ (b : U8) → λ (c : U8) →
      λ (h : {addc a b ≡ wsome c : Opt U8}) →
        addc-val-u8 a b c h
    """

    assert check_src(src) == :ok
  end

  test "I64 is not a word-to-Nat lemma" do
    src = """
    def bad : evidence
        Π (a : I64) → Π (b : I64) → Π (c : I64) →
        Π (h : {addc a b ≡ wsome c : Opt I64}) →
        {toNat c ≡ plus (toNat a) (toNat b) : Nat} :=
      λ (a : I64) → λ (b : I64) → λ (c : I64) →
      λ (h : {addc a b ≡ wsome c : Opt I64}) →
        wlink h
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "word-to-Nat lemmas are unsigned"
  end

  test "a bound at another width is refused" do
    src = """
    import "std:le.muro"
    def bad : evidence
        Π (a : U8) → Π (b : U8) →
        Π (h : Le (suc (plus (toNat a) (toNat b))) 4294967296) →
        {addc a b ≡ wsome (toU8 (plus (toNat a) (toNat b))) : Opt U8} :=
      λ (a : U8) → λ (b : U8) →
      λ (h : Le (suc (plus (toNat a) (toNat b))) 4294967296) →
        wlink h
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "wlink width does not match"
  end

  test "a hypothesis that is not the equation is refused" do
    src = """
    def bad : evidence
        Π (a : U8) → Π (b : U8) → Π (c : U8) →
        {toNat c ≡ plus (toNat a) (toNat b) : Nat} :=
      λ (a : U8) → λ (b : U8) → λ (c : U8) →
        wlink tt
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "wlink does not prove this type"
  end

  test "subc does not prove the plus equation" do
    src = """
    def bad : evidence
        Π (a : U8) → Π (b : U8) → Π (c : U8) →
        Π (h : {subc a b ≡ wsome c : Opt U8}) →
        {toNat c ≡ plus (toNat a) (toNat b) : Nat} :=
      λ (a : U8) → λ (b : U8) → λ (c : U8) →
      λ (h : {subc a b ≡ wsome c : Opt U8}) →
        wlink h
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "wlink operation does not match"
  end

  test "wrapping addition is not a checked operation" do
    src = """
    def bad : evidence
        Π (a : U8) → Π (b : U8) → Π (c : U8) →
        Π (h : {addi a b ≡ c : U8}) →
        {toNat c ≡ plus (toNat a) (toNat b) : Nat} :=
      λ (a : U8) → λ (b : U8) → λ (c : U8) →
      λ (h : {addi a b ≡ c : U8}) →
        wlink h
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "wlink expected a checked unsigned operation"
  end

  test "wlink is refused in run mode" do
    src = """
    def bad : run U8 := wlink (toU8 0)
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "no promotion: wlink in run mode"
  end

  test "wlink has no inferred type" do
    src = """
    def bad : evidence Nat := wlink tt 0
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "wlink requires an expected type"
  end

  test "wlink takes one proof" do
    assert {:ok, [d]} = Parser.parse("def bad : evidence {0 ≡ 0 : Nat} := refl")
    book = [Map.put(d, :body, {:word, :link, []})]
    assert {:error, msg} = Check.check_sig(book)
    assert msg =~ "wlink takes one proof"
  end

  test "evidence wlink is erased and the run image is unchanged" do
    bare = "def n : run Nat := 0\n"

    linked = """
    def n : run Nat := 0
    def addc-val-u8 : evidence #{@val_u8} :=
      λ (a : U8) → λ (b : U8) → λ (c : U8) →
      λ (h : {addc a b ≡ wsome c : Opt U8}) →
        wlink h
    """

    for backend <- [:elixir, :c, :rust, :zig, :js, :asm, :mbi] do
      left = emit!(bare, backend)
      right = emit!(linked, backend)
      assert left == right, inspect(backend)
      assert left =~ "n"
      refute left =~ "wlink"
      refute left =~ "addc-val-u8"
    end
  end

  test "Le defined as Unit is refused" do
    src = """
    def Le : spec Π (m : Nat) → Π (n : Nat) → Type :=
      λ (m : Nat) → λ (n : Nat) → Unit

    def bad : evidence
        Π (a : U8) → Π (b : U8) → Π (c : U8) →
        Π (h : {addc a b ≡ wsome c : Opt U8}) →
        Le (suc (plus (toNat a) (toNat b))) 256 :=
      λ (a : U8) → λ (b : U8) → λ (c : U8) →
      λ (h : {addc a b ≡ wsome c : Opt U8}) →
        wlink h
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "wlink expected the standard definition of Le"
  end

  test "times defined as plus is refused" do
    src = """
    def times : run Π (n : Nat) → Π (m : Nat) → Nat := plus

    def bad : evidence #{@val_u8 |> String.replace("addc", "mulc") |> String.replace("plus", "times")} :=
      λ (a : U8) → λ (b : U8) → λ (c : U8) →
      λ (h : {mulc a b ≡ wsome c : Opt U8}) →
        wlink h
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "wlink expected the standard definition of times"
  end

  test "a redefined minus is refused" do
    src = """
    def minus : run Π (m : Nat) → Π (n : Nat) → Nat :=
      λ (m : Nat) → λ (n : Nat) → m

    def bad : evidence
        Π (a : U8) → Π (b : U8) → Π (c : U8) →
        Π (h : {subc a b ≡ wsome c : Opt U8}) →
        {toNat c ≡ minus (toNat a) (toNat b) : Nat} :=
      λ (a : U8) → λ (b : U8) → λ (c : U8) →
      λ (h : {subc a b ≡ wsome c : Opt U8}) →
        wlink h
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "wlink expected the standard definition of minus"
  end

  test "a redefined plus is refused" do
    src = """
    def plus : run Π (n : Nat) → Π (m : Nat) → Nat :=
      λ (n : Nat) → λ (m : Nat) → 0

    def bad : evidence #{@val_u8} :=
      λ (a : U8) → λ (b : U8) → λ (c : U8) →
      λ (h : {addc a b ≡ wsome c : Opt U8}) →
        wlink h
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "wlink expected the standard definition of plus"
  end

  test "a swapped subc fit is refused" do
    src = """
    import "std:le.muro"
    def bad : evidence
        Π (a : U8) → Π (b : U8) → Π (c : U8) →
        Π (h : {subc a b ≡ wsome c : Opt U8}) →
        Le (toNat a) (toNat b) :=
      λ (a : U8) → λ (b : U8) → λ (c : U8) →
      λ (h : {subc a b ≡ wsome c : Opt U8}) →
        wlink h
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "wlink does not prove this type"
  end

  test "mulc's wsome hypothesis does not prove the plus equation" do
    src = """
    def bad : evidence #{@val_u8 |> String.replace("addc", "mulc")} :=
      λ (a : U8) → λ (b : U8) → λ (c : U8) →
      λ (h : {mulc a b ≡ wsome c : Opt U8}) →
        wlink h
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "wlink operation does not match"
  end

  test "a wsome hypothesis does not prove the mulc some equation" do
    src = """
    import "std:word.muro"
    def bad : evidence
        Π (a : U8) → Π (b : U8) → Π (c : U8) →
        Π (h : {mulc a b ≡ wsome c : Opt U8}) →
        {mulc a b ≡ wsome (toU8 (times (toNat a) (toNat b))) : Opt U8} :=
      λ (a : U8) → λ (b : U8) → λ (c : U8) →
      λ (h : {mulc a b ≡ wsome c : Opt U8}) →
        wlink h
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "wlink does not prove this type"
  end

  test "a wsome hypothesis does not prove the subc some equation" do
    src = """
    import "std:le.muro"
    def bad : evidence
        Π (a : U8) → Π (b : U8) → Π (c : U8) →
        Π (h : {subc a b ≡ wsome c : Opt U8}) →
        {subc a b ≡ wsome (toU8 (minus (toNat a) (toNat b))) : Opt U8} :=
      λ (a : U8) → λ (b : U8) → λ (c : U8) →
      λ (h : {subc a b ≡ wsome c : Opt U8}) →
        wlink h
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "wlink does not prove this type"
  end

  test "a bound that is not a modulus is a shape error" do
    src = """
    import "std:le.muro"
    def bad : evidence
        Π (a : U8) → Π (b : U8) →
        Π (h : Le (suc (plus (toNat a) (toNat b))) 100) →
        {addc a b ≡ wsome (toU8 (plus (toNat a) (toNat b))) : Opt U8} :=
      λ (a : U8) → λ (b : U8) →
      λ (h : Le (suc (plus (toNat a) (toNat b))) 100) →
        wlink h
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "wlink does not prove this type"
    refute msg =~ "wlink width does not match"
  end

  test "nested operands are accepted and a different nesting is refused" do
    ok = """
    def nested : evidence
        Π (a : U8) → Π (b : U8) → Π (c : U8) → Π (d : U8) →
        Π (h : {addc (addi a b) c ≡ wsome d : Opt U8}) →
        {toNat d ≡ plus (toNat (addi a b)) (toNat c) : Nat} :=
      λ (a : U8) → λ (b : U8) → λ (c : U8) → λ (d : U8) →
      λ (h : {addc (addi a b) c ≡ wsome d : Opt U8}) →
        wlink h
    """

    assert check_src(ok) == :ok

    bad = """
    def bad : evidence
        Π (a : U8) → Π (b : U8) → Π (c : U8) → Π (d : U8) →
        Π (h : {addc (addi a b) c ≡ wsome d : Opt U8}) →
        {toNat d ≡ plus (toNat a) (toNat c) : Nat} :=
      λ (a : U8) → λ (b : U8) → λ (c : U8) → λ (d : U8) →
      λ (h : {addc (addi a b) c ≡ wsome d : Opt U8}) →
        wlink h
    """

    assert {:error, msg} = check_src(bad)
    assert msg =~ "wlink does not prove this type"
  end

  test "a run-mode wlink is a type error before emit" do
    src = "def bad : run U8 := wlink (toU8 0)\n"

    assert {:error, msg} = emit_result(src, :elixir)
    assert msg =~ "no promotion: wlink in run mode"

    assert {:error, msg} = emit_result(src, :mbi)
    assert msg =~ "no promotion: wlink in run mode"
  end

  # The amounts exist so the closed fit checks in std:word.muro have
  # names. They are run internal. line and bill are evidence.
  @word_examples ~w(cup lid coffee tip tax subtotal)

  test "importing std:word.muro for rem does not export the worked examples" do
    src = """
    import "std:word.muro"

    def leftover : run Π (n : Nat) → Nat :=
      λ (n : Nat) → rem n 50
    """

    dir = tmp("import")
    path = Path.join(dir, "lots.muro")
    File.write!(path, src)

    assert {:ok, ex} = Muro.emit_file(path, Muro.WordLeftoverLots)
    assert ex =~ ~r/\bdef leftover\b/
    assert ex =~ ~r/\bdefp rem\b/

    # leftover calls rem, and rem is a host operation that calls nothing.
    for name <- @word_examples ++ ~w(quot quotGo remGo times plus line bill) do
      refute ex =~ ~r/\bdefp? #{name}\b/
    end

    {_, diagnostics} =
      Code.with_diagnostics(fn ->
        Code.eval_string(ex)
      end)

    assert diagnostics == []

    assert apply(Muro.WordLeftoverLots, :leftover, [120]) == 20
    assert apply(Muro.WordLeftoverLots, :leftover, [50]) == 0

    assert_raise UndefinedFunctionError, fn ->
      apply(Muro.WordLeftoverLots, :coffee, [])
    end

    assert {:ok, files} = Muro.emit_js(path)
    js = files |> Enum.sort() |> Enum.map_join("\n", &File.read!/1)
    assert js =~ "export function leftover("
    assert js =~ "leftover__js"
    assert js =~ "function rem("
    refute js =~ "export function rem"
    refute js =~ "export function quot"

    for name <- @word_examples do
      refute js =~ "export function #{name}", "#{name} is a JavaScript export"
      refute js =~ "#{name}__js"
      refute js =~ "#{name}():"
      refute js =~ "function #{name}("
    end
  end

  test "examples/word_order.muro checks with 0 axioms and 0 holes and erases comparison evidence" do
    assert Muro.check_file("examples/word_order.muro") == :ok
    assert {:ok, book} = Load.file("examples/word_order.muro")
    refute Enum.any?(book, &(&1[:kind] == :axiom))
    assert {:ok, db} = Ast.book_to_db(Prelude.for_check(book))
    assert Axiom.report(db) == {:ok, []}
    assert Check.axiom_lines() == []

    assert {:ok, ex_src} = Muro.emit_file("examples/word_order.muro", Muro.WordOrderOut)
    assert ex_src =~ "def inOrderU32("
    refute ex_src =~ "wlink"
    refute ex_src =~ "lei_iff_le"
    refute ex_src =~ "lei-iff-le"
  end

  test "comparison wlink discharges LeiSoundPair and AllPairsLeiSound unconditionally for symbolic List U32" do
    src = """
    import "std:list.muro"
    import "std:le.muro"
    import "std:word.muro"

    def LeiSoundPair : spec Π (a : U32) → Π (b : U32) → Type :=
      λ (a : U32) → λ (b : U32) →
        match (lei a b) motive (λ _ → Type)
          | wtrue => Le (toNat a) (toNat b)
          | wfalse => Le (suc (toNat b)) (toNat a)

    def AllU32 : spec Π (P : Π (_ : U32) → Type) → Π (xs : List U32) → Type :=
      λ (P : Π (_ : U32) → Type) → λ (xs : List U32) →
        match xs motive (λ _ → Type)
          | nil => Unit
          | cons x rest => P x × AllU32 P rest

    def AllPairsLeiSound : spec Π (+xs : List U32) → Type :=
      λ (+xs : List U32) →
        AllU32 (λ (x : U32) → AllU32 (λ (y : U32) → LeiSoundPair x y) xs) xs

    def leiSoundAt : evidence
        Π (-a : U32) → Π (-b : U32) → Π (w : WBool) →
        Π (h : {lei a b ≡ w : WBool}) →
        (match w motive (λ _ → Type)
          | wtrue => Le (toNat a) (toNat b)
          | wfalse => Le (suc (toNat b)) (toNat a)) :=
      λ (-a : U32) → λ (-b : U32) → λ (w : WBool) →
        match w motive (λ (x : WBool) →
          Π (h : {lei a b ≡ x : WBool}) →
          (match x motive (λ _ → Type)
            | wtrue => Le (toNat a) (toNat b)
            | wfalse => Le (suc (toNat b)) (toNat a)))
          | wtrue => λ (h : {lei a b ≡ wtrue : WBool}) → lei-true-u32 a b h
          | wfalse => λ (h : {lei a b ≡ wfalse : WBool}) → lei-false-u32 a b h

    def leiSoundPair : evidence Π (a : U32) → Π (b : U32) → LeiSoundPair a b :=
      λ (a : U32) → λ (b : U32) →
        leiSoundAt a b (lei a b) refl

    def allLeiRow : evidence
        Π (+x : U32) → Π (ys : List U32) →
        AllU32 (λ (y : U32) → LeiSoundPair x y) ys :=
      λ (+x : U32) → λ (ys : List U32) →
        match ys motive (λ (zs : List U32) → AllU32 (λ (y : U32) → LeiSoundPair x y) zs)
          | nil => tt
          | cons y rest => (leiSoundPair x y, allLeiRow x rest)

    def allPairsAgainst : evidence
        Π (+pool : List U32) → Π (xs : List U32) →
        AllU32 (λ (x : U32) → AllU32 (λ (y : U32) → LeiSoundPair x y) pool) xs :=
      λ (+pool : List U32) → λ (xs : List U32) →
        match xs motive (λ (zs : List U32) →
          AllU32 (λ (x : U32) → AllU32 (λ (y : U32) → LeiSoundPair x y) pool) zs)
          | nil => tt
          | cons x rest => (allLeiRow x pool, allPairsAgainst pool rest)

    def allPairsLeiSound : evidence Π (+xs : List U32) → AllPairsLeiSound xs :=
      λ (+xs : List U32) → allPairsAgainst xs xs
    """

    assert check_src(src) == :ok
    assert Check.axiom_lines() == []
  end

  test "lei, lti, and eqi rules check across U8, U32, and U64, including aliases, erased binders, and nested terms" do
    for {ty, of_fn} <- [{"U8", "toU8"}, {"U32", "toU32"}, {"U64", "toU64"}] do
      src = """
      import "std:le.muro"

      def WordAlias : spec Type := #{ty}

      def lei-t : evidence Π (-a : WordAlias) → Π (-b : #{ty}) →
          Π (h : {lei a b ≡ wtrue : WBool}) → Le (toNat a) (toNat b) :=
        λ (-a : WordAlias) → λ (-b : #{ty}) → λ (h : {lei a b ≡ wtrue : WBool}) → wlink h

      def lei-f : evidence Π (a : #{ty}) → Π (b : #{ty}) →
          Π (h : {lei a b ≡ wfalse : WBool}) → Le (suc (toNat b)) (toNat a) :=
        λ (a : #{ty}) → λ (b : #{ty}) → λ (h : {lei a b ≡ wfalse : WBool}) → wlink h

      def le-lei : evidence Π (a : #{ty}) → Π (b : #{ty}) →
          Π (h : Le (toNat a) (toNat b)) → {lei a b ≡ wtrue : WBool} :=
        λ (a : #{ty}) → λ (b : #{ty}) → λ (h : Le (toNat a) (toNat b)) → wlink h

      def gt-lei : evidence Π (a : #{ty}) → Π (b : #{ty}) →
          Π (h : Le (suc (toNat b)) (toNat a)) → {lei a b ≡ wfalse : WBool} :=
        λ (a : #{ty}) → λ (b : #{ty}) → λ (h : Le (suc (toNat b)) (toNat a)) → wlink h

      def lti-t : evidence Π (a : #{ty}) → Π (b : #{ty}) →
          Π (h : {lti a b ≡ wtrue : WBool}) → Le (suc (toNat a)) (toNat b) :=
        λ (a : #{ty}) → λ (b : #{ty}) → λ (h : {lti a b ≡ wtrue : WBool}) → wlink h

      def lti-f : evidence Π (a : #{ty}) → Π (b : #{ty}) →
          Π (h : {lti a b ≡ wfalse : WBool}) → Le (toNat b) (toNat a) :=
        λ (a : #{ty}) → λ (b : #{ty}) → λ (h : {lti a b ≡ wfalse : WBool}) → wlink h

      def lt-lti : evidence Π (a : #{ty}) → Π (b : #{ty}) →
          Π (h : Le (suc (toNat a)) (toNat b)) → {lti a b ≡ wtrue : WBool} :=
        λ (a : #{ty}) → λ (b : #{ty}) → λ (h : Le (suc (toNat a)) (toNat b)) → wlink h

      def ge-lti : evidence Π (a : #{ty}) → Π (b : #{ty}) →
          Π (h : Le (toNat b) (toNat a)) → {lti a b ≡ wfalse : WBool} :=
        λ (a : #{ty}) → λ (b : #{ty}) → λ (h : Le (toNat b) (toNat a)) → wlink h

      def eqi-t : evidence Π (a : #{ty}) → Π (b : #{ty}) →
          Π (h : {eqi a b ≡ wtrue : WBool}) → {toNat a ≡ toNat b : Nat} :=
        λ (a : #{ty}) → λ (b : #{ty}) → λ (h : {eqi a b ≡ wtrue : WBool}) → wlink h

      def eq-eqi : evidence Π (a : #{ty}) → Π (b : #{ty}) →
          Π (h : {toNat a ≡ toNat b : Nat}) → {eqi a b ≡ wtrue : WBool} :=
        λ (a : #{ty}) → λ (b : #{ty}) → λ (h : {toNat a ≡ toNat b : Nat}) → wlink h

      def nested-cmp : evidence
          Π (a : #{ty}) → Π (b : #{ty}) → Π (c : #{ty}) →
          Π (h : {lei (addi a (#{of_fn} 1)) (xori b c) ≡ wtrue : WBool}) →
          Le (toNat (addi a (#{of_fn} 1))) (toNat (xori b c)) :=
        λ (a : #{ty}) → λ (b : #{ty}) → λ (c : #{ty}) →
        λ (h : {lei (addi a (#{of_fn} 1)) (xori b c) ≡ wtrue : WBool}) →
          wlink h

      def decimal-vs-peano-numeral : evidence
          Π (a : #{ty}) →
          Π (h : {lei (#{of_fn} (suc 0)) a ≡ wtrue : WBool}) →
          Le (toNat (#{of_fn} 1)) (toNat a) :=
        λ (a : #{ty}) →
        λ (h : {lei (#{of_fn} (suc 0)) a ≡ wtrue : WBool}) →
          wlink h
      """

      assert check_src(src) == :ok, "failed at width #{ty}"
    end
  end

  test "comparison wlink is erased across all runtime backends" do
    linked = """
    import "std:le.muro"
    def id32 : run Π (x : U32) → U32 := λ (x : U32) → x
    def lei-true : evidence
        Π (a : U32) → Π (b : U32) →
        Π (h : {lei a b ≡ wtrue : WBool}) →
        Le (toNat a) (toNat b) :=
      λ (a : U32) → λ (b : U32) →
      λ (h : {lei a b ≡ wtrue : WBool}) →
        wlink h
    """

    # Compare against bare + std:le.muro unused runs pruned identically:
    bare_with_le = """
    import "std:le.muro"
    def id32 : run Π (x : U32) → U32 := λ (x : U32) → x
    """

    for backend <- [:elixir, :c, :rust, :zig, :js] do
      left = emit!(bare_with_le, backend)
      right = emit!(linked, backend)
      assert left == right, inspect(backend)
      refute right =~ "wlink"
      refute right =~ "lei-true"
      refute right =~ "lei_true"
    end

    only_eq = """
    def n : run Nat := 0
    def eqi-true : evidence
        Π (a : U32) → Π (b : U32) →
        Π (h : {eqi a b ≡ wtrue : WBool}) →
        {toNat a ≡ toNat b : Nat} :=
      λ (a : U32) → λ (b : U32) →
      λ (h : {eqi a b ≡ wtrue : WBool}) →
        wlink h
    """

    for backend <- [:elixir, :c, :rust, :zig, :js, :asm, :mbi] do
      left = emit!("def n : run Nat := 0\n", backend)
      right = emit!(only_eq, backend)
      assert left == right, inspect(backend)
      refute right =~ "wlink"
      refute right =~ "eqi-true"
    end
  end

  test "adversarial I64 comparisons are refused, including -1 <= 0 counterexample and type aliases" do
    neg1_counterexample = """
    import "std:le.muro"
    def neg1 : run I64 := subi (toI64 0) (toI64 1)
    def neg1-le-0 : evidence {lei neg1 (toI64 0) ≡ wtrue : WBool} := refl
    def unsound : evidence Le (toNat neg1) (toNat (toI64 0)) :=
      wlink neg1-le-0
    """

    assert {:error, msg} = check_src(neg1_counterexample)
    assert msg =~ "word-to-Nat lemmas are unsigned"

    for bad <- [
          """
          import "std:le.muro"
          def bad : evidence Π (a : I64) → Π (b : I64) →
              Π (h : {lei a b ≡ wtrue : WBool}) → Le (toNat a) (toNat b) :=
            λ (a : I64) → λ (b : I64) → λ (h : {lei a b ≡ wtrue : WBool}) → wlink h
          """,
          """
          import "std:le.muro"
          def bad : evidence Π (a : I64) → Π (b : I64) →
              Π (h : Le (toNat a) (toNat b)) → {lei a b ≡ wtrue : WBool} :=
            λ (a : I64) → λ (b : I64) → λ (h : Le (toNat a) (toNat b)) → wlink h
          """,
          """
          import "std:le.muro"
          def Signed : spec Type := I64
          def bad : evidence Π (a : Signed) → Π (b : Signed) →
              Π (h : {lti a b ≡ wtrue : WBool}) → Le (suc (toNat a)) (toNat b) :=
            λ (a : Signed) → λ (b : Signed) → λ (h : {lti a b ≡ wtrue : WBool}) → wlink h
          """,
          """
          def bad : evidence Π (a : I64) → Π (b : I64) →
              Π (h : {eqi a b ≡ wtrue : WBool}) → {toNat a ≡ toNat b : Nat} :=
            λ (a : I64) → λ (b : I64) → λ (h : {eqi a b ≡ wtrue : WBool}) → wlink h
          """,
          """
          def bad : evidence Π (a : I64) → Π (b : I64) →
              Π (h : {toNat a ≡ toNat b : Nat}) → {eqi a b ≡ wtrue : WBool} :=
            λ (a : I64) → λ (b : I64) → λ (h : {toNat a ≡ toNat b : Nat}) → wlink h
          """,
          """
          import "std:le.muro"
          def bad : evidence Π (a : U64) → Π (b : U64) →
              Π (h : Le (toNat (asI64 a)) (toNat b)) → {lei a b ≡ wtrue : WBool} :=
            λ (a : U64) → λ (b : U64) → λ (h : Le (toNat (asI64 a)) (toNat b)) → wlink h
          """
        ] do
      assert {:error, err} = check_src(bad)
      assert err =~ "word-to-Nat lemmas are unsigned"
    end
  end

  test "adversarial boundary cases at 0 and max values accept sound facts and refuse off-by-one claims" do
    sound_boundaries = """
    import "std:word.muro"

    def zero-le-any-u8 : evidence Π (a : U8) → {lei (toU8 0) a ≡ wtrue : WBool} :=
      λ (a : U8) → lei-of-le-u8 (toU8 0) a tt

    def any-not-lt-zero-u32 : evidence Π (a : U32) → {lti a (toU32 0) ≡ wfalse : WBool} :=
      λ (a : U32) → lti-of-ge-u32 a (toU32 0) tt

    def u8-254-lt-max : evidence {lti (toU8 254) (toU8 255) ≡ wtrue : WBool} :=
      lti-of-lt-u8 (toU8 254) (toU8 255) tt

    def u32-max-le-max : evidence {lei (toU32 4294967295) (toU32 4294967295) ≡ wtrue : WBool} :=
      lei-of-le-u32 (toU32 4294967295) (toU32 4294967295) tt

    def u32-max-not-lt-max : evidence {lti (toU32 4294967295) (toU32 4294967295) ≡ wfalse : WBool} :=
      lti-of-ge-u32 (toU32 4294967295) (toU32 4294967295) tt

    def u32-max-gt-zero : evidence {lei (toU32 4294967295) (toU32 0) ≡ wfalse : WBool} :=
      lei-of-gt-u32 (toU32 4294967295) (toU32 0) tt

    def u64-max-wrap-gt : evidence
        Le (suc (toNat (addi (toU64 18446744073709551615) (toU64 1))))
           (toNat (toU64 18446744073709551615)) :=
      lei-false-u64 (toU64 18446744073709551615) (addi (toU64 18446744073709551615) (toU64 1)) refl
    """

    assert check_src(sound_boundaries) == :ok

    for bad <- [
          # Off-by-one at 0: 0 <= a does NOT prove 0 < a (false at a = 0)
          """
          import "std:le.muro"
          def bad : evidence Π (a : U32) →
              Π (h : Le (toNat (toU32 0)) (toNat a)) →
              {lti (toU32 0) a ≡ wtrue : WBool} :=
            λ (a : U32) → λ (h : Le (toNat (toU32 0)) (toNat a)) → wlink h
          """,
          # Off-by-one at 0: lti a 0 == wfalse holds for a = 0, so it cannot prove 1 <= toNat a
          """
          import "std:le.muro"
          def bad : evidence Π (a : U32) →
              Π (h : {lti a (toU32 0) ≡ wfalse : WBool}) →
              Le (suc (toNat (toU32 0))) (toNat a) :=
            λ (a : U32) → λ (h : {lti a (toU32 0) ≡ wfalse : WBool}) → wlink h
          """,
          # Off-by-one at U8 max (255): 255 <= 255 cannot prove lti 255 255 == wtrue
          """
          import "std:le.muro"
          def bad : evidence
              Π (h : Le (toNat (toU8 255)) (toNat (toU8 255))) →
              {lti (toU8 255) (toU8 255) ≡ wtrue : WBool} :=
            λ (h : Le (toNat (toU8 255)) (toNat (toU8 255))) → wlink h
          """,
          # Off-by-one at U32 max (4294967295): 4294967295 <= 4294967295 cannot prove lei max max == wfalse
          """
          import "std:le.muro"
          def bad : evidence
              Π (h : Le (toNat (toU32 4294967295)) (toNat (toU32 4294967295))) →
              {lei (toU32 4294967295) (toU32 4294967295) ≡ wfalse : WBool} :=
            λ (h : Le (toNat (toU32 4294967295)) (toNat (toU32 4294967295))) → wlink h
          """,
          # Off-by-one at U64 max: lti a max == wfalse holds at a = max, cannot prove suc max <= toNat a
          """
          import "std:le.muro"
          def bad : evidence Π (a : U64) →
              Π (h : {lti a (toU64 18446744073709551615) ≡ wfalse : WBool}) →
              Le (suc (toNat (toU64 18446744073709551615))) (toNat a) :=
            λ (a : U64) →
            λ (h : {lti a (toU64 18446744073709551615) ≡ wfalse : WBool}) →
              wlink h
          """,
          # Wrapping overflow at max: lei a a == wtrue does NOT prove a <= addi a 1 (false at max)
          """
          import "std:le.muro"
          def bad : evidence Π (a : U8) →
              Π (h : {lei a a ≡ wtrue : WBool}) →
              Le (toNat a) (toNat (addi a (toU8 1))) :=
            λ (a : U8) → λ (h : {lei a a ≡ wtrue : WBool}) → wlink h
          """
        ] do
      assert {:error, msg} = check_src(bad)
      assert msg =~ "wlink does not prove this type"
    end
  end

  test "adversarial wrong-direction and symbolic false-conclusion claims are refused" do
    for bad <- [
          # Wrong direction on lei true
          """
          import "std:le.muro"
          def bad : evidence Π (a : U32) → Π (b : U32) →
              Π (h : {lei a b ≡ wtrue : WBool}) → Le (toNat b) (toNat a) :=
            λ (a : U32) → λ (b : U32) → λ (h : {lei a b ≡ wtrue : WBool}) → wlink h
          """,
          # Wrong direction on lei false
          """
          import "std:le.muro"
          def bad : evidence Π (a : U32) → Π (b : U32) →
              Π (h : {lei a b ≡ wfalse : WBool}) → Le (suc (toNat a)) (toNat b) :=
            λ (a : U32) → λ (b : U32) → λ (h : {lei a b ≡ wfalse : WBool}) → wlink h
          """,
          # Wrong direction on Le -> lei true
          """
          import "std:le.muro"
          def bad : evidence Π (a : U32) → Π (b : U32) →
              Π (h : Le (toNat b) (toNat a)) → {lei a b ≡ wtrue : WBool} :=
            λ (a : U32) → λ (b : U32) → λ (h : Le (toNat b) (toNat a)) → wlink h
          """,
          # Wrong direction on lti true
          """
          import "std:le.muro"
          def bad : evidence Π (a : U32) → Π (b : U32) →
              Π (h : {lti a b ≡ wtrue : WBool}) → Le (suc (toNat b)) (toNat a) :=
            λ (a : U32) → λ (b : U32) → λ (h : {lti a b ≡ wtrue : WBool}) → wlink h
          """,
          # Wrong direction on lti false
          """
          import "std:le.muro"
          def bad : evidence Π (a : U32) → Π (b : U32) →
              Π (h : {lti a b ≡ wfalse : WBool}) → Le (toNat a) (toNat b) :=
            λ (a : U32) → λ (b : U32) → λ (h : {lti a b ≡ wfalse : WBool}) → wlink h
          """,
          # Symbolic premise requiring false conclusion at a = b: lei -> strict lt
          """
          import "std:le.muro"
          def bad : evidence Π (a : U32) → Π (b : U32) →
              Π (h : {lei a b ≡ wtrue : WBool}) → Le (suc (toNat a)) (toNat b) :=
            λ (a : U32) → λ (b : U32) → λ (h : {lei a b ≡ wtrue : WBool}) → wlink h
          """,
          # Symbolic premise requiring false conclusion at a = b: lei false without suc
          """
          import "std:le.muro"
          def bad : evidence Π (a : U32) → Π (b : U32) →
              Π (h : {lei a b ≡ wfalse : WBool}) → Le (toNat b) (toNat a) :=
            λ (a : U32) → λ (b : U32) → λ (h : {lei a b ≡ wfalse : WBool}) → wlink h
          """,
          # Symbolic premise requiring false conclusion at a < b: lei true -> equality
          """
          def bad : evidence Π (a : U32) → Π (b : U32) →
              Π (h : {lei a b ≡ wtrue : WBool}) → {toNat a ≡ toNat b : Nat} :=
            λ (a : U32) → λ (b : U32) → λ (h : {lei a b ≡ wtrue : WBool}) → wlink h
          """,
          # Symbolic premise requiring false conclusion at a = b: equality -> lti true
          """
          def bad : evidence Π (a : U32) → Π (b : U32) →
              Π (h : {toNat a ≡ toNat b : Nat}) → {lti a b ≡ wtrue : WBool} :=
            λ (a : U32) → λ (b : U32) → λ (h : {toNat a ≡ toNat b : Nat}) → wlink h
          """,
          # eqi false cannot prove equality
          """
          def bad : evidence Π (a : U32) → Π (b : U32) →
              Π (h : {eqi a b ≡ wfalse : WBool}) → {toNat a ≡ toNat b : Nat} :=
            λ (a : U32) → λ (b : U32) → λ (h : {eqi a b ≡ wfalse : WBool}) → wlink h
          """,
          # eqi true proves Nat equality on toNat, not direct U32 equality
          """
          def bad : evidence Π (a : U32) → Π (b : U32) →
              Π (h : {eqi a b ≡ wtrue : WBool}) → {a ≡ b : U32} :=
            λ (a : U32) → λ (b : U32) → λ (h : {eqi a b ≡ wtrue : WBool}) → wlink h
          """,
          # Symbolic WBool RHS instead of wtrue or wfalse
          """
          import "std:le.muro"
          def bad : evidence Π (a : U32) → Π (b : U32) → Π (w : WBool) →
              Π (h : {lei a b ≡ w : WBool}) → Le (toNat a) (toNat b) :=
            λ (a : U32) → λ (b : U32) → λ (w : WBool) →
            λ (h : {lei a b ≡ w : WBool}) → wlink h
          """
        ] do
      assert {:error, msg} = check_src(bad)
      assert msg =~ "wlink does not prove this type"
    end
  end

  test "adversarial mixed-width comparisons are refused" do
    direct_mixed = """
    def bad : run Π (a : U8) → Π (b : U32) → WBool :=
      λ (a : U8) → λ (b : U32) → lei a b
    """

    assert {:error, direct_msg} = check_src(direct_mixed)
    assert direct_msg =~ "cannot convert"

    for bad <- [
          # Narrowing cast premise: asU8 order does NOT imply U32 order (false at a = 256, b = 1)
          """
          import "std:le.muro"
          def bad : evidence
              Π (a : U32) → Π (b : U32) →
              Π (h : Le (toNat (asU8 a)) (toNat (asU8 b))) →
              {lei a b ≡ wtrue : WBool} :=
            λ (a : U32) → λ (b : U32) →
            λ (h : Le (toNat (asU8 a)) (toNat (asU8 b))) →
              wlink h
          """,
          # U8 comparison premise paired with U32 goal operand
          """
          import "std:le.muro"
          def bad : evidence
              Π (a : U8) → Π (b : U32) →
              Π (h : {lei a a ≡ wtrue : WBool}) →
              Le (toNat a) (toNat b) :=
            λ (a : U8) → λ (b : U32) →
            λ (h : {lei a a ≡ wtrue : WBool}) →
              wlink h
          """,
          # Mixed-width Nat equality premise paired with U32 eqi
          """
          def bad : evidence
              Π (a : U8) → Π (b : U32) →
              Π (h : {toNat a ≡ toNat b : Nat}) →
              {eqi b b ≡ wtrue : WBool} :=
            λ (a : U8) → λ (b : U32) →
            λ (h : {toNat a ≡ toNat b : Nat}) →
              wlink h
          """
        ] do
      assert {:error, msg} = check_src(bad)
      assert msg =~ "wlink width does not match"
    end
  end

  test "adversarial shadowed, redefined, and spoofed definitions are refused" do
    # Book-level redefined Le (swapped arguments or trivial Unit)
    for bad_le <- [
          """
          def Le : spec Π (m : Nat) → Π (n : Nat) → Type :=
            λ (m : Nat) → λ (n : Nat) → Unit
          def bad : evidence Π (a : U32) → Π (b : U32) →
              Π (h : {lei a b ≡ wtrue : WBool}) → Le (toNat a) (toNat b) :=
            λ (a : U32) → λ (b : U32) → λ (h : {lei a b ≡ wtrue : WBool}) → wlink h
          """,
          """
          def Le : spec Π (m : Nat) → Π (n : Nat) → Type :=
            λ (m : Nat) → λ (n : Nat) →
              match n motive (λ _ → Type)
                | 0 => Unit
                | suc n1 =>
                    (match m motive (λ _ → Type)
                      | 0 => Empty
                      | suc m1 => Le m1 n1)
          def bad : evidence Π (a : U32) → Π (b : U32) →
              Π (h : {lei a b ≡ wtrue : WBool}) → Le (toNat a) (toNat b) :=
            λ (a : U32) → λ (b : U32) → λ (h : {lei a b ≡ wtrue : WBool}) → wlink h
          """,
          """
          def Le : spec Π (m : Nat) → Π (n : Nat) → Type :=
            λ (m : Nat) → λ (n : Nat) → Unit
          def bad : evidence Π (a : U32) → Π (b : U32) →
              Π (h : Le (toNat a) (toNat b)) → {lei a b ≡ wtrue : WBool} :=
            λ (a : U32) → λ (b : U32) → λ (h : Le (toNat a) (toNat b)) → wlink h
          """
        ] do
      assert {:error, msg} = check_src(bad_le)
      assert msg =~ "wlink expected the standard definition of Le"
    end

    # Locally binder-shadowed Le
    shadowed_le = """
    import "std:le.muro"
    def bad : evidence
        Π (Le : Π (_ : Nat) → Π (_ : Nat) → Type) →
        Π (a : U32) → Π (b : U32) →
        Π (h : {lei a b ≡ wtrue : WBool}) →
        Le (toNat a) (toNat b) :=
      λ (Le : Π (_ : Nat) → Π (_ : Nat) → Type) →
      λ (a : U32) → λ (b : U32) →
      λ (h : {lei a b ≡ wtrue : WBool}) →
        wlink h
    """

    assert {:error, shadow_msg} = check_src(shadowed_le)
    assert shadow_msg =~ "wlink does not prove this type"

    # Book-level declarations shadowing word comparison primitives or carriers
    for {shadow_decl, expected_name} <- [
          {"def lei : run Π (a : U32) → Π (b : U32) → WBool := λ (a : U32) → λ (b : U32) → wtrue",
           "lei"},
          {"def lti : run Π (a : U32) → Π (b : U32) → WBool := λ (a : U32) → λ (b : U32) → wtrue",
           "lti"},
          {"def eqi : run Π (a : U32) → Π (b : U32) → WBool := λ (a : U32) → λ (b : U32) → wtrue",
           "eqi"},
          {"def toNat : run Π (a : U32) → Nat := λ (a : U32) → 0", "toNat"},
          {"def U32 : spec Type := Nat", "U32"},
          {"data WBool : Type where\n  bTrue : WBool\n  bFalse : WBool", "WBool"}
        ] do
      op = if expected_name in ["lti", "eqi"], do: expected_name, else: "lei"

      goal =
        case op do
          "lei" -> "Le (toNat a) (toNat b)"
          "lti" -> "Le (suc (toNat a)) (toNat b)"
          "eqi" -> "{toNat a ≡ toNat b : Nat}"
        end

      src = """
      import "std:le.muro"
      #{shadow_decl}
      def bad : evidence Π (a : U32) → Π (b : U32) →
          Π (h : {#{op} a b ≡ wtrue : WBool}) → #{goal} :=
        λ (a : U32) → λ (b : U32) → λ (h : {#{op} a b ≡ wtrue : WBool}) → wlink h
      """

      assert {:error, msg} = check_src(src)
      assert msg =~ "wlink expected the standard definition of #{expected_name}"
    end

    # Spoofed user functions with the same signatures as lei / toNat
    for spoofed <- [
          """
          import "std:le.muro"
          def myLei : run Π (a : U32) → Π (b : U32) → WBool :=
            λ (a : U32) → λ (b : U32) → wtrue
          def bad : evidence Π (a : U32) → Π (b : U32) →
              Π (h : {myLei a b ≡ wtrue : WBool}) → Le (toNat a) (toNat b) :=
            λ (a : U32) → λ (b : U32) → λ (h : {myLei a b ≡ wtrue : WBool}) → wlink h
          """,
          """
          import "std:le.muro"
          def myToNat : run Π (a : U32) → Nat :=
            λ (a : U32) → 0
          def bad : evidence Π (a : U32) → Π (b : U32) →
              Π (h : {lei a b ≡ wtrue : WBool}) → Le (myToNat a) (myToNat b) :=
            λ (a : U32) → λ (b : U32) → λ (h : {lei a b ≡ wtrue : WBool}) → wlink h
          """
        ] do
      assert {:error, spoof_msg} = check_src(spoofed)
      assert spoof_msg =~ "wlink does not prove this type"
    end
  end

  test "Agree covers examples/word_order.muro and agrees with compiled Agda on accept and refuse books" do
    assert {:ok, book} = Load.file("examples/word_order.muro")
    full = Prelude.for_check(book)
    assert :ok = Agree.coverage(full)
    assert {:ok, sexpr} = Agree.signature(full)
    assert sexpr =~ "(word wlink "
    assert sexpr =~ "(word wle "
    assert sexpr =~ "(word wlt "
    assert sexpr =~ "(word weq "

    checker = "agda/_build/agree/Main"

    if File.exists?(checker) do
      dir = Path.join(System.tmp_dir!(), "muro_wlink_agree_#{System.unique_integer([:positive])}")
      File.mkdir_p!(dir)

      try do
        le_src = File.read!("lib/muro/std/le.muro")

        accept_path = Path.join(dir, "accept_widths.muro")

        File.write!(
          accept_path,
          le_src <>
            """

            def u8-ok : evidence Π (a : U8) → Π (b : U8) →
                Π (h : {lei a b ≡ wtrue : WBool}) → Le (toNat a) (toNat b) :=
              λ (a : U8) → λ (b : U8) → λ (h : {lei a b ≡ wtrue : WBool}) → wlink h

            def u64-ok : evidence Π (a : U64) → Π (b : U64) →
                Π (h : Le (suc (toNat a)) (toNat b)) → {lti a b ≡ wtrue : WBool} :=
              λ (a : U64) → λ (b : U64) → λ (h : Le (suc (toNat a)) (toNat b)) → wlink h
            """
        )

        refuse_books = [
          {"refuse_i64.muro",
           le_src <>
             """

             def bad : evidence Π (a : I64) → Π (b : I64) →
                 Π (h : {lei a b ≡ wtrue : WBool}) → Le (toNat a) (toNat b) :=
               λ (a : I64) → λ (b : I64) → λ (h : {lei a b ≡ wtrue : WBool}) → wlink h
             """},
          {"refuse_width.muro",
           le_src <>
             """

             def bad : evidence Π (a : U32) → Π (b : U32) →
                 Π (h : Le (toNat (asU8 a)) (toNat (asU8 b))) → {lei a b ≡ wtrue : WBool} :=
               λ (a : U32) → λ (b : U32) →
               λ (h : Le (toNat (asU8 a)) (toNat (asU8 b))) → wlink h
             """},
          {"refuse_swap.muro",
           le_src <>
             """

             def bad : evidence Π (a : U32) → Π (b : U32) →
                 Π (h : {lei a b ≡ wtrue : WBool}) → Le (toNat b) (toNat a) :=
               λ (a : U32) → λ (b : U32) → λ (h : {lei a b ≡ wtrue : WBool}) → wlink h
             """},
          {"refuse_off1.muro",
           le_src <>
             """

             def bad : evidence Π (a : U32) → Π (b : U32) →
                 Π (h : {lei a b ≡ wfalse : WBool}) → Le (toNat b) (toNat a) :=
               λ (a : U32) → λ (b : U32) → λ (h : {lei a b ≡ wfalse : WBool}) → wlink h
             """},
          {"refuse_redef_le.muro",
           """
           def Le : spec Π (m : Nat) → Π (n : Nat) → Type :=
             λ (m : Nat) → λ (n : Nat) → Unit
           def bad : evidence Π (a : U32) → Π (b : U32) →
               Π (h : {lei a b ≡ wtrue : WBool}) → Le (toNat a) (toNat b) :=
             λ (a : U32) → λ (b : U32) → λ (h : {lei a b ≡ wtrue : WBool}) → wlink h
           """},
          {"refuse_shadow_le.muro",
           le_src <>
             """

             def bad : evidence
                 Π (Le : Π (_ : Nat) → Π (_ : Nat) → Type) →
                 Π (a : U32) → Π (b : U32) →
                 Π (h : {lei a b ≡ wtrue : WBool}) → Le (toNat a) (toNat b) :=
               λ (Le : Π (_ : Nat) → Π (_ : Nat) → Type) →
               λ (a : U32) → λ (b : U32) →
               λ (h : {lei a b ≡ wtrue : WBool}) → wlink h
             """},
          {"refuse_shadow_lei.muro",
           le_src <>
             """

             def lei : run Π (a : U32) → Π (b : U32) → WBool :=
               λ (a : U32) → λ (b : U32) → wtrue
             def bad : evidence Π (a : U32) → Π (b : U32) →
                 Π (h : {lei a b ≡ wtrue : WBool}) → Le (toNat a) (toNat b) :=
               λ (a : U32) → λ (b : U32) → λ (h : {lei a b ≡ wtrue : WBool}) → wlink h
             """},
          {"refuse_shadow_tonat.muro",
           le_src <>
             """

             def toNat : run Π (a : U32) → Nat :=
               λ (a : U32) → 0
             def bad : evidence Π (a : U32) → Π (b : U32) →
                 Π (h : {lei a b ≡ wtrue : WBool}) → Le (toNat a) (toNat b) :=
               λ (a : U32) → λ (b : U32) → λ (h : {lei a b ≡ wtrue : WBool}) → wlink h
             """}
        ]

        refuse_paths =
          for {name, body} <- refuse_books do
            p = Path.join(dir, name)
            File.write!(p, body)
            p
          end

        all_paths = ["examples/word_order.muro", accept_path | refuse_paths]

        assert {:ok, text} =
                 Agree.run(
                   checker: checker,
                   paths: all_paths,
                   allow: "scripts/agda-agree/allow.txt",
                   jobs: 2
                 )

        assert text =~ "accept examples/word_order.muro\n"
        assert text =~ "10 books: 2 accept, 8 refuse, 0 not-covered, 0 mismatch, 0 bad\n"
      after
        File.rm_rf!(dir)
      end
    end
  end

  defp check_src(src) do
    dir = tmp("check")
    path = Path.join(dir, "book.muro")
    File.write!(path, src)
    Muro.check_file(path)
  end

  defp emit!(src, backend) do
    assert {:ok, out} = emit_result(src, backend)
    out
  end

  defp emit_result(src, backend) do
    dir = tmp(Atom.to_string(backend))
    path = Path.join(dir, "same.muro")
    File.write!(path, src)

    case backend do
      :elixir ->
        Muro.emit_file(path, Same)

      :c ->
        with {:ok, files} <- Muro.emit_c(path, nif: false) do
          {:ok, files |> Enum.sort() |> Enum.map_join("\n", &File.read!/1)}
        end

      :rust ->
        with {:ok, files} <- Muro.emit_rust(path) do
          {:ok, files |> Enum.map_join("\n", &File.read!/1)}
        end

      :zig ->
        with {:ok, files} <- Muro.emit_zig(path) do
          {:ok, files |> Enum.map_join("\n", &File.read!/1)}
        end

      :js ->
        with {:ok, files} <- Muro.emit_js(path) do
          {:ok, files |> Enum.sort() |> Enum.map_join("\n", &File.read!/1)}
        end

      :asm ->
        with {:ok, files} <- Muro.emit_asm(path) do
          {:ok, files |> Enum.map_join("\n", &File.read!/1)}
        end

      :mbi ->
        with {:ok, files} <- Muro.emit_mbi(path) do
          {:ok, files |> Enum.map_join(&File.read!/1)}
        end
    end
  end

  defp tmp(kind) do
    dir = Path.join(System.tmp_dir!(), "muro_wlink_#{kind}_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
