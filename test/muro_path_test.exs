defmodule Muro.PathTest do
  use ExUnit.Case, async: true

  alias Muro.{Agree, Ast, Axiom, Check, Grade, Load, Parser, Prelude}

  defp check_src(src) do
    with {:ok, book} <- Parser.parse(src) do
      book |> Prelude.for_check() |> Check.check_sig()
    end
  end

  test "std:path.muro and examples/path_funext.muro check with no axioms" do
    assert Muro.check_file("lib/muro/std/path.muro") == :ok
    assert Muro.check_file("examples/path_funext.muro") == :ok
    assert {:ok, book} = Load.file("examples/path_funext.muro")
    assert {:ok, db} = Ast.book_to_db(Prelude.for_check(book))
    assert Axiom.report(db) == {:ok, []}
  end

  test "emit omits path evidence and compiles only run definitions" do
    assert {:ok, elixir_src} = Muro.emit_file("examples/path_funext.muro", Muro.PathFunextOut)
    assert elixir_src =~ "def doubleAdd("
    assert elixir_src =~ "def doubleRec("
    assert elixir_src =~ "defp twice("
    refute elixir_src =~ "double_ext"
    refute elixir_src =~ "funext"
    refute elixir_src =~ "reflP"

    assert {:ok, book} = Load.file("examples/path_funext.muro")
    emit_book = book |> Prelude.for_emit() |> Grade.erase_book()
    assert {:ok, rust_src} = Muro.Emit.Rust.render(emit_book, "path_funext")
    assert rust_src =~ "doubleAdd"
    assert rust_src =~ "doubleRec"
    refute rust_src =~ "double_ext"
    refute rust_src =~ "double-ext"
  end

  test "interval reversal and path beta reduce judgmentally" do
    valid = """
    def const7 : evidence {7 ≡ 7 : (_ : I) → Nat} :=
      λ (_ : I) → 7

    def at-i0 : spec Nat := const7 @ i0
    def at-i1 : spec Nat := const7 @ i1
    def at-not-i0 : spec Nat := const7 @ ~i0
    def at-not-i1 : spec Nat := const7 @ ~i1
    def at-not-not-i0 : spec Nat := const7 @ ~~i0

    def eq-i0 : evidence {at-i0 ≡ 7 : Nat} := refl
    def eq-i1 : evidence {at-i1 ≡ 7 : Nat} := refl
    def eq-not-i0 : evidence {at-not-i0 ≡ 7 : Nat} := refl
    def eq-not-i1 : evidence {at-not-i1 ≡ 7 : Nat} := refl
    def eq-not-not-i0 : evidence {at-not-not-i0 ≡ 7 : Nat} := refl

    def invol-refl : evidence
      {(λ (i : I) → const7 @ ~i) ≡ const7 : (_ : I) → {7 ≡ 7 : (_ : I) → Nat}} :=
      λ (_ : I) → λ (_ : I) → 7
    """

    assert check_src(valid) == :ok
  end

  test "dependent funextD over indexed Vec family and 2D square transposition" do
    src = """
    data Vec (A : Type) : Nat → Type where
      vnil : Vec A 0
      vcons : Π (-n : Nat) → A → Vec A n → Vec A (suc n)

    def repA : run Π (n : Nat) → Vec Nat n :=
      λ (n : Nat) →
        match n motive (λ k → Vec Nat k)
          | 0 => vnil
          | suc m => vcons m 0 (repA m)

    def repB : run Π (n : Nat) → Vec Nat n :=
      λ (n : Nat) →
        match n motive (λ k → Vec Nat k)
          | 0 => vnil
          | suc m => vcons m (plus 0 0) (repB m)

    def rep-eq : evidence Π (n : Nat) → {repA n ≡ repB n : Vec Nat n} :=
      λ (n : Nat) →
        match n motive (λ k → {repA k ≡ repB k : Vec Nat k})
          | 0 => refl
          | suc m =>
            rewrite rep-eq m motive (λ v → {vcons m 0 v ≡ vcons m 0 (repB m) : Vec Nat (suc m)}) in
            refl

    def rep-path : evidence Π (n : Nat) → {repA n ≡ repB n : (_ : I) → Vec Nat n} :=
      λ (n : Nat) →
        match n motive (λ k → {repA k ≡ repB k : (_ : I) → Vec Nat k})
          | 0 => λ (_ : I) → vnil
          | suc m =>
            rewrite sym (Vec Nat (suc m)) (repA (suc m)) (repB (suc m)) (rep-eq (suc m))
              motive (λ v → {repA (suc m) ≡ v : (_ : I) → Vec Nat (suc m)}) in
            (λ (_ : I) → repA (suc m))

    def rep-ext : evidence
      {(λ (n : Nat) → repA n) ≡ (λ (n : Nat) → repB n) :
        (_ : I) → Π (n : Nat) → Vec Nat n} :=
      λ (i : I) → λ (n : Nat) → rep-path n @ i

    def flip-loop-square : evidence
      Π (-A : Type) → Π (-x : A) →
      Π (s : {(λ (_ : I) → x) ≡ (λ (_ : I) → x) : (_ : I) → {x ≡ x : (_ : I) → A}}) →
      {(λ (_ : I) → x) ≡ (λ (_ : I) → x) : (_ : I) → {x ≡ x : (_ : I) → A}} :=
      λ (-A : Type) → λ (-x : A) →
      λ (s : {(λ (_ : I) → x) ≡ (λ (_ : I) → x) : (_ : I) → {x ≡ x : (_ : I) → A}}) →
        λ (i : I) → λ (j : I) → s @ j @ i
    """

    assert check_src(src) == :ok
  end

  test "hole inside path abstraction prints interval binder in context" do
    src = """
    def unfinished : evidence {0 ≡ 0 : (_ : I) → Nat} :=
      λ (i : I) → ?
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "unsolved hole"
    assert msg =~ "expected: Nat"
    assert msg =~ "i : I"
  end

  test "Agree serializes path terms into Agda s-expressions" do
    {:ok, std_src} = Muro.Std.source("path.muro")
    {:ok, book} = Parser.parse(std_src)
    full = Prelude.for_check(book)

    assert :ok = Agree.coverage(full)
    assert {:ok, sexpr} = Agree.signature(full)
    assert sexpr =~ "(pathp "
    assert sexpr =~ "(plam "
    assert sexpr =~ "(papp "
    assert sexpr =~ "(inot "

    checker = "agda/_build/agree/Main"

    if File.exists?(checker) do
      assert {:ok, text} =
               Agree.run(
                 checker: checker,
                 paths: ["lib/muro/std/path.muro", "examples/path_funext.muro"],
                 allow: "scripts/agda-agree/allow.txt"
               )

      assert text =~ "accept lib/muro/std/path.muro\n"
      assert text =~ "accept examples/path_funext.muro\n"
      assert text =~ "2 books: 2 accept, 0 refuse, 0 not-covered, 0 mismatch, 0 bad\n"
    end
  end

  describe "mode wall and interval sort refusals" do
    test "refuses path type as a run definition type" do
      src = """
      def bad : run {0 ≡ 0 : (_ : I) → Nat} :=
        λ (_ : I) → 0
      """

      assert {:error, msg} = check_src(src)
      assert msg =~ "no promotion: a run definition has a spec type"
    end

    test "refuses path abstraction, path application, and interval terms in run mode" do
      plam_run = """
      def bad : run Π (-p : {0 ≡ 0 : (_ : I) → Nat}) → Nat :=
        λ (-p : {0 ≡ 0 : (_ : I) → Nat}) →
          match 0 motive (λ _ → Nat)
            | 0 => 0
            | suc _ => 0
      """

      # An unread erased path argument on a run definition is allowed:
      assert check_src(plam_run) == :ok

      read_erased = """
      def bad : run Π (-p : {0 ≡ 0 : (_ : I) → Nat}) → Nat :=
        λ (-p : {0 ≡ 0 : (_ : I) → Nat}) → p @ i0
      """

      assert {:error, msg} = check_src(read_erased)
      assert msg =~ "no promotion: path application in run mode"

      live_path_in_run = """
      def bad : run Π (p : {0 ≡ 0 : (_ : I) → Nat}) → Nat :=
        λ (p : {0 ≡ 0 : (_ : I) → Nat}) → p @ i0
      """

      assert {:error, msg} = check_src(live_path_in_run)
      assert msg =~ "no promotion: path application in run mode"

      i0_in_run = """
      def takeI : run Π (-x : Unit) → Nat :=
        λ (-x : Unit) → 0

      def bad : run Nat :=
        let (a, b) = (i0, 0) in b
      """

      assert {:error, msg} = check_src(i0_in_run)
      assert msg =~ "no promotion: i0 in run mode"

      i1_in_run = """
      def bad : run Nat :=
        let (a, b) = (i1, 0) in b
      """

      assert {:error, msg} = check_src(i1_in_run)
      assert msg =~ "no promotion: i1 in run mode"

      inot_in_run = """
      def bad : run Nat :=
        let (a, b) = (~i0, 0) in b
      """

      assert {:error, msg} = check_src(inot_in_run)
      assert msg =~ "no promotion: interval reversal in run mode"

      ann_plam_in_run = [
        %{
          name: "bad",
          mode: :run,
          type: :nat,
          body:
            {:letp, {:pair, {:ann, {:plam, "i", :ze}, {:pathp, "_", :nat, :ze, :ze}}, :ze}, "p",
             "n", {:var, "n"}}
        }
      ]

      assert {:error, msg} = Check.check_sig(ann_plam_in_run)
      assert msg =~ "no promotion: path abstraction in run mode"
    end

    test "refuses path type former and interval sort in evidence body" do
      path_in_evid = """
      def bad : evidence Type :=
        {0 ≡ 0 : (_ : I) → Nat}
      """

      assert {:error, msg} = check_src(path_in_evid)
      assert msg =~ "no promotion"

      ivl_in_evid = """
      def bad : evidence Type := I
      """

      assert {:error, msg} = check_src(ivl_in_evid)
      assert msg =~ "no promotion"
    end

    test "refuses I as a small type, Pi domain, ordinary lambda domain, identity sort, or data field" do
      i_as_type = """
      def bad : spec Type := I
      """

      assert {:error, msg} = check_src(i_as_type)
      assert msg =~ "I is the interval, not a type"

      pi_over_i = """
      def bad : spec Type := Π (i : I) → Nat
      """

      assert {:error, msg} = check_src(pi_over_i)
      assert msg =~ "I is the interval, not a type"

      erased_lam_over_i = """
      def bad : evidence {0 ≡ 0 : (_ : I) → Nat} :=
        λ (-i : I) → 0
      """

      assert {:error, msg} = check_src(erased_lam_over_i)
      assert msg =~ "I is the interval, not a type"

      idt_over_i = """
      def bad : spec Type := {i0 ≡ i1 : I}
      """

      assert {:error, msg} = check_src(idt_over_i)
      assert msg =~ "I is the interval, not a type"

      path_over_i = """
      def bad : spec Type := {i0 ≡ i1 : (_ : I) → I}
      """

      assert {:error, msg} = check_src(path_over_i)
      assert msg =~ "I is the interval, not a type"

      data_with_i = """
      data Bad : Type where
        mk : I → Bad
      """

      assert {:error, msg} = check_src(data_with_i)
      assert msg =~ "I is the interval, not a type"
    end

    test "refuses endpoint mismatches, unannotated path abstraction, non-path @, and F32 paths" do
      bad_end = """
      def bad : evidence {0 ≡ 1 : (_ : I) → Nat} :=
        λ (_ : I) → 0
      """

      assert {:error, msg} = check_src(bad_end)
      assert msg =~ "cannot convert 0 ≁ suc(0)"

      flipped_end = """
      def bad : evidence Π (-A : Type) → Π (-x : A) → Π (-y : A) →
                         Π (p : {x ≡ y : (_ : I) → A}) →
                         {y ≡ x : (_ : I) → A} :=
        λ (-A : Type) → λ (-x : A) → λ (-y : A) →
        λ (p : {x ≡ y : (_ : I) → A}) →
          λ (i : I) → p @ i
      """

      assert {:error, msg} = check_src(flipped_end)
      assert msg =~ "cannot convert"

      infer_plam = """
      def bad : evidence Nat :=
        let (p, n) = (λ (i : I) → 0, 0) in n
      """

      assert {:error, msg} = check_src(infer_plam)
      assert msg =~ "path abstraction requires an expected path type"

      non_path_app = """
      def bad : evidence Nat := 0 @ i0
      """

      assert {:error, msg} = check_src(non_path_app)
      assert msg =~ "expected path type, got Nat"

      non_ivl_arg = """
      def bad : evidence Π (p : {0 ≡ 0 : (_ : I) → Nat}) → Nat :=
        λ (p : {0 ≡ 0 : (_ : I) → Nat}) → p @ 0
      """

      assert {:error, msg} = check_src(non_ivl_arg)
      assert msg =~ "cannot convert Nat ≁ I"

      f32_path = """
      def bad : spec Type := {f32 0.0 ≡ f32 0.0 : (_ : I) → F32}
      """

      assert {:error, msg} = check_src(f32_path)
      assert msg =~ "kernel identity is not defined on F32"
    end

    test "enforces affinity inside path abstractions" do
      dup_affine = """
      def bad : evidence Π (A : Type) → Π (x : A) →
                         {(x, x) ≡ (x, x) : (_ : I) → A × A} :=
        λ (A : Type) → λ (x : A) →
          λ (_ : I) → (x, x)
      """

      assert {:error, msg} = check_src(dup_affine)
      assert msg =~ "affine"
    end
  end

  describe "backward compatibility with I, i0, i1, and bisim ~" do
    test "declared constructor I and bound variables i0, i1 continue to work" do
      src = """
      data MyBit : Type where
        O : MyBit
        I : MyBit

      def flipBit : run Π (b : MyBit) → MyBit :=
        λ (b : MyBit) →
          match b motive (λ _ → MyBit)
            | O => I
            | I => O

      def sumIdx : run Π (i0 : Nat) → Π (i1 : Nat) → Nat :=
        λ (i0 : Nat) → λ (i1 : Nat) → plus i0 i1

      def flip-I : evidence {flipBit I ≡ O : MyBit} := refl
      def sum-23 : evidence {sumIdx 2 3 ≡ 5 : Nat} := refl
      """

      assert check_src(src) == :ok
      assert Muro.check_file("lib/muro/std/suc_bin.muro") == :ok
      assert Muro.check_file("examples/bisim.muro") == :ok
    end
  end
end
