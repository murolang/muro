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

  test "path beta reduces judgmentally at i0 and i1" do
    valid = """
    def const7 : evidence {7 ≡ 7 : (_ : I) → Nat} :=
      λ (_ : I) → 7

    def at-i0 : spec Nat := const7 @ i0
    def at-i1 : spec Nat := const7 @ i1

    def eq-i0 : evidence {at-i0 ≡ 7 : Nat} := refl
    def eq-i1 : evidence {at-i1 ≡ 7 : Nat} := refl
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
    assert sexpr =~ "(hcom "
    assert sexpr =~ "(trunc "
    assert sexpr =~ "(tinc "
    assert sexpr =~ "(tsquash "
    assert sexpr =~ "(trec "
    assert sexpr =~ "(quot "
    assert sexpr =~ "(qcls "
    assert sexpr =~ "(qeq "
    assert sexpr =~ "(qsquash "
    assert sexpr =~ "(qind "
    assert sexpr =~ "(pdiscr "
    assert sexpr =~ "(munit "

    checker = "agda/_build/agree/Main"

    if File.exists?(checker) do
      assert {:ok, text} =
               Agree.run(
                 checker: checker,
                 paths: [
                   "lib/muro/std/path.muro",
                   "examples/path_funext.muro",
                   "examples/path_quot_bag.muro",
                   "examples/path_quot_tower.muro"
                 ],
                 allow: "scripts/agda-agree/allow.txt"
               )

      assert text =~ "accept lib/muro/std/path.muro\n"
      assert text =~ "accept examples/path_funext.muro\n"
      assert text =~ "accept examples/path_quot_bag.muro\n"
      assert text =~ "accept examples/path_quot_tower.muro\n"
      assert text =~ "4 books: 4 accept, 0 refuse, 0 not-covered, 0 mismatch, 0 bad\n"

      refuse_dir = System.tmp_dir!()
      uid = System.unique_integer([:positive])

      refuse_cases = [
        {"muro_path_large_#{uid}.muro", "def bad : spec Type := {Nat ≡ Nat : (_ : I) → Type}\n"},
        {"muro_path_lam_ivl_#{uid}.muro", "def bad : evidence Nat := (λ (x : Nat) → i0) 0\n"},
        {"muro_path_pair_ivl_#{uid}.muro",
         "def bad : evidence Nat := let (a, b) = (i0, i1) in 0\n"},
        {"muro_coe_run_#{uid}.muro", "def bad : run Nat := coe i0 i1 (λ _ → Nat) 0\n"},
        {"muro_coe_idt_#{uid}.muro",
         "def bad : evidence {0 ≡ 0 : Nat} := coe i0 i1 (λ _ → {0 ≡ 0 : Nat}) refl\n"},
        {"muro_hcom_mismatch_#{uid}.muro",
         "def bad : evidence Nat := hcom i0 i1 (λ _ → Nat) i0 (λ _ → 1) (λ _ → 0) (λ _ → 0)\n"},
        {"muro_trunc_evid_#{uid}.muro", "def bad : evidence Type := Trunc Nat\n"},
        {"muro_trec_run_#{uid}.muro",
         "def bad : run Nat := trec Nat Nat (λ (x : Nat) → λ (y : Nat) → λ (_ : I) → x) (λ (n : Nat) → n) (tinc 0)\n"},
        {"muro_coe_erased_pi_#{uid}.muro",
         "def bad : evidence Π (-n : Nat) → Nat := coe i0 i1 (λ _ → Π (-n : Nat) → Nat) (λ (-n : Nat) → 0)\n"},
        {"muro_coe_affine_pi_dup_#{uid}.muro",
         "def bad : evidence Π (f : Π (x : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) → Π (x : Nat) → {tinc 0 ≡ tinc x : (_ : I) → Trunc Nat} := λ (f : Π (x : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) → coe i0 i1 (λ (i : I) → Π (x : Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc x) i : (_ : I) → Trunc Nat}) f\n"},
        {"muro_coe_affine_pi_reuse_end_#{uid}.muro",
         "def bad : evidence Π (f : Π (x : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) → Π (x : Nat) → {tinc 0 ≡ tinc ((λ (+h : Nat → Nat) → plus (h 0) (h 1)) (λ (u : Nat) → x)) : (_ : I) → Trunc Nat} := λ (f : Π (x : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) → coe i0 i1 (λ (i : I) → Π (x : Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc ((λ (+h : Nat → Nat) → plus (h 0) (h 1)) (λ (u : Nat) → x))) i : (_ : I) → Trunc Nat}) f\n"},
        {"muro_coe_reuse_pi_dom_dup_#{uid}.muro",
         "def bad : evidence Π (z : Trunc Nat) → Π (+g : Π (u : Nat) → {tinc 0 ≡ z : (_ : I) → Trunc Nat}) → Trunc Nat × Trunc Nat := λ (z : Trunc Nat) → coe i0 i1 (λ (i : I) → Π (+g : Π (u : Nat) → {tinc 0 ≡ tsquash (tinc 0) z i : (_ : I) → Trunc Nat}) → Trunc Nat × Trunc Nat) (λ (+g : Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) → (g 0 @ i1, g 0 @ i1))\n"},
        {"muro_coe_reuse_pi_prod_dom_dup_#{uid}.muro",
         "def bad : evidence Π (z : Trunc Nat) → Π (+p : (Π (u : Nat) → {tinc 0 ≡ z : (_ : I) → Trunc Nat}) × Nat) → Trunc Nat × Trunc Nat := λ (z : Trunc Nat) → coe i0 i1 (λ (i : I) → Π (+p : (Π (u : Nat) → {tinc 0 ≡ tsquash (tinc 0) z i : (_ : I) → Trunc Nat}) × Nat) → Trunc Nat × Trunc Nat) (λ (+p : (Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) × Nat) → (fst p 0 @ i1, fst p 0 @ i1))\n"},
        {"muro_coe_path_erased_end_#{uid}.muro",
         "def bad : evidence Π (-y : Nat) → {tinc 0 ≡ tinc y : (_ : I) → Trunc Nat} := λ (-y : Nat) → coe i0 i1 (λ (i : I) → {tinc 0 ≡ tsquash (tinc 0) (tinc y) i : (_ : I) → Trunc Nat}) (λ (_ : I) → tinc 0)\n"},
        {"muro_coe_stream_#{uid}.muro",
         "def bad : evidence Π (s : Stream Nat) → Stream Nat := λ (s : Stream Nat) → coe i0 i1 (λ _ → Stream Nat) s\n"},
        {"muro_trec_nonprop_#{uid}.muro",
         "def bad : evidence Nat := trec Nat Nat (λ (x : Nat) → λ (y : Nat) → λ (_ : I) → x) (λ (n : Nat) → n) (tinc 0)\n"},
        {"muro_trunc_pos_#{uid}.muro", "data Bad : Type where\n  mkBad : Trunc Bad → Bad\n"},
        {"muro_quot_evid_#{uid}.muro",
         "def bad : evidence Type := Quot Nat (λ (_ : Nat) → λ (_ : Nat) → Unit)\n"},
        {"muro_qind_run_#{uid}.muro",
         "def bad : run Nat := qind Nat (λ (_ : Nat) → λ (_ : Nat) → Unit) (λ (_ : Quot Nat (λ (_ : Nat) → λ (_ : Nat) → Unit)) → Nat) (λ (_ : Quot Nat (λ (_ : Nat) → λ (_ : Nat) → Unit)) → λ (x : Nat) → λ (y : Nat) → λ (p : {x ≡ y : (_ : I) → Nat}) → λ (q : {x ≡ y : (_ : I) → Nat}) → λ (_ : I) → λ (j : I) → p @ j) (λ (n : Nat) → n) (λ (a : Nat) → λ (b : Nat) → λ (_ : Unit) → λ (_ : I) → a) (qcls 0)\n"},
        {"muro_coe_quot_#{uid}.muro",
         "def bad : evidence Quot Nat (λ (_ : Nat) → λ (_ : Nat) → Unit) := coe i0 i1 (λ _ → Quot Nat (λ (_ : Nat) → λ (_ : Nat) → Unit)) (qcls 0)\n"},
        {"muro_qsquash_nat_#{uid}.muro",
         "def bad : evidence {0 ≡ 0 : (_ : I) → Nat} := qsquash (λ (_ : I) → 0) (λ (_ : I) → 0) i0\n"},
        {"muro_quot_pos_#{uid}.muro",
         "data Bad : Type where\n  mkBad : Quot Nat (λ (_ : Nat) → λ (_ : Nat) → Bad) → Bad\n"},
        {"muro_pdiscr_run_#{uid}.muro",
         "def bad : run Π (p : {0 ≡ 1 : (_ : I) → Nat}) → Empty := λ (p : {0 ≡ 1 : (_ : I) → Nat}) → pdiscr 0 p\n"},
        {"muro_pdiscr_same_#{uid}.muro",
         "def bad : evidence Empty := pdiscr 0 (λ (_ : I) → 1)\n"},
        {"muro_pdiscr_nonnat_#{uid}.muro",
         "def bad : evidence Empty := pdiscr tt (λ (_ : I) → 0)\n"},
        {"muro_pdiscr_dup_#{uid}.muro",
         "def bad : evidence Π (p : {0 ≡ 1 : (_ : I) → Nat}) → Empty × {0 ≡ 1 : (_ : I) → Nat} := λ (p : {0 ≡ 1 : (_ : I) → Nat}) → (pdiscr 0 p, p)\n"}
      ]

      try do
        for {name, body} <- refuse_cases do
          File.write!(Path.join(refuse_dir, name), body)
        end

        assert {:ok, refuse_text} =
                 Agree.run(
                   root: refuse_dir,
                   checker: Path.expand(checker),
                   paths: Enum.map(refuse_cases, &elem(&1, 0)),
                   allow: Path.expand("scripts/agda-agree/allow.txt")
                 )

        for {name, _} <- refuse_cases do
          assert refuse_text =~ "refuse #{name}\n"
        end

        assert refuse_text =~ "26 books: 0 accept, 26 refuse, 0 not-covered, 0 mismatch, 0 bad\n"

        qsquash_reducible = "muro_qsquash_reducible_#{uid}.muro"

        File.write!(
          Path.join(refuse_dir, qsquash_reducible),
          """
          def R0 : spec Nat → Nat → Type := λ (_ : Nat) → λ (_ : Nat) → Unit
          def ConstQ : spec Π (_ : Nat) → Type := λ (_ : Nat) → Quot Nat R0
          def ok : evidence
            Π (line : {0 ≡ 0 : (_ : I) → Nat}) →
            Π (p : {qcls 0 ≡ qcls 0 : (i : I) → ConstQ (line @ i)}) →
            Π (q : {qcls 0 ≡ qcls 0 : (i : I) → ConstQ (line @ i)}) →
            {qcls 0 ≡ qcls 0 : (i : I) → ConstQ (line @ i)} :=
            λ (line : {0 ≡ 0 : (_ : I) → Nat}) →
            λ (p : {qcls 0 ≡ qcls 0 : (i : I) → ConstQ (line @ i)}) →
            λ (q : {qcls 0 ≡ qcls 0 : (i : I) → ConstQ (line @ i)}) →
              qsquash p q i0
          """
        )

        assert {:ok, accept_text} =
                 Agree.run(
                   root: refuse_dir,
                   checker: Path.expand(checker),
                   paths: [qsquash_reducible],
                   allow: Path.expand("scripts/agda-agree/allow.txt")
                 )

        assert accept_text =~ "accept #{qsquash_reducible}\n"
        assert accept_text =~ "1 books: 1 accept, 0 refuse, 0 not-covered, 0 mismatch, 0 bad\n"
      after
        File.rm(Path.join(refuse_dir, "muro_qsquash_reducible_#{uid}.muro"))

        for {name, _} <- refuse_cases do
          File.rm(Path.join(refuse_dir, name))
        end
      end
    end
  end

  test "Cartesian coe and hcom compute judgmentally and round-trip Print.term" do
    {:ok, path_std} = Muro.Std.source("path.muro")

    src =
      path_std <>
        "\n" <>
        """
            data Flag : Type where
              yes : Flag
              no : Flag

        def coe-refl0 : evidence Π (n : Nat) → {coe i0 i0 (λ _ → Nat) n ≡ n : Nat} :=
          λ (n : Nat) → refl

        def coe-refl1 : evidence Π (n : Nat) → {coe i1 i1 (λ _ → Nat) n ≡ n : Nat} :=
          λ (n : Nat) → refl

        def coe-data : evidence {coe i0 i1 (λ _ → Flag) yes ≡ yes : Flag} :=
          refl

        def coe-prod : evidence {coe i0 i1 (λ _ → Nat × Flag) (7, yes) ≡ (7, yes) : Nat × Flag} :=
          refl

        def coe-fun : evidence
          {coe i0 i1 (λ _ → Π (+n : Nat) → Nat × Nat) (λ (+n : Nat) → (n, suc n)) 5 ≡ (5, 6) : Nat × Nat} :=
          refl

        def coe-trunc : evidence
          {coe i0 i1 (λ _ → Trunc Flag) (tinc yes) ≡ tinc yes : Trunc Flag} :=
          refl

        def coe-trunc-rev : evidence
          {coe i1 i0 (λ _ → Trunc Flag) (tinc yes) ≡ tinc yes : Trunc Flag} :=
          refl

        def coe-path : evidence
          {coe i0 i1 (λ _ → {5 ≡ 5 : (_ : I) → Nat}) (reflP Nat 5) @ i1 ≡ 5 : Nat} :=
          refl

        def coe-path-rev : evidence
          {coe i1 i0 (λ _ → {5 ≡ 5 : (_ : I) → Nat}) (reflP Nat 5) @ i0 ≡ 5 : Nat} :=
          refl

        def coe-path-rev-dep : evidence
          {coe i1 i0 (λ (i : I) → {tinc 0 ≡ tsquash (tinc 0) (tinc 1) i : (_ : I) → Trunc Nat})
             (λ (j : I) → tsquash (tinc 0) (tinc 1) j) @ i1 ≡ tinc 0 : Trunc Nat} :=
          refl

        def coe-nested-trunc-path : evidence
          {coe i0 i1 (λ _ → Trunc {5 ≡ 5 : (_ : I) → Nat}) (tinc (reflP Nat 5)) ≡
           tinc (coe i0 i1 (λ _ → {5 ≡ 5 : (_ : I) → Nat}) (reflP Nat 5)) :
             Trunc {5 ≡ 5 : (_ : I) → Nat}} :=
          refl

        def coe-nested-trunc-path-rev : evidence
          Trunc {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat} :=
          coe i1 i0
            (λ (i : I) → Trunc {tinc 0 ≡ tsquash (tinc 0) (tinc 1) i : (_ : I) → Trunc Nat})
            (tinc (λ (j : I) → tsquash (tinc 0) (tinc 1) j))

        def coe-2d-pathP-fwd : evidence
          {(λ (k : I) → tsquash (tinc 1) (tinc 0) k) ≡
           (λ (k : I) → tsquash (tinc 1) (tinc 2) k) :
             (j : I) → {tinc 1 ≡ tsquash (tinc 0) (tinc 2) j : (_ : I) → Trunc Nat}} :=
          coe i0 i1
            (λ (i : I) →
              {(λ (k : I) → tsquash (tsquash (tinc 0) (tinc 1) i) (tinc 0) k) ≡
               (λ (k : I) → tsquash (tsquash (tinc 0) (tinc 1) i) (tinc 2) k) :
                 (j : I) → {tsquash (tinc 0) (tinc 1) i ≡ tsquash (tinc 0) (tinc 2) j : (_ : I) → Trunc Nat}})
            (λ (j : I) → λ (k : I) → tsquash (tinc 0) (tsquash (tinc 0) (tinc 2) j) k)

        def coe-2d-pathP-rev : evidence
          {(λ (k : I) → tsquash (tinc 0) (tinc 0) k) ≡
           (λ (k : I) → tsquash (tinc 0) (tinc 2) k) :
             (j : I) → {tinc 0 ≡ tsquash (tinc 0) (tinc 2) j : (_ : I) → Trunc Nat}} :=
          coe i1 i0
            (λ (i : I) →
              {(λ (k : I) → tsquash (tsquash (tinc 0) (tinc 1) i) (tinc 0) k) ≡
               (λ (k : I) → tsquash (tsquash (tinc 0) (tinc 1) i) (tinc 2) k) :
                 (j : I) → {tsquash (tinc 0) (tinc 1) i ≡ tsquash (tinc 0) (tinc 2) j : (_ : I) → Trunc Nat}})
            (λ (j : I) → λ (k : I) → tsquash (tinc 1) (tsquash (tinc 0) (tinc 2) j) k)

        def coe-trunc-tsquash-0 : evidence
          {coe i0 i1 (λ _ → Trunc Nat) (tsquash (tinc 0) (tinc 1) i0) ≡ tinc 0 : Trunc Nat} :=
          refl

        def coe-trunc-tsquash-1 : evidence
          {coe i0 i1 (λ _ → Trunc Nat) (tsquash (tinc 0) (tinc 1) i1) ≡ tinc 1 : Trunc Nat} :=
          refl

        def coe-trunc-tsquash-rev-0 : evidence
          {coe i1 i0 (λ _ → Trunc Nat) (tsquash (tinc 0) (tinc 1) i0) ≡ tinc 0 : Trunc Nat} :=
          refl

        def coe-trunc-tsquash-rev-1 : evidence
          {coe i1 i0 (λ _ → Trunc Nat) (tsquash (tinc 0) (tinc 1) i1) ≡ tinc 1 : Trunc Nat} :=
          refl

        def coe-trunc-tsquash-open : evidence {tinc 0 ≡ tinc 1 : (_ : I) → Trunc Nat} :=
          λ (r : I) → coe i0 i1 (λ _ → Trunc Nat) (tsquash (tinc 0) (tinc 1) r)

        def coe-trunc-tsquash-open-rev : evidence {tinc 0 ≡ tinc 1 : (_ : I) → Trunc Nat} :=
          λ (r : I) → coe i1 i0 (λ _ → Trunc Nat) (tsquash (tinc 0) (tinc 1) r)

        def coe-trunc-dep-tsquash-open : evidence
          {coe i0 i1
             (λ (i : I) → Trunc {tinc 0 ≡ tsquash (tinc 0) (tinc 1) i : (_ : I) → Trunc Nat})
             (tinc (λ (_ : I) → tinc 0)) ≡
           coe i0 i1
             (λ (i : I) → Trunc {tinc 0 ≡ tsquash (tinc 0) (tinc 1) i : (_ : I) → Trunc Nat})
             (tinc (λ (_ : I) → tinc 0)) :
             (_ : I) → Trunc {tinc 0 ≡ tinc 1 : (_ : I) → Trunc Nat}} :=
          λ (r : I) →
            coe i0 i1
              (λ (i : I) → Trunc {tinc 0 ≡ tsquash (tinc 0) (tinc 1) i : (_ : I) → Trunc Nat})
              (tsquash (tinc (λ (_ : I) → tinc 0)) (tinc (λ (_ : I) → tinc 0)) r)

        def flag-const-endo : evidence
          {(λ (j : I) → reflP Flag yes @ j) ≡ (λ (j : I) → reflP Flag yes @ j) :
            (_ : I) → {yes ≡ yes : (_ : I) → Flag}} :=
          constPathAt Flag yes yes
            (λ (-y : Flag) → λ (r : {yes ≡ y : (_ : I) → Flag}) → r)
            (reflP Flag yes)
            (reflP Flag yes)
            (reflP {yes ≡ yes : (_ : I) → Flag} (reflP Flag yes))

        def use-transP-sym-r : evidence
          {transP Flag yes yes yes (reflP Flag yes) (symP Flag yes yes (reflP Flag yes)) ≡
           reflP Flag yes :
             (_ : I) → {yes ≡ yes : (_ : I) → Flag}} :=
          transP_sym_r Flag yes yes (reflP Flag yes)

        def use-shiftP : evidence {yes ≡ yes : (_ : I) → Flag} :=
          shiftP Flag yes yes (reflP Flag yes)

        def use-shiftP-0 : evidence {use-shiftP @ i0 ≡ yes : Flag} :=
          refl

        def use-shiftP-1 : evidence {use-shiftP @ i1 ≡ yes : Flag} :=
          refl

        def use-singlPath : evidence
          {reflP Flag yes ≡ (λ (z : I) → reflP Flag yes @ z) :
            (m : I) → {yes ≡ shiftP Flag yes yes (reflP Flag yes) @ m : (_ : I) → Flag}} :=
          singlPath Flag yes yes (reflP Flag yes)

        def use-shiftP-inv : evidence
          {shiftP Flag yes yes (shiftP Flag yes yes (reflP Flag yes)) ≡
           (λ (j : I) → reflP Flag yes @ j) :
             (_ : I) → {yes ≡ yes : (_ : I) → Flag}} :=
          shiftP_inv Flag yes yes (reflP Flag yes)

        def use-pairPath : evidence {(3, yes) ≡ (3, yes) : (_ : I) → Nat × Flag} :=
          pairPath Nat Flag 3 3 yes yes (reflP Nat 3) (reflP Flag yes)

        def use-pairPath-0 : evidence {use-pairPath @ i0 ≡ (3, yes) : Nat × Flag} :=
          refl

        def use-pairPath2 : evidence
          {pairPath Nat Flag 3 3 yes yes (reflP Nat 3) (reflP Flag yes) ≡
           pairPath Nat Flag 3 3 yes yes (reflP Nat 3) (reflP Flag yes) :
             (_ : I) → {(3, yes) ≡ (3, yes) : (_ : I) → Nat × Flag}} :=
          pairPath2 Nat Flag 3 3 yes yes
            (reflP Nat 3) (reflP Nat 3) (reflP Flag yes) (reflP Flag yes)
            (reflP {3 ≡ 3 : (_ : I) → Nat} (reflP Nat 3))
            (reflP {yes ≡ yes : (_ : I) → Flag} (reflP Flag yes))

        def use-isContr : evidence isContr (Trunc Flag) :=
          (tinc yes, truncIsProp Flag)

        def use-emptyIsSet : evidence isSet Empty :=
          emptyIsSet

        def use-constPathIsSet : evidence isSet Empty :=
          constPathIsSet Empty
            (λ (-x : Empty) → λ (-y : Empty) → λ (p : {x ≡ y : (_ : I) → Empty}) → p)
            (λ (-x : Empty) → λ (-y : Empty) →
             λ (u : {x ≡ y : (_ : I) → Empty}) → λ (v : {x ≡ y : (_ : I) → Empty}) →
               matchEmpty (u @ i0) motive
                 (λ _ → {u ≡ v : (_ : I) → {x ≡ y : (_ : I) → Empty}}))

        def use-truncPathIsSet : evidence isSet Empty :=
          truncPathIsSet Empty
            (λ (-x : Empty) → λ (-y : Empty) →
             λ (e : Trunc {x ≡ y : (_ : I) → Empty}) →
               trec {x ≡ y : (_ : I) → Empty} {x ≡ y : (_ : I) → Empty}
                 (λ (u : {x ≡ y : (_ : I) → Empty}) → λ (v : {x ≡ y : (_ : I) → Empty}) →
                   matchEmpty (u @ i0) motive
                     (λ _ → {u ≡ v : (_ : I) → {x ≡ y : (_ : I) → Empty}}))
                 (λ (p : {x ≡ y : (_ : I) → Empty}) → p)
                 e)

        def coe-open-diag : evidence Π (-A : Type) → Π (x : Nat) →
          {coe i0 i0 (λ _ → Nat) x ≡ coe i1 i1 (λ _ → Nat) x : (_ : I) → Nat} :=
          λ (-A : Type) → λ (x : Nat) →
            λ (r : I) → coe r r (λ _ → Nat) x

        def sym-eval0 : evidence {symP Nat 2 2 (reflP Nat 2) @ i0 ≡ 2 : Nat} :=
          refl

        def sym-eval1 : evidence {symP Nat 2 2 (reflP Nat 2) @ i1 ≡ 2 : Nat} :=
          refl

        def trans-eval0 : evidence {transP Nat 4 4 4 (reflP Nat 4) (reflP Nat 4) @ i0 ≡ 4 : Nat} :=
          refl

        def trans-eval1 : evidence {transP Nat 4 4 4 (reflP Nat 4) (reflP Nat 4) @ i1 ≡ 4 : Nat} :=
          refl
        """

    assert check_src(src) == :ok

    {:ok, [d]} =
      Parser.parse(
        "def sample : spec Nat := hcom i0 i1 (λ (j : I) → Nat) i0 (λ (k : I) → coe i0 k (λ (i : I) → Nat) 0) (λ (k : I) → 0) (λ (j : I) → 0)\n"
      )

    {:ok, db_body} = Ast.to_db(d.body, [], Ast.book_scope([d]))
    printed = Muro.Print.term(db_body, [])
    {:ok, [d2]} = Parser.parse("def sample : spec Nat := " <> printed <> "\n")
    {:ok, db_body2} = Ast.to_db(d2.body, [], Ast.book_scope([d2]))
    assert db_body2 == db_body
  end

  test "coe and hcom enforce Kan fibrancy, mode wall, and tube-cap boundary agreement" do
    assert {:error, msg} =
             check_src("def bad : run Nat := coe i0 i1 (λ _ → Nat) 0\n")

    assert msg =~ "no promotion: coe in run mode"

    assert {:error, msg} =
             check_src(
               "def bad : run Nat := hcom i0 i1 (λ _ → Nat) i0 (λ _ → 0) (λ _ → 0) (λ _ → 0)\n"
             )

    assert msg =~ "no promotion: hcom in run mode"

    assert {:error, msg} =
             check_src(
               "def bad : evidence {0 ≡ 0 : Nat} := coe i0 i1 (λ _ → {0 ≡ 0 : Nat}) refl\n"
             )

    assert msg =~ "coe requires a Kan fibrant type family"

    assert {:error, msg} =
             check_src(
               "def bad : evidence Π (-n : Nat) → Nat := coe i0 i1 (λ _ → Π (-n : Nat) → Nat) (λ (-n : Nat) → 0)\n"
             )

    assert msg =~ "coe requires a Kan fibrant type family"

    assert {:error, msg} =
             check_src(
               "def bad : evidence Π (-y : Nat) → {tinc 0 ≡ tinc y : (_ : I) → Trunc Nat} := λ (-y : Nat) → coe i0 i1 (λ (i : I) → {tinc 0 ≡ tsquash (tinc 0) (tinc y) i : (_ : I) → Trunc Nat}) (λ (_ : I) → tinc 0)\n"
             )

    assert msg =~ "erased"

    assert check_src(
             "def ok-evid : evidence Π (y : Nat) → {tinc 0 ≡ tinc y : (_ : I) → Trunc Nat} := λ (y : Nat) → coe i0 i1 (λ (i : I) → {tinc 0 ≡ tsquash (tinc 0) (tinc y) i : (_ : I) → Trunc Nat}) (λ (_ : I) → tinc 0)\n"
           ) == :ok

    assert check_src(
             "def ok-spec : spec Π (-y : Nat) → {tinc 0 ≡ tinc y : (_ : I) → Trunc Nat} := λ (-y : Nat) → coe i0 i1 (λ (i : I) → {tinc 0 ≡ tsquash (tinc 0) (tinc y) i : (_ : I) → Trunc Nat}) (λ (_ : I) → tinc 0)\n"
           ) == :ok

    # Mode, use, and descent refusals inside check_kan on PathP endpoints.
    assert {:error, msg} =
             check_src("""
             def s0 : spec Nat := 0
             def bad : evidence {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat} :=
               coe i0 i1
                 (λ (i : I) → {tinc 0 ≡ tsquash (tinc s0) (tinc 0) i : (_ : I) → Trunc Nat})
                 (λ (_ : I) → tinc 0)
             """)

    assert msg =~ "no promotion"

    assert {:error, msg} =
             check_src("""
             def bad : evidence Π (x : Nat) → {tinc x ≡ tinc 0 : (_ : I) → Trunc Nat} :=
               λ (x : Nat) →
                 coe i0 i1
                   (λ (i : I) → {tinc x ≡ tsquash (tinc x) (tinc 0) i : (_ : I) → Trunc Nat})
                   (λ (_ : I) → tinc x)
             """)

    assert msg =~ "affine variable used twice"

    assert {:error, msg} =
             check_src("""
             def bad : evidence Π (x : Nat) → {tinc 0 ≡ tinc (plus x x) : (_ : I) → Trunc Nat} :=
               coe i0 i1
                 (λ (i : I) → Π (x : Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc (plus x x)) i : (_ : I) → Trunc Nat})
                 (λ (x : Nat) → λ (_ : I) → tinc 0)
             """)

    assert msg =~ "affine variable used twice"

    assert {:error, msg} =
             check_src("""
             def use-fn-twice : run Π (+f : Nat → Nat) → Nat := λ (+f : Nat → Nat) → plus (f 0) (f 1)
             def bad : evidence Π (f : Nat → Nat) → {tinc 0 ≡ tinc (use-fn-twice f) : (_ : I) → Trunc Nat} :=
               coe i0 i1
                 (λ (i : I) → Π (f : Nat → Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc (use-fn-twice f)) i : (_ : I) → Trunc Nat})
                 (λ (f : Nat → Nat) → λ (_ : I) → tinc 0)
             """)

    assert msg =~ "affine variable used as reusable"

    assert {:error, msg} =
             check_src("""
             def bad-rec : evidence Π (n : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat} :=
               λ (n : Nat) →
                 coe i0 i1
                   (λ (i : I) → {tinc 0 ≡ tsquash (tinc 0) (bad-rec n @ i0) i : (_ : I) → Trunc Nat})
                   (λ (_ : I) → tinc 0)
             """)

    assert msg =~ "does not descend"

    assert {:error, msg} =
             check_src(
               "def bad : evidence Π (-A : Type) → Π (x : A) → A := λ (-A : Type) → λ (x : A) → coe i0 i1 (λ _ → A) x\n"
             )

    assert msg =~ "coe requires a Kan fibrant type family"

    assert {:error, msg} =
             check_src(
               "def bad : evidence Nat := hcom i0 i1 (λ _ → Nat) i0 (λ _ → 1) (λ _ → 0) (λ _ → 0)\n"
             )

    assert msg != ""

    # Positivity must recurse into stuck coe and hcom terms inside constructor domains.
    assert {:error, msg} =
             check_src("""
             data BadCoe : Type where
               mk : Π (f : Π (-T : Type) → {0 ≡ 0 : (_ : I) → Nat}) →
                    Π (p : {(λ (i : I) → coe i i1 (λ _ → Nat) (f BadCoe @ i0))
                            ≡ (λ (i : I) → coe i i1 (λ _ → Nat) (f BadCoe @ i0))
                            : (_ : I) → {0 ≡ 0 : (_ : I) → Nat}}) → BadCoe
             """)

    assert msg =~ "strictly positive"

    assert {:error, msg} =
             check_src("""
             data BadHcom : Type where
               mk : Π (f : Π (-T : Type) → {0 ≡ 0 : (_ : I) → Nat}) →
                    Π (p : {(λ (i : I) → hcom i0 i (λ _ → Nat) i0 (λ _ → 0) (λ (k : I) → f BadHcom @ k) (λ _ → 0))
                            ≡ (λ (i : I) → hcom i0 i (λ _ → Nat) i0 (λ _ → 0) (λ (k : I) → f BadHcom @ k) (λ _ → 0))
                            : (_ : I) → {0 ≡ 0 : (_ : I) → Nat}}) → BadHcom
             """)

    assert msg =~ "strictly positive"

    # Mutual recursion discovery must see calls inside coe and hcom.
    assert {:error, msg} =
             check_src("""
             def f : evidence Nat → Empty :=
               λ (n : Nat) → hcom i0 i0 (λ _ → Empty) i0 (λ _ → g n) (λ _ → g n) (λ _ → g n)

             def g : evidence Nat → Empty :=
               λ (n : Nat) → f n
             """)

    assert msg =~ "does not descend"

    assert {:error, msg} =
             check_src("""
             def f : evidence Nat → Empty :=
               λ (n : Nat) → coe i0 i0 (λ _ → Empty) (g n)

             def g : evidence Nat → Empty :=
               λ (n : Nat) → f n
             """)

    assert msg =~ "does not descend"

    # dress_book and Muro.Agree.signature must support books combining mdata with coe and hcom.
    mdata_kan = """
    data Flag : Type where
      yes : Flag
      no : Flag

    def flip : run Flag → Flag :=
      λ (f : Flag) → match f motive (λ _ → Flag) | yes => no | no => yes

    def coe-flag : evidence {coe i0 i1 (λ _ → Flag) yes ≡ yes : Flag} := refl

    def hcom-flag : evidence {hcom i0 i1 (λ _ → Flag) i0 (λ _ → yes) (λ _ → yes) (λ _ → yes) ≡ yes : Flag} := refl
    """

    assert check_src(mdata_kan) == :ok
    {:ok, named_mdata} = Parser.parse(mdata_kan)
    {:ok, db_mdata} = Ast.book_to_db(named_mdata)
    assert {:ok, _dressed} = Check.dress_book(db_mdata)
    assert {:ok, sexpr} = Muro.Agree.signature(named_mdata)
    assert sexpr =~ "(coe "
    assert sexpr =~ "(hcom "

    # parse_ivl_line requires λ/lam and accepts only bare ident or unmarked `(x : I)`.
    assert {:ok, _} =
             Parser.parse("def ok : evidence Nat := coe i0 i1 (lam (i : I) -> Nat) 0\n")

    for bad_ivl <- [
          "def bad : evidence Nat := coe i0 i1 (i -> Nat) 0\n",
          "def bad : evidence Nat := coe i0 i1 (λ (+i : I) → Nat) 0\n",
          "def bad : evidence Nat := coe i0 i1 (λ (-i : I) → Nat) 0\n",
          "def bad : evidence Nat := coe i0 i1 (λ (i : Nat) → Nat) 0\n",
          "def bad : evidence Nat := hcom i0 i1 (λ (j : Bogus) → Nat) i0 (λ _ → 0) (λ _ → 0) (λ _ → 0)\n"
        ] do
      assert {:error, _} = Parser.parse(bad_ivl)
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

      large_fiber = """
      def bad : spec Type := {Nat ≡ Nat : (_ : I) → Type}
      """

      assert {:error, msg} = check_src(large_fiber)
      assert msg =~ "Type has no type"

      kind_fiber = """
      def F : spec Nat → Type := λ (_ : Nat) → Nat
      def bad : spec Type := {F ≡ F : (_ : I) → Nat → Type}
      """

      assert {:error, msg} = check_src(kind_fiber)
      assert msg =~ "Type has no type"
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

    test "importing std:suc_bin.muro and std:path.muro together keeps Bit's I and path abstractions working" do
      tmp =
        Path.join(
          System.tmp_dir!(),
          "muro_path_suc_bin_#{System.unique_integer([:positive])}.muro"
        )

      src = """
      import "std:suc_bin.muro"
      import "std:path.muro"

      def flip-bit-path : evidence {sucBit O I ≡ (I, O) : (_ : I) → Bit × Bit} :=
        reflP (Bit × Bit) (I, O)

      def bit-const-path : evidence {I ≡ I : (_ : I) → Bit} :=
        λ (_ : I) → I
      """

      try do
        File.write!(tmp, src)
        assert Muro.check_file(tmp) == :ok
      after
        File.rm(tmp)
      end
    end

    test "dependent non-constant path fiber instantiates endpoints and papp type" do
      src = """
      data Vec (A : Type) : Nat → Type where
        vnil : Vec A 0
        vcons : Π (-n : Nat) → A → Vec A n → Vec A (suc n)

      def zero-path : evidence {0 ≡ 0 : (_ : I) → Nat} :=
        λ (_ : I) → 0

      def dep-vec-path : evidence {vnil ≡ vnil : (i : I) → Vec Nat (zero-path @ i)} :=
        λ (i : I) → vnil

      def dep-vec-at-i0 : evidence Vec Nat (zero-path @ i0) :=
        dep-vec-path @ i0

      def dep-vec-at-i1 : evidence Vec Nat (zero-path @ i1) :=
        dep-vec-path @ i1
      """

      assert check_src(src) == :ok
    end

    test "refuses marked interval binders, interval escape, Tensor F32 paths, and linear/grade violations" do
      reuse_ivl = """
      def bad : evidence {0 ≡ 0 : (_ : I) → Nat} :=
        λ (+i : I) → 0
      """

      assert {:error, msg} = check_src(reuse_ivl)
      assert msg =~ "I is the interval, not a type"

      linear_ivl = """
      def bad : evidence {0 ≡ 0 : (_ : I) → Nat} :=
        λ (%1 i : I) → 0
      """

      assert {:error, msg} = check_src(linear_ivl)
      assert msg =~ "I is the interval, not a type"

      graded_ivl = """
      def bad : evidence {0 ≡ 0 : (_ : I) → Nat} :=
        λ (i : (0, 0) I) → 0
      """

      assert {:error, msg} = check_src(graded_ivl)
      assert msg =~ "I is the interval, not a type"

      ivl_escape = """
      def bad : evidence {0 ≡ 0 : (_ : I) → Nat} :=
        λ (i : I) → i
      """

      assert {:error, msg} = check_src(ivl_escape)
      assert msg =~ "cannot convert I ≁ Nat"

      tensor_f32_path = """
      def bad : spec Π (x : Tensor F32 (toI64 1)) → Type :=
        λ (x : Tensor F32 (toI64 1)) → {x ≡ x : (_ : I) → Tensor F32 (toI64 1)}
      """

      assert {:error, msg} = check_src(tensor_f32_path)
      assert msg =~ "kernel identity is not defined on F32"

      unused_linear_in_plam = """
      def bad : evidence Π (%1 x : Nat) → {0 ≡ 0 : (_ : I) → Nat} :=
        λ (%1 x : Nat) → λ (_ : I) → 0
      """

      assert {:error, msg} = check_src(unused_linear_in_plam)
      assert msg =~ "linear"

      dup_linear_in_plam = """
      def bad : evidence Π (%1 x : Nat) → {plus x x ≡ plus x x : (_ : I) → Nat} :=
        λ (%1 x : Nat) → λ (_ : I) → plus x x
      """

      assert {:error, msg} = check_src(dup_linear_in_plam)
      assert msg =~ "affine"

      graded_ok = """
      def ok-grade : evidence Π (x : (1, [0, 2]) Nat) → {x ≡ x : (_ : I) → Nat} :=
        λ (x : (1, [0, 2]) Nat) → λ (_ : I) → x
      """

      assert check_src(graded_ok) == :ok

      graded_bad_type = """
      def bad-grade : evidence Π (x : (1, 1) Nat) → {x ≡ x : (_ : I) → Nat} :=
        λ (x : (1, 1) Nat) → λ (_ : I) → x
      """

      assert {:error, msg} = check_src(graded_bad_type)
      assert msg =~ "type grade 1 does not allow 2 uses"

      graded_bad_comp = """
      def bad-grade : evidence Π (x : (2, [0, 2]) Nat) → {x ≡ x : (_ : I) → Nat} :=
        λ (x : (2, [0, 2]) Nat) → λ (_ : I) → x
      """

      assert {:error, msg} = check_src(graded_bad_comp)
      assert msg =~ "grade 2 does not allow 1 uses"
    end

    test "parser precedence and Print.term formatting for path expressions" do
      src = """
      def t1 : evidence Nat := f x @ r
      def t2 : evidence Nat := p @ r @ s
      def t3 : spec Type := s ~ t
      def t4 : spec Type := s~t
      """

      assert {:ok, defs} = Parser.parse(src)
      by_name = Map.new(defs, &{&1.name, &1.body})

      assert by_name["t1"] == {:papp, {:app, {:var, "f"}, {:var, "x"}}, {:var, "r"}}
      assert by_name["t2"] == {:papp, {:papp, {:var, "p"}, {:var, "r"}}, {:var, "s"}}
      assert by_name["t3"] == {:bisim, {:var, "s"}, {:var, "t"}}
      assert by_name["t4"] == {:bisim, {:var, "s"}, {:var, "t"}}

      assert Muro.Print.term({:pathp, "i", :nat, :ze, :ze}, []) == "{0 ≡ 0 : (i : I) → Nat}"
      assert Muro.Print.term({:plam, "i", {:var, 0}}, []) == "λ (i : I) → i"
      assert Muro.Print.term({:papp, {:def, "p"}, :i0}, []) == "p @ i0"

      for bad <- [
            "def bad : evidence Nat := ~i0",
            "def bad : evidence Nat := ~~i0",
            "def bad : evidence Nat := p @ ~i"
          ] do
        assert {:error, _} = Parser.parse(bad)
      end
    end

    test "erased path arguments in run definitions emit cleanly and work with Fill, Mutate, IR, and Explore" do
      tmp =
        Path.join(System.tmp_dir!(), "muro_path_tools_#{System.unique_integer([:positive])}.muro")

      src = """
      def keep : run Π (n : Nat) → Π (-p : {n ≡ n : (_ : I) → Nat}) → Nat :=
        λ (n : Nat) → λ (-p : {n ≡ n : (_ : I) → Nat}) → n

      def call-keep : run Π (+n : Nat) → Nat :=
        λ (+n : Nat) → keep n (λ (_ : I) → n)

      def call-keep-ok : evidence {call-keep 2 ≡ 2 : Nat} := refl

      def goal-path : evidence {0 ≡ 0 : (_ : I) → Nat} :=
        λ (_ : I) → 0
      """

      try do
        File.write!(tmp, src)
        assert Muro.check_file(tmp) == :ok
        assert {:ok, elixir_src} = Muro.emit_file(tmp, Muro.PathToolsOut)
        assert elixir_src =~ "def call_keep("
        assert {:ok, [cob_path | _]} = Muro.emit_cobol(tmp)
        assert is_binary(cob_path)

        assert {:ok, book} = Load.file(tmp)
        assert {:ok, ir_funs} = Muro.IR.elaborate(Prelude.for_emit(book))
        assert Enum.map(ir_funs, & &1.name) == ["keep", "call-keep"]
        assert Enum.find(ir_funs, &(&1.name == "keep")).params == [{"n", :nat, :affine}]

        assert {:ok, mut_report} = Muro.Mutate.report(tmp)
        assert mut_report.mutants != []

        # Explore must not add a spurious edge from a path binder shadowing a top-level def.
        explore_src = """
        data Vec (A : Type) : Nat → Type where
          vnil : Vec A 0

        def i : run Nat := 0
        def p : evidence {0 ≡ 0 : (_ : I) → Nat} := λ (_ : I) → 0
        def q : evidence {vnil ≡ vnil : (i : I) → Vec Nat (p @ i)} := λ (i : I) → vnil
        """

        assert {:ok, explore_book} = Parser.parse(explore_src)
        graph = Muro.Explore.graph(explore_book)
        q_id = Enum.find(graph.nodes, &(&1.name == "q")).id
        i_id = Enum.find(graph.nodes, &(&1.name == "i")).id
        refute Enum.any?(graph.edges, &(&1.from == q_id and &1.to == i_id))
      after
        File.rm(tmp)
      end

      fill_src = """
      def refl-zero : evidence {0 ≡ 0 : (_ : I) → Nat} :=
        λ (_ : I) → 0

      def need-path : evidence {0 ≡ 0 : (_ : I) → Nat} := ?
      """

      fill_tmp =
        Path.join(System.tmp_dir!(), "muro_path_fill_#{System.unique_integer([:positive])}.muro")

      try do
        File.write!(fill_tmp, fill_src)
        assert {:ok, _res} = Muro.Fill.fill(fill_tmp, name: "need-path")

        assert File.read!(fill_tmp) =~
                 "def need-path : evidence {0 ≡ 0 : (_ : I) → Nat} := refl-zero"
      after
        File.rm(fill_tmp)
      end

      lsp_src = """
      data Box (A : Type) : Type where
        box : A → Box A

      def p : evidence {box 0 ≡ box 0 : (_ : I) → Box Nat} :=
        λ (_ : I) → box 0

      def unbox-path : evidence {0 ≡ 0 : (i : I) → Nat} :=
        λ (j : I) →
          match (p @ j) motive (λ _ → Nat)
            | box x => x
      """

      lsp_path = Path.join(System.tmp_dir!(), "muro_path_lsp.muro")
      analysis = Muro.Lsp.Analyze.analyze(lsp_path, lsp_src)
      assert analysis.diagnostics == []

      # Line 6 (0-indexed): `def unbox-path : evidence {0 ≡ 0 : (i : I) → Nat} :=`
      # `(i : I)` starts at column 36 (`i` at 36).
      hover_i = Muro.Lsp.Analyze.hover(analysis, %{"line" => 6, "character" => 36})
      assert hover_i["contents"]["value"] =~ "i : I"
      refute hover_i["contents"]["value"] =~ "+i : I"

      # Line 7: `  λ (j : I) →` (`j` at column 5).
      hover_j = Muro.Lsp.Analyze.hover(analysis, %{"line" => 7, "character" => 5})
      assert hover_j["contents"]["value"] =~ "j : I"

      # Line 9: `      | box x => x` (`x` at column 12, inferred via `p @ j : Box Nat`).
      hover_x = Muro.Lsp.Analyze.hover(analysis, %{"line" => 9, "character" => 12})
      assert hover_x["contents"]["value"] =~ "x : Nat"
    end

    test "interval sort I cannot sit in inferred lambda codomains, pairs, or letp" do
      for src <- [
            "def bad : evidence Nat := let (a, b) = (i0, i1) in 0",
            "def bad : spec Nat := let (a, b) = (i0, i1) in 0",
            "def bad : evidence Nat := (λ (x : Nat) → i0) 0",
            "def bad : spec Nat := (λ (x : Nat) → i0) 0",
            "def bad : evidence {0 ≡ 0 : (_ : I) → Nat} := λ (i : I) → let (a, b) = (i, 0) in b",
            "def bad : evidence {0 ≡ 0 : (_ : I) → Nat} := λ (i : I) → let (a, b) = (0, i) in a",
            "def bad : evidence Nat := let (a, b) = (0, 1) in (λ (x : Nat) → let (c, d) = (a, b) in i0) 0"
          ] do
        assert {:error, msg} = check_src(src)
        assert msg =~ "interval sort I is not a type"
      end
    end

    test "propositional truncation computes judgmentally, projects boundaries, and round-trips Print.term" do
      {:ok, path_std} = Muro.Std.source("path.muro")

      src =
        path_std <>
          "\n" <>
          """
          def tsquash-end0 : evidence Π (-A : Type) → Π (x : Trunc A) → Π (-y : Trunc A) →
            {tsquash x y i0 ≡ x : Trunc A} :=
            λ (-A : Type) → λ (x : Trunc A) → λ (-y : Trunc A) → refl

          def tsquash-end1 : evidence Π (-A : Type) → Π (-x : Trunc A) → Π (y : Trunc A) →
            {tsquash x y i1 ≡ y : Trunc A} :=
            λ (-A : Type) → λ (-x : Trunc A) → λ (y : Trunc A) → refl

          def trec-beta : evidence
            {trec Nat (Trunc Nat) (truncIsProp Nat) (λ (n : Nat) → tinc (suc n)) (tinc 4) ≡ tinc 5 : Trunc Nat} :=
            refl

          def tsquash-same-var : evidence Π (-A : Type) → Π (x : Trunc A) →
            {x ≡ x : (_ : I) → Trunc A} :=
            λ (-A : Type) → λ (x : Trunc A) →
              λ (i : I) → tsquash x x i

          def tsquash-bdry-bridge : evidence
            Π (-A : Type) → Π (-u : Trunc A) → Π (-v : Trunc A) → Π (w : Trunc A) →
            Π (p : {u ≡ v : (_ : I) → Trunc A}) →
            {u ≡ w : (_ : I) → Trunc A} :=
            λ (-A : Type) → λ (-u : Trunc A) → λ (-v : Trunc A) → λ (w : Trunc A) →
            λ (p : {u ≡ v : (_ : I) → Trunc A}) →
              λ (i : I) → tsquash (p @ i) w i

          def trunc-join-beta : evidence
            {truncJoin Nat (tinc (tinc 9)) ≡ tinc 9 : Trunc Nat} :=
            refl

          def trunc-bind-beta : evidence
            {truncBind Nat Nat (λ (n : Nat) → tinc (suc n)) (tinc 2) ≡ tinc 3 : Trunc Nat} :=
            refl

          def trec-bdry : evidence
            Π (-A : Type) → Π (-B : Type) →
            Π (h : isProp B) → Π (f : A → B) →
            Π (x : A) → Π (y : A) →
            {f x ≡ f y : (_ : I) → B} :=
            λ (-A : Type) → λ (-B : Type) →
            λ (h : isProp B) → λ (f : A → B) →
            λ (x : A) → λ (y : A) →
              λ (i : I) → trec A B h f (tsquash (tinc x) (tinc y) i)
          """

      assert check_src(src) == :ok

      for {ty_s, body_s} <- [
            {"Trunc (Trunc Nat)",
             "tsquash (tinc (tinc 0)) (trec Nat (Trunc (Trunc Nat)) h (λ (n : Nat) → tinc (tinc n)) (tinc 1)) i0"},
            {"Type", "Trunc (Nat × Nat)"},
            {"Type", "Trunc (Nat → Nat)"}
          ] do
        {:ok, [d]} = Parser.parse("def sample : spec #{ty_s} := #{body_s}\n")
        {:ok, db_body} = Ast.to_db(d.body, [], Ast.book_scope([d]))
        printed = Muro.Print.term(db_body, [])
        {:ok, [d2]} = Parser.parse("def sample : spec #{ty_s} := " <> printed <> "\n")
        {:ok, db_body2} = Ast.to_db(d2.body, [], Ast.book_scope([d2]))
        assert db_body2 == db_body
      end
    end

    test "propositional truncation enforces mode wall, Kan exclusion, positivity, descent, and affinity" do
      assert {:error, msg} = check_src("def bad : run Type := Trunc Nat\n")
      assert msg =~ "no promotion"

      assert {:error, msg} = check_src("def bad : evidence Type := Trunc Nat\n")
      assert msg =~ "no promotion: Trunc type is an erased term"

      assert {:error, msg} = check_src("def bad : spec Type := Trunc Type\n")
      assert msg =~ "Type"

      assert {:error, msg} = check_src("def bad : spec Type := Trunc I\n")
      assert msg =~ "I is the interval, not a type"

      assert {:error, msg} =
               check_src("""
               def bad : evidence Π (+x : Trunc Nat) → Trunc Nat :=
                 λ (+x : Trunc Nat) → x
               """)

      assert msg =~ "copy"

      assert check_src("def ok-era : run Nat := (λ (-x : Trunc Nat) → 0) (tinc 0)\n") == :ok

      assert {:error, msg} =
               check_src("""
               def T : spec Type := Trunc Nat
               def bad : run Nat := (λ (x : T) → 0) (tinc 0)
               """)

      assert msg =~ "no promotion: tinc in run mode"

      assert {:error, msg} =
               check_src("""
               def T : spec Type := Trunc Nat
               def bad : run Nat := (λ (x : T) → 0) (tsquash (tinc 0) (tinc 1) i0)
               """)

      assert msg =~ "no promotion: tsquash in run mode"

      assert {:error, msg} =
               check_src(
                 "def bad : run Nat := let (a, b) = (0, 1) in trec Nat Nat (λ (x : Nat) → λ (y : Nat) → λ (_ : I) → x) (λ (n : Nat) → n) (tinc a)\n"
               )

      assert msg =~ "no promotion: trec in run mode"

      assert {:error, msg} =
               check_src(
                 "def bad : evidence Nat := trec Nat Nat (λ (x : Nat) → λ (y : Nat) → λ (_ : I) → x) (λ (n : Nat) → n) (tinc 0)\n"
               )

      assert msg =~ "cannot convert"

      assert {:error, msg} =
               check_src("def bad : evidence Nat := (tinc 0) 0\n")

      assert msg =~ "tinc requires an expected Trunc type"

      assert {:error, msg} =
               check_src("def bad : evidence Nat := (tsquash (tinc 0) (tinc 1) i0) 0\n")

      assert msg =~ "tsquash requires an expected Trunc type"

      assert {:error, msg} =
               check_src("def bad : evidence Nat := tinc 0\n")

      assert msg =~ "expected Trunc type, got Nat"

      assert {:error, msg} =
               check_src("def bad : evidence Nat := tsquash 0 1 i0\n")

      assert msg =~ "expected Trunc type, got Nat"

      assert check_src(
               "def ok-coe-trunc : evidence {coe i0 i1 (λ _ → Trunc Nat) (tinc 0) ≡ tinc 0 : Trunc Nat} := refl\n"
             ) == :ok

      assert {:error, msg} =
               check_src("""
               data Bad : Type where
                 mkBad : Trunc Bad → Bad
               """)

      assert msg =~ "constructor is not strictly positive"

      assert {:error, msg} =
               check_src("""
               def Hide : spec Type → Type := λ (X : Type) → Trunc X
               data Bad : Type where
                 mkBad : Hide Bad → Bad
               """)

      assert msg =~ "constructor is not strictly positive"

      assert {:error, msg} =
               check_src("""
               def dup : evidence Π (x : Trunc Nat) → Trunc Nat × Trunc Nat :=
                 λ (x : Trunc Nat) → (tsquash x x i0, x)
               """)

      assert msg =~ "used"

      assert {:error, msg} =
               check_src("""
               def bad-trec-fe : evidence Π (x : Trunc Nat) → Trunc Nat :=
                 λ (x : Trunc Nat) →
                   trec Nat (Trunc Nat)
                     (λ (a : Trunc Nat) → λ (b : Trunc Nat) → λ (i : I) → tsquash a b i)
                     (λ (_ : Nat) → x)
                     x
               """)

      assert msg =~ "affine"

      assert {:error, msg} =
               check_src("""
               def bad-trec-hf : evidence
                 Π (h : Π (a : Trunc Nat) → Π (b : Trunc Nat) → {a ≡ b : (_ : I) → Trunc Nat}) →
                 Π (e : Trunc Nat) →
                 Trunc Nat :=
                 λ (h : Π (a : Trunc Nat) → Π (b : Trunc Nat) → {a ≡ b : (_ : I) → Trunc Nat}) →
                 λ (e : Trunc Nat) →
                   trec Nat (Trunc Nat) h (λ (n : Nat) → h (tinc n) (tinc n) @ i0) e
               """)

      assert msg =~ "affine"

      assert {:error, _} =
               check_src("""
               def loopA : evidence Π (n : Nat) → Trunc Nat :=
                 λ (n : Nat) → tsquash (loopB n) (tinc n) i0

               def loopB : evidence Π (n : Nat) → Trunc Nat :=
                 λ (n : Nat) → loopA n
               """)
    end

    test "graded binders work with Trunc, tinc, tsquash, and trec" do
      {:ok, path_std} = Muro.Std.source("path.muro")

      graded_ok =
        path_std <>
          "\n" <>
          """
          data Vec (A : Type) : Nat → Type where
            vnil : Vec A 0
            vcons : Π (-n : Nat) → A → Vec A n → Vec A (suc n)

          def trunc-type-grade : spec Type :=
            Π (n : (0, 1) Nat) → Trunc (Vec Nat n)

          def tinc-grade : evidence Π (n : (1, 0) Nat) → Trunc Nat :=
            λ (n : (1, 0) Nat) → tinc n

          def tsquash-grade : evidence Π (x : (1, 0) Trunc Nat) → Trunc Nat :=
            λ (x : (1, 0) Trunc Nat) → tsquash x x i0

          def tsquash-path-grade : evidence Π (x : (1, ω) Trunc Nat) → {x ≡ x : (_ : I) → Trunc Nat} :=
            λ (x : (1, ω) Trunc Nat) → λ (i : I) → tsquash x x i

          def trec-grade : evidence Π (e : (1, 0) Trunc Nat) → Trunc Nat :=
            λ (e : (1, 0) Trunc Nat) →
              trec Nat (Trunc Nat) (truncIsProp Nat) (λ (n : Nat) → tinc (suc n)) e

          def trec-type-grade : evidence
            Π (n : (0, ω) Nat) →
            Π (h : isProp (Trunc (Vec Nat n))) →
            Π (f : Vec Nat n → Trunc (Vec Nat n)) →
            Π (e : (1, 0) Trunc (Vec Nat n)) →
            Trunc (Vec Nat n) :=
            λ (n : (0, ω) Nat) →
            λ (h : isProp (Trunc (Vec Nat n))) →
            λ (f : Vec Nat n → Trunc (Vec Nat n)) →
            λ (e : (1, 0) Trunc (Vec Nat n)) →
              trec (Vec Nat n) (Trunc (Vec Nat n)) h f e
          """

      assert check_src(graded_ok) == :ok

      assert {:error, msg} =
               check_src("""
               data Vec (A : Type) : Nat → Type where
                 vnil : Vec A 0

               def bad-trunc-tgrade : spec Π (n : (0, 0) Nat) → Type :=
                 λ (n : (0, 0) Nat) → Trunc (Vec Nat n)
               """)

      assert msg =~ "type grade 0 does not allow 1 uses"

      assert {:error, msg} =
               check_src("""
               def bad-tinc-cgrade : evidence Π (n : (2, 0) Nat) → Trunc Nat :=
                 λ (n : (2, 0) Nat) → tinc n
               """)

      assert msg =~ "grade 2 does not allow 1 uses"

      assert {:error, msg} =
               check_src("""
               def bad-tsquash-cgrade : evidence Π (x : (1, 0) Trunc Nat) → Trunc Nat :=
                 λ (x : (1, 0) Trunc Nat) → tinc 0
               """)

      assert msg =~ "linear"

      assert {:error, msg} =
               check_src("""
               def bad-trec-cgrade : evidence Π (e : (1, 0) Trunc Nat) → Trunc Nat :=
                 λ (e : (1, 0) Trunc Nat) →
                   trec Nat (Trunc Nat)
                     (λ (a : Trunc Nat) → λ (b : Trunc Nat) → λ (i : I) → tsquash a b i)
                     (λ (n : Nat) → tinc n)
                     (tinc 0)
               """)

      assert msg =~ "linear"

      assert {:error, msg} =
               check_src("""
               def bad-trec-tgrade : evidence Π (A : (0, 0) Type) → Π (e : (1, 0) Trunc A) → Trunc A :=
                 λ (A : (0, 0) Type) → λ (e : (1, 0) Trunc A) →
                   trec A (Trunc A)
                     (λ (a : Trunc A) → λ (b : Trunc A) → λ (i : I) → tsquash a b i)
                     (λ (x : A) → tinc x)
                     e
               """)

      assert msg =~ "type grade 0 does not allow"
    end

    test "linear %1 and graded binders interact accurately with coe over Pi and PathP" do
      # Non-dependent linear and grade-1 function types are Kan-fibrant under coe.
      assert check_src("""
             def lin-fwd : evidence Π (%1 n : Nat) → Nat :=
               coe i0 i1 (λ (_ : I) → Π (%1 n : Nat) → Nat) (λ (%1 n : Nat) → n)

             def lin-rev : evidence Π (%1 n : Nat) → Nat :=
               coe i1 i0 (λ (_ : I) → Π (%1 n : Nat) → Nat) (λ (%1 n : Nat) → n)

             def g1 : evidence Π (n : (1, 0) Nat) → Nat :=
               coe i0 i1 (λ (_ : I) → Π (n : (1, 0) Nat) → Nat) (λ (n : (1, 0) Nat) → n)

             def g1-iv : evidence Π (n : ([1, 1], 0) Nat) → Nat :=
               coe i0 i1 (λ (_ : I) → Π (n : ([1, 1], 0) Nat) → Nat) (λ (n : ([1, 1], 0) Nat) → n)

             def g2 : evidence Π (n : (2, 0) Nat) → Nat :=
               coe i0 i1 (λ (_ : I) → Π (n : (2, 0) Nat) → Nat) (λ (n : (2, 0) Nat) → plus n n)
             """) == :ok

      # Linear %1 binder under coe over Pi still refuses reusable or duplicate uses in PathP endpoints.
      assert {:error, msg} =
               check_src("""
               def use-fn-twice : run Π (+f : Nat → Nat) → Nat := λ (+f : Nat → Nat) → plus (f 0) (f 1)
               def drop-fn : evidence Π (f : Nat → Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat} :=
                 λ (f : Nat → Nat) → λ (_ : I) → tinc 0
               def bad : evidence Π (%1 f : Nat → Nat) → {tinc 0 ≡ tinc (use-fn-twice f) : (_ : I) → Trunc Nat} :=
                 coe i0 i1
                   (λ (i : I) → Π (%1 f : Nat → Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc (use-fn-twice f)) i : (_ : I) → Trunc Nat})
                   (λ (%1 f : Nat → Nat) → drop-fn f)
               """)

      assert msg =~ "affine variable used as reusable"

      assert {:error, msg} =
               check_src("""
               def drop-nat : evidence Π (n : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat} :=
                 λ (n : Nat) → λ (_ : I) → tinc 0
               def bad : evidence Π (%1 n : Nat) → {tinc 0 ≡ tinc (plus n n) : (_ : I) → Trunc Nat} :=
                 coe i0 i1
                   (λ (i : I) → Π (%1 n : Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc (plus n n)) i : (_ : I) → Trunc Nat})
                   (λ (%1 n : Nat) → drop-nat n)
               """)

      assert msg =~ "affine variable used twice"

      # Erased grade (0, ω) binder on Pi is still refused by check_kan.
      assert {:error, msg} =
               check_src("""
               def bad : evidence Π (n : (0, ω) Nat) → Nat :=
                 coe i0 i1 (λ (_ : I) → Π (n : (0, ω) Nat) → Nat) (λ (n : (0, ω) Nat) → 0)
               """)

      assert msg =~ "coe requires a Kan fibrant type family"

      # Grade checker counts computational uses in PathP endpoints inside coe.
      assert check_src("""
             def g1w : evidence
               Π (x : (1, ω) Nat) →
               Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               {tinc 0 ≡ tinc x : (_ : I) → Trunc Nat} :=
               λ (x : (1, ω) Nat) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 coe i0 i1 (λ (i : I) → {tinc 0 ≡ tsquash (tinc 0) (tinc x) i : (_ : I) → Trunc Nat}) p

             def g11 : evidence
               Π (x : (1, 1) Nat) →
               Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               {tinc 0 ≡ tinc x : (_ : I) → Trunc Nat} :=
               λ (x : (1, 1) Nat) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 coe i0 i1 (λ (i : I) → {tinc 0 ≡ tsquash (tinc 0) (tinc x) i : (_ : I) → Trunc Nat}) p

             def g1w-both-ends : evidence
               Π (x : (1, ω) Nat) →
               Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               {tinc x ≡ tinc x : (_ : I) → Trunc Nat} :=
               λ (x : (1, ω) Nat) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 coe i0 i1
                   (λ (i : I) →
                     {tsquash (tinc 0) (tinc x) i ≡ tsquash (tinc 0) (tinc x) i : (_ : I) → Trunc Nat})
                   p

             def g2w2 : evidence
               Π (x : (2, ω) Nat) →
               Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               {tinc 0 ≡ tinc x : (_ : I) → Trunc Nat} × Nat :=
               λ (x : (2, ω) Nat) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 (coe i0 i1 (λ (i : I) → {tinc 0 ≡ tsquash (tinc 0) (tinc x) i : (_ : I) → Trunc Nat}) p, x)

             def g2w-pi-pathp : evidence
               Π (x : (2, ω) Nat) →
               Π (g : Π (y : (1, 0) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               (Π (y : (1, 0) Nat) → {tinc 0 ≡ tinc x : (_ : I) → Trunc Nat}) × Nat :=
               λ (x : (2, ω) Nat) →
               λ (g : Π (y : (1, 0) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 (coe i0 i1
                    (λ (i : I) → Π (y : (1, 0) Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc x) i : (_ : I) → Trunc Nat})
                    g,
                  x)

             data Vec (A : Type) : Nat → Type where
               vnil : Vec A 0

             def g01-type-only-in-end : evidence
               Π (p : {0 ≡ 0 : (_ : I) → Nat}) →
               {0 ≡ 0 : (_ : I) → Nat} :=
               λ (p : {0 ≡ 0 : (_ : I) → Nat}) →
                 (λ (x : (0, 1) Nat) →
                   coe i0 i1
                     (λ (i : I) →
                       {0 ≡ (λ (-A : Type) → 0) (Vec Nat x) : (_ : I) → Nat})
                     p) 0
             """) == :ok

      # Type-only mention in a PathP endpoint counts once (not zero and not twice).
      assert {:error, msg} =
               check_src("""
               data Vec (A : Type) : Nat → Type where
                 vnil : Vec A 0

               def g00-type-only-in-end : evidence
                 Π (p : {0 ≡ 0 : (_ : I) → Nat}) →
                 {0 ≡ 0 : (_ : I) → Nat} :=
                 λ (p : {0 ≡ 0 : (_ : I) → Nat}) →
                   (λ (x : (0, 0) Nat) →
                     coe i0 i1
                       (λ (i : I) →
                         {0 ≡ (λ (-A : Type) → 0) (Vec Nat x) : (_ : I) → Nat})
                       p) 0
               """)

      assert msg =~ "type grade 0 does not allow 1 uses"

      assert {:error, msg} =
               check_src("""
               data Vec (A : Type) : Nat → Type where
                 vnil : Vec A 0

               def g02-type-only-in-end : evidence
                 Π (p : {0 ≡ 0 : (_ : I) → Nat}) →
                 {0 ≡ 0 : (_ : I) → Nat} :=
                 λ (p : {0 ≡ 0 : (_ : I) → Nat}) →
                   (λ (x : (0, 2) Nat) →
                     coe i0 i1
                       (λ (i : I) →
                         {0 ≡ (λ (-A : Type) → 0) (Vec Nat x) : (_ : I) → Nat})
                       p) 0
               """)

      assert msg =~ "type grade 2 does not allow 1 uses"

      # Grade (2, ω) under coe over Pi + PathP also catches 3 computational uses.
      assert {:error, msg} =
               check_src("""
               def g2w-pi-pathp-too-many : evidence
                 Π (x : (2, ω) Nat) →
                 Π (g : Π (y : (1, 0) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 (Π (y : (1, 0) Nat) → {tinc 0 ≡ tinc x : (_ : I) → Trunc Nat}) × Nat :=
                 λ (x : (2, ω) Nat) →
                 λ (g : Π (y : (1, 0) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   (coe i0 i1
                      (λ (i : I) → Π (y : (1, 0) Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc x) i : (_ : I) → Trunc Nat})
                      g,
                    plus x x)
               """)

      assert msg =~ "grade 2 does not allow 3 uses"

      # Grade (2, ω) must refuse 3 computational uses (1 in PathP endpoint + 2 in plus x x).
      assert {:error, msg} =
               check_src("""
               def g2w-too-many : evidence
                 Π (x : (2, ω) Nat) →
                 Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 {tinc 0 ≡ tinc x : (_ : I) → Trunc Nat} × Nat :=
                 λ (x : (2, ω) Nat) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   (coe i0 i1 (λ (i : I) → {tinc 0 ≡ tsquash (tinc 0) (tinc x) i : (_ : I) → Trunc Nat}) p, plus x x)
               """)

      assert msg =~ "grade 2 does not allow 3 uses"

      # Grade (2, ω) must refuse 1 computational use (only in PathP endpoint).
      assert {:error, msg} =
               check_src("""
               def g2w-too-few : evidence
                 Π (x : (2, ω) Nat) →
                 Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 {tinc 0 ≡ tinc x : (_ : I) → Trunc Nat} :=
                 λ (x : (2, ω) Nat) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   coe i0 i1 (λ (i : I) → {tinc 0 ≡ tsquash (tinc 0) (tinc x) i : (_ : I) → Trunc Nat}) p
               """)

      assert msg =~ "grade 2 does not allow 1 uses"

      # Grade (1, ω) must refuse 2 computational uses (1 in PathP endpoint + 1 in pair component).
      assert {:error, msg} =
               check_src("""
               def g1w-dup : evidence
                 Π (x : (1, ω) Nat) →
                 Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 {tinc 0 ≡ tinc x : (_ : I) → Trunc Nat} × Nat :=
                 λ (x : (1, ω) Nat) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   (coe i0 i1 (λ (i : I) → {tinc 0 ≡ tsquash (tinc 0) (tinc x) i : (_ : I) → Trunc Nat}) p, x)
               """)

      assert msg =~ "affine variable used twice"

      # coePi always consumes the Π binder once via `f (coe s r B x)`, so an affine
      # or linear %1 Π binder cannot also be used computationally in a PathP endpoint
      # (which would duplicate the binder on one step of coePi reduction), whereas a
      # reusable + binder on a copyable domain is accepted.
      assert {:error, msg} =
               check_src("""
               def affine-pi-dup : evidence
                 Π (f : Π (x : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 Π (x : Nat) → {tinc 0 ≡ tinc x : (_ : I) → Trunc Nat} :=
                 λ (f : Π (x : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   coe i0 i1
                     (λ (i : I) → Π (x : Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc x) i : (_ : I) → Trunc Nat})
                     f
               """)

      assert msg =~ "affine variable used twice"

      assert {:error, msg} =
               check_src("""
               def linear-fn-pi-dup : evidence
                 Π (g : Π (%1 f : Nat → Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 Π (%1 f : Nat → Nat) → {tinc 0 ≡ tinc (f 0) : (_ : I) → Trunc Nat} :=
                 λ (g : Π (%1 f : Nat → Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   coe i0 i1
                     (λ (i : I) → Π (%1 f : Nat → Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc (f 0)) i : (_ : I) → Trunc Nat})
                     g
               """)

      assert msg =~ "affine variable used twice"

      assert check_src("""
             def reuse-pi-dep-ok : evidence
               Π (f : Π (+x : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               Π (+x : Nat) → {tinc 0 ≡ tinc x : (_ : I) → Trunc Nat} :=
               λ (f : Π (+x : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 coe i0 i1
                   (λ (i : I) → Π (+x : Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc x) i : (_ : I) → Trunc Nat})
                   f

             def spec-affine-pi-dep-ok : spec
               Π (f : Π (x : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               Π (x : Nat) → {tinc 0 ≡ tinc x : (_ : I) → Trunc Nat} :=
               λ (f : Π (x : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 coe i0 i1
                   (λ (i : I) → Π (x : Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc x) i : (_ : I) → Trunc Nat})
                   f
             """) == :ok

      # Finite computational grades on Π binders inside coe cannot also be used in PathP
      # endpoints (f already has budget up to the grade's upper bound), while unbounded
      # grades (ω, ω) and ([1, ω], ω) remain accepted.
      assert {:error, msg} =
               check_src("""
               def pi-g2w-end-use : evidence
                 Π (g : Π (y : (2, ω) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 Π (y : (2, ω) Nat) → {tinc 0 ≡ tinc (plus y (plus y y)) : (_ : I) → Trunc Nat} :=
                 λ (g : Π (y : (2, ω) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   coe i0 i1
                     (λ (i : I) → Π (y : (2, ω) Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc (plus y (plus y y))) i : (_ : I) → Trunc Nat})
                     g
               """)

      assert msg =~ "grade 2 does not allow 5 uses"

      assert {:error, msg} =
               check_src("""
               def pi-iv02-end-use : evidence
                 Π (g : Π (y : ([0, 2], ω) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 Π (y : ([0, 2], ω) Nat) → {tinc 0 ≡ tinc y : (_ : I) → Trunc Nat} :=
                 λ (g : Π (y : ([0, 2], ω) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   coe i0 i1
                     (λ (i : I) → Π (y : ([0, 2], ω) Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc y) i : (_ : I) → Trunc Nat})
                     g
               """)

      assert msg =~ "grade [0, 2] does not allow 3 uses"

      assert {:error, msg} =
               check_src("""
               def affine-pi-reuse-end : evidence
                 Π (f : Π (x : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 Π (x : Nat) → {tinc 0 ≡ tinc ((λ (+h : Nat → Nat) → plus (h 0) (h 1)) (λ (u : Nat) → x)) : (_ : I) → Trunc Nat} :=
                 λ (f : Π (x : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   coe i0 i1
                     (λ (i : I) → Π (x : Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc ((λ (+h : Nat → Nat) → plus (h 0) (h 1)) (λ (u : Nat) → x))) i : (_ : I) → Trunc Nat})
                     f
               """)

      assert msg =~ "affine variable used as reusable"

      assert {:error, msg} =
               check_src("""
               def linear-pi-reuse-end : evidence
                 Π (f : Π (%1 x : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 Π (%1 x : Nat) → {tinc 0 ≡ tinc ((λ (+h : Nat → Nat) → plus (h 0) (h 1)) (λ (u : Nat) → x)) : (_ : I) → Trunc Nat} :=
                 λ (f : Π (%1 x : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   coe i0 i1
                     (λ (i : I) → Π (%1 x : Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc ((λ (+h : Nat → Nat) → plus (h 0) (h 1)) (λ (u : Nat) → x))) i : (_ : I) → Trunc Nat})
                     f
               """)

      assert msg =~ "affine variable used as reusable"

      assert {:error, msg} =
               check_src("""
               def pi-g1w-dup : evidence
                 Π (g : Π (y : (1, ω) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 Π (y : (1, ω) Nat) → {tinc 0 ≡ tinc y : (_ : I) → Trunc Nat} :=
                 λ (g : Π (y : (1, ω) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   coe i0 i1
                     (λ (i : I) → Π (y : (1, ω) Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc y) i : (_ : I) → Trunc Nat})
                     g
               """)

      assert msg =~ "affine variable used twice"

      assert {:error, msg} =
               check_src("""
               def pi-iv01-dup : evidence
                 Π (g : Π (y : ([0, 1], ω) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 Π (y : ([0, 1], ω) Nat) → {tinc 0 ≡ tinc y : (_ : I) → Trunc Nat} :=
                 λ (g : Π (y : ([0, 1], ω) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   coe i0 i1
                     (λ (i : I) → Π (y : ([0, 1], ω) Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc y) i : (_ : I) → Trunc Nat})
                     g
               """)

      assert msg =~ "affine variable used twice"

      assert {:error, msg} =
               check_src("""
               def pi-g2w-match-drop-no-w-leak : evidence
                 Π (g : Π (y : (2, ω) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 Π (y : (2, ω) Nat) → {tinc 0 ≡ tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => 0) : (_ : I) → Trunc Nat} :=
                 λ (g : Π (y : (2, ω) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   coe i0 i1
                     (λ (i : I) → Π (y : (2, ω) Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => 0)) i : (_ : I) → Trunc Nat})
                     g
               """)

      assert msg =~ "grade 2 does not allow 0 uses"

      assert {:error, msg} =
               check_src("""
               def pi-g2w-match-over-no-w-leak : evidence
                 Π (g : Π (y : (2, ω) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 Π (y : (2, ω) Nat) → {tinc 0 ≡ tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => plus (plus k k) (plus k k)) : (_ : I) → Trunc Nat} :=
                 λ (g : Π (y : (2, ω) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   coe i0 i1
                     (λ (i : I) → Π (y : (2, ω) Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => plus (plus k k) (plus k k))) i : (_ : I) → Trunc Nat})
                     g
               """)

      assert msg =~ "grade 2 does not allow 4 uses"

      # kan_pi_grade keeps lower bounds on ([lo, ω], ω) so match predecessors behave uniformly.
      assert {:error, msg} =
               check_src("""
               def pi-iv1w-match-drop : evidence
                 Π (g : Π (y : ([1, ω], ω) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 Π (y : ([1, ω], ω) Nat) → {tinc 0 ≡ tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => 0) : (_ : I) → Trunc Nat} :=
                 λ (g : Π (y : ([1, ω], ω) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   coe i0 i1
                     (λ (i : I) → Π (y : ([1, ω], ω) Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => 0)) i : (_ : I) → Trunc Nat})
                     g
               """)

      assert msg =~ "grade [1, ω] does not allow 0 uses"

      assert check_src("""
             def pi-ww-dep-ok : evidence
               Π (g : Π (y : (ω, ω) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               Π (y : (ω, ω) Nat) → {tinc 0 ≡ tinc (plus y y) : (_ : I) → Trunc Nat} :=
               λ (g : Π (y : (ω, ω) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 coe i0 i1
                   (λ (i : I) → Π (y : (ω, ω) Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc (plus y y)) i : (_ : I) → Trunc Nat})
                   g

             def pi-iv1w-dep-ok : evidence
               Π (g : Π (y : ([1, ω], ω) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               Π (y : ([1, ω], ω) Nat) → {tinc 0 ≡ tinc (plus y y) : (_ : I) → Trunc Nat} :=
               λ (g : Π (y : ([1, ω], ω) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 coe i0 i1
                   (λ (i : I) → Π (y : ([1, ω], ω) Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc (plus y y)) i : (_ : I) → Trunc Nat})
                   g

             def pi-iv1w-match-ok : evidence
               Π (g : Π (y : ([1, ω], ω) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               Π (y : ([1, ω], ω) Nat) → {tinc 0 ≡ tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => plus k k) : (_ : I) → Trunc Nat} :=
               λ (g : Π (y : ([1, ω], ω) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 coe i0 i1
                   (λ (i : I) → Π (y : ([1, ω], ω) Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => plus k k)) i : (_ : I) → Trunc Nat})
                   g

             def pi-g20-nondep-ok : evidence
               Π (g : Π (y : (2, 0) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               Π (y : (2, 0) Nat) → {tinc 0 ≡ tinc 1 : (_ : I) → Trunc Nat} :=
               λ (g : Π (y : (2, 0) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 coe i0 i1
                   (λ (i : I) → Π (y : (2, 0) Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc 1) i : (_ : I) → Trunc Nat})
                   g

             def pi-iv020-nondep-ok : evidence
               Π (g : Π (y : ([0, 2], 0) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               Π (y : ([0, 2], 0) Nat) → {tinc 0 ≡ tinc 1 : (_ : I) → Trunc Nat} :=
               λ (g : Π (y : ([0, 2], 0) Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 coe i0 i1
                   (λ (i : I) → Π (y : ([0, 2], 0) Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc 1) i : (_ : I) → Trunc Nat})
                   g
             """) == :ok
    end

    test "coe over reusable Pi scales domain uses in both kernel check and grade walk" do
      # Outer affine Trunc Nat captured in a reusable Pi domain B(i) cannot be duplicated via coePi.
      assert {:error, msg} =
               check_src("""
               def dup-trunc-reuse-dom : evidence
                 Π (z : Trunc Nat) →
                 Π (+g : Π (u : Nat) → {tinc 0 ≡ z : (_ : I) → Trunc Nat}) →
                 Trunc Nat × Trunc Nat :=
                 λ (z : Trunc Nat) →
                   coe i0 i1
                     (λ (i : I) →
                       Π (+g : Π (u : Nat) → {tinc 0 ≡ tsquash (tinc 0) z i : (_ : I) → Trunc Nat}) →
                         Trunc Nat × Trunc Nat)
                     (λ (+g : Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                       (g 0 @ i1, g 0 @ i1))
               """)

      assert msg =~ "affine variable used as reusable"

      # Same when B(i) is a product containing a Pi, when z is a function, or when q is (2, ω).
      assert {:error, msg} =
               check_src("""
               def dup-prod-reuse-dom : evidence
                 Π (z : Trunc Nat) →
                 Π (+p : (Π (u : Nat) → {tinc 0 ≡ z : (_ : I) → Trunc Nat}) × Nat) →
                 Trunc Nat × Trunc Nat :=
                 λ (z : Trunc Nat) →
                   coe i0 i1
                     (λ (i : I) →
                       Π (+p : (Π (u : Nat) → {tinc 0 ≡ tsquash (tinc 0) z i : (_ : I) → Trunc Nat}) × Nat) →
                         Trunc Nat × Trunc Nat)
                     (λ (+p : (Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) × Nat) →
                       (fst p 0 @ i1, fst p 0 @ i1))
               """)

      assert msg =~ "affine variable used as reusable"

      assert {:error, msg} =
               check_src("""
               def dup-fn-reuse-dom : evidence
                 Π (z : Nat → Nat) →
                 Π (+g : Π (u : Nat) → {tinc 0 ≡ tinc (z 0) : (_ : I) → Trunc Nat}) →
                 Trunc Nat × Trunc Nat :=
                 λ (z : Nat → Nat) →
                   coe i0 i1
                     (λ (i : I) →
                       Π (+g : Π (u : Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc (z 0)) i : (_ : I) → Trunc Nat}) →
                         Trunc Nat × Trunc Nat)
                     (λ (+g : Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                       (g 0 @ i1, g 0 @ i1))
               """)

      assert msg =~ "affine variable used as reusable"

      assert {:error, msg} =
               check_src("""
               def dup-trunc-g2w-dom : evidence
                 Π (z : Trunc Nat) →
                 Π (g : (2, ω) (Π (u : Nat) → {tinc 0 ≡ z : (_ : I) → Trunc Nat})) →
                 Trunc Nat × Trunc Nat :=
                 λ (z : Trunc Nat) →
                   coe i0 i1
                     (λ (i : I) →
                       Π (g : (2, ω) (Π (u : Nat) → {tinc 0 ≡ tsquash (tinc 0) z i : (_ : I) → Trunc Nat})) →
                         Trunc Nat × Trunc Nat)
                     (λ (g : (2, ω) (Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat})) →
                       (g 0 @ i1, g 0 @ i1))
               """)

      assert msg =~ "affine variable used as reusable"

      assert {:error, msg} =
               check_src("""
               def dup-trunc-reuse-dom-dep-cod : evidence
                 Π (z : Trunc Nat) →
                 Π (f : Π (+g : Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 Π (+g : Π (u : Nat) → {tinc 0 ≡ z : (_ : I) → Trunc Nat}) →
                 {tinc 0 ≡ g 0 @ i0 : (_ : I) → Trunc Nat} :=
                 λ (z : Trunc Nat) →
                 λ (f : Π (+g : Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   coe i0 i1
                     (λ (i : I) →
                       Π (+g : Π (u : Nat) → {tinc 0 ≡ tsquash (tinc 0) z i : (_ : I) → Trunc Nat}) →
                         {tinc 0 ≡ tsquash (tinc 0) (g 0 @ i0) i : (_ : I) → Trunc Nat})
                     f
               """)

      assert msg =~ "affine variable used as reusable"

      # Linear %1 and (1, ω) outer variables captured in a reusable Pi domain cannot be dropped or duplicated.
      assert {:error, msg} =
               check_src("""
               def drop-lin-reuse-dom : evidence
                 Π (%1 z : Nat) →
                 Π (+g : Π (u : Nat) → {tinc 0 ≡ tinc z : (_ : I) → Trunc Nat}) →
                 Nat :=
                 λ (%1 z : Nat) →
                   coe i0 i1
                     (λ (i : I) →
                       Π (+g : Π (u : Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc z) i : (_ : I) → Trunc Nat}) →
                         Nat)
                     (λ (+g : Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) → 0)
               """)

      assert msg =~ "affine variable used as reusable"

      assert {:error, msg} =
               check_src("""
               def dup-lin-reuse-dom : evidence
                 Π (%1 z : Nat) →
                 Π (+g : Π (u : Nat) → {tinc 0 ≡ tinc z : (_ : I) → Trunc Nat}) →
                 Trunc Nat × Trunc Nat :=
                 λ (%1 z : Nat) →
                   coe i0 i1
                     (λ (i : I) →
                       Π (+g : Π (u : Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc z) i : (_ : I) → Trunc Nat}) →
                         Trunc Nat × Trunc Nat)
                     (λ (+g : Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                       (g 0 @ i1, g 0 @ i1))
               """)

      assert msg =~ "affine variable used as reusable"

      assert {:error, msg} =
               check_src("""
               def drop-g1w-reuse-dom : evidence
                 Π (z : (1, ω) Nat) →
                 Π (+g : Π (u : Nat) → {tinc 0 ≡ tinc z : (_ : I) → Trunc Nat}) →
                 Nat :=
                 λ (z : (1, ω) Nat) →
                   coe i0 i1
                     (λ (i : I) →
                       Π (+g : Π (u : Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc z) i : (_ : I) → Trunc Nat}) →
                         Nat)
                     (λ (+g : Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) → 0)
               """)

      assert msg =~ "affine variable used as reusable"

      # Finite reusable outer grades ([0, 2], ω) and (2, ω) captured in a reusable Pi domain
      # are refused by Muro.Grade.walk_kan whether C uses g or not.
      assert {:error, msg} =
               check_src("""
               def iv02-B-dep-C2-pair : evidence
                 Π (z : ([0, 2], ω) Nat) →
                 Π (f : Π (+g : Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) → {tinc (tinc 0, tinc 0) ≡ tinc (tinc 0, tinc 0) : (_ : I) → Trunc (Trunc Nat × Trunc Nat)}) →
                 (Π (+g : Π (u : Nat) → {tinc 0 ≡ tinc z : (_ : I) → Trunc Nat}) →
                   {tinc (tinc 0, tinc 0) ≡ tinc (g 0 @ i0, g 0 @ i0) : (_ : I) → Trunc (Trunc Nat × Trunc Nat)}) :=
                 λ (z : ([0, 2], ω) Nat) →
                 λ (f : Π (+g : Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) → {tinc (tinc 0, tinc 0) ≡ tinc (tinc 0, tinc 0) : (_ : I) → Trunc (Trunc Nat × Trunc Nat)}) →
                   coe i0 i1
                     (λ (i : I) →
                       Π (+g : Π (u : Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc z) i : (_ : I) → Trunc Nat}) →
                         {tinc (tinc 0, tinc 0) ≡ tsquash (tinc (tinc 0, tinc 0)) (tinc (g 0 @ i0, g 0 @ i0)) i : (_ : I) → Trunc (Trunc Nat × Trunc Nat)})
                     f
               """)

      assert msg =~ "grade [0, 2] does not allow ω uses"

      assert {:error, msg} =
               check_src("""
               def g2w-B-dep-C1-plus-outer : evidence
                 Π (z : (2, ω) Nat) →
                 Π (f : Π (+g : Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 (Π (+g : Π (u : Nat) → {tinc 0 ≡ tinc z : (_ : I) → Trunc Nat}) →
                   {tinc 0 ≡ g 0 @ i0 : (_ : I) → Trunc Nat}) × Nat :=
                 λ (z : (2, ω) Nat) →
                 λ (f : Π (+g : Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   (coe i0 i1
                     (λ (i : I) →
                       Π (+g : Π (u : Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc z) i : (_ : I) → Trunc Nat}) →
                         {tinc 0 ≡ tsquash (tinc 0) (g 0 @ i0) i : (_ : I) → Trunc Nat})
                     f,
                    z)
               """)

      assert msg =~ "grade 2 does not allow ω uses"

      assert {:error, msg} =
               check_src("""
               def iv02-B-nondep-dup3 : evidence
                 Π (z : ([0, 2], ω) Nat) →
                 Π (+g : Π (u : Nat) → {tinc 0 ≡ tinc z : (_ : I) → Trunc Nat}) →
                 Trunc Nat × (Trunc Nat × Trunc Nat) :=
                 λ (z : ([0, 2], ω) Nat) →
                   coe i0 i1
                     (λ (i : I) →
                       Π (+g : Π (u : Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc z) i : (_ : I) → Trunc Nat}) →
                         Trunc Nat × (Trunc Nat × Trunc Nat))
                     (λ (+g : Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                       (g 0 @ i1, (g 0 @ i1, g 0 @ i1)))
               """)

      assert msg =~ "grade [0, 2] does not allow ω uses"

      assert {:error, msg} =
               check_src("""
               def g2w-B-via-iv02-drop : evidence
                 Π (z : (2, ω) Nat) →
                 Π (g : ([0, 2], ω) (Π (u : Nat) → {tinc 0 ≡ tinc z : (_ : I) → Trunc Nat})) →
                 Nat :=
                 λ (z : (2, ω) Nat) →
                   coe i0 i1
                     (λ (i : I) →
                       Π (g : ([0, 2], ω) (Π (u : Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc z) i : (_ : I) → Trunc Nat})) →
                         Nat)
                     (λ (g : ([0, 2], ω) (Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat})) → 0)
               """)

      assert msg =~ "grade 2 does not allow ω uses"

      assert {:error, msg} =
               check_src("""
               def iv02-B-under-g3w : evidence
                 Π (z : ([0, 2], ω) Nat) →
                 Π (g : (3, ω) (Π (u : Nat) → {tinc 0 ≡ tinc z : (_ : I) → Trunc Nat})) →
                 Trunc Nat × (Trunc Nat × Trunc Nat) :=
                 λ (z : ([0, 2], ω) Nat) →
                   coe i0 i1
                     (λ (i : I) →
                       Π (g : (3, ω) (Π (u : Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc z) i : (_ : I) → Trunc Nat})) →
                         Trunc Nat × (Trunc Nat × Trunc Nat))
                     (λ (g : (3, ω) (Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat})) →
                       (g 0 @ i1, (g 0 @ i1, g 0 @ i1)))
               """)

      assert msg =~ "grade [0, 2] does not allow ω uses"

      # Positive tests: unbounded outer variables in reusable domains, affine/linear outer variables
      # in affine/linear domains or in the codomain of a Data-domain reusable Pi, and spec mode.
      assert check_src("""
             def reuse-outer-in-reuse-dom-ok : evidence
               Π (+z : Nat) →
               Π (+g : Π (u : Nat) → {tinc 0 ≡ tinc z : (_ : I) → Trunc Nat}) →
               Trunc Nat × Trunc Nat :=
               λ (+z : Nat) →
                 coe i0 i1
                   (λ (i : I) →
                     Π (+g : Π (u : Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc z) i : (_ : I) → Trunc Nat}) →
                       Trunc Nat × Trunc Nat)
                   (λ (+g : Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                     (g 0 @ i1, g 0 @ i1))

             def ww-outer-in-reuse-dom-dep-ok : evidence
               Π (z : (ω, ω) Nat) →
               Π (f : Π (+g : Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) → {tinc (tinc 0, tinc 0) ≡ tinc (tinc 0, tinc 0) : (_ : I) → Trunc (Trunc Nat × Trunc Nat)}) →
               (Π (+g : Π (u : Nat) → {tinc 0 ≡ tinc z : (_ : I) → Trunc Nat}) →
                 {tinc (tinc 0, tinc 0) ≡ tinc (g 0 @ i0, g 0 @ i0) : (_ : I) → Trunc (Trunc Nat × Trunc Nat)}) :=
               λ (z : (ω, ω) Nat) →
               λ (f : Π (+g : Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) → {tinc (tinc 0, tinc 0) ≡ tinc (tinc 0, tinc 0) : (_ : I) → Trunc (Trunc Nat × Trunc Nat)}) →
                 coe i0 i1
                   (λ (i : I) →
                     Π (+g : Π (u : Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc z) i : (_ : I) → Trunc Nat}) →
                       {tinc (tinc 0, tinc 0) ≡ tsquash (tinc (tinc 0, tinc 0)) (tinc (g 0 @ i0, g 0 @ i0)) i : (_ : I) → Trunc (Trunc Nat × Trunc Nat)})
                   f

             def iv1w-outer-in-reuse-dom-ok : evidence
               Π (z : ([1, ω], ω) Nat) →
               Π (+g : Π (u : Nat) → {tinc 0 ≡ tinc z : (_ : I) → Trunc Nat}) →
               Trunc Nat × Trunc Nat :=
               λ (z : ([1, ω], ω) Nat) →
                 coe i0 i1
                   (λ (i : I) →
                     Π (+g : Π (u : Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc z) i : (_ : I) → Trunc Nat}) →
                       Trunc Nat × Trunc Nat)
                   (λ (+g : Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                     (g 0 @ i1, g 0 @ i1))

             def ww-outer-in-g2w-dom-ok : evidence
               Π (z : (ω, ω) Nat) →
               Π (g : (2, ω) (Π (u : Nat) → {tinc 0 ≡ tinc z : (_ : I) → Trunc Nat})) →
               Trunc Nat × Trunc Nat :=
               λ (z : (ω, ω) Nat) →
                 coe i0 i1
                   (λ (i : I) →
                     Π (g : (2, ω) (Π (u : Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc z) i : (_ : I) → Trunc Nat})) →
                       Trunc Nat × Trunc Nat)
                   (λ (g : (2, ω) (Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat})) →
                     (g 0 @ i1, g 0 @ i1))

             def affine-outer-in-affine-dom-ok : evidence
               Π (z : Trunc Nat) →
               Π (g : Π (u : Nat) → {tinc 0 ≡ z : (_ : I) → Trunc Nat}) →
               Trunc Nat :=
               λ (z : Trunc Nat) →
                 coe i0 i1
                   (λ (i : I) →
                     Π (g : Π (u : Nat) → {tinc 0 ≡ tsquash (tinc 0) z i : (_ : I) → Trunc Nat}) →
                       Trunc Nat)
                   (λ (g : Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) → g 0 @ i1)

             def affine-outer-in-pathp-dom-ok : evidence
               Π (z : Trunc Nat) →
               Π (p : {tinc 0 ≡ z : (_ : I) → Trunc Nat}) →
               Trunc Nat :=
               λ (z : Trunc Nat) →
                 coe i0 i1
                   (λ (i : I) →
                     Π (p : {tinc 0 ≡ tsquash (tinc 0) z i : (_ : I) → Trunc Nat}) →
                       Trunc Nat)
                   (λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) → p @ i1)

             def linear-outer-in-linear-dom-ok : evidence
               Π (%1 z : Nat) →
               Π (%1 g : Π (u : Nat) → {tinc 0 ≡ tinc z : (_ : I) → Trunc Nat}) →
               Trunc Nat :=
               λ (%1 z : Nat) →
                 coe i0 i1
                   (λ (i : I) →
                     Π (%1 g : Π (u : Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc z) i : (_ : I) → Trunc Nat}) →
                       Trunc Nat)
                   (λ (%1 g : Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) → g 0 @ i1)

             def g1w-outer-in-affine-dom-ok : evidence
               Π (z : (1, ω) Nat) →
               Π (g : Π (u : Nat) → {tinc 0 ≡ tinc z : (_ : I) → Trunc Nat}) →
               Trunc Nat :=
               λ (z : (1, ω) Nat) →
                 coe i0 i1
                   (λ (i : I) →
                     Π (g : Π (u : Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc z) i : (_ : I) → Trunc Nat}) →
                       Trunc Nat)
                   (λ (g : Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) → g 0 @ i1)

             def g2w-outer-in-affine-dom-plus-outer-ok : evidence
               Π (z : (2, ω) Nat) →
               (Π (g : Π (u : Nat) → {tinc 0 ≡ tinc z : (_ : I) → Trunc Nat}) → Trunc Nat) × Nat :=
               λ (z : (2, ω) Nat) →
                 (coe i0 i1
                   (λ (i : I) →
                     Π (g : Π (u : Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc z) i : (_ : I) → Trunc Nat}) →
                       Trunc Nat)
                   (λ (g : Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) → g 0 @ i1),
                  z)

             def affine-outer-in-codomain-of-reuse-pi-ok : evidence
               Π (z : Trunc Nat) →
               Π (f : Π (+x : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               Π (+x : Nat) → {tinc 0 ≡ z : (_ : I) → Trunc Nat} :=
               λ (z : Trunc Nat) →
               λ (f : Π (+x : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 coe i0 i1
                   (λ (i : I) →
                     Π (+x : Nat) → {tinc 0 ≡ tsquash (tinc 0) z i : (_ : I) → Trunc Nat})
                   f

             def iv02-outer-in-codomain-of-reuse-pi-ok : evidence
               Π (z : ([0, 2], ω) Nat) →
               Π (f : Π (+x : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               Π (+x : Nat) → {tinc 0 ≡ tinc z : (_ : I) → Trunc Nat} :=
               λ (z : ([0, 2], ω) Nat) →
               λ (f : Π (+x : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 coe i0 i1
                   (λ (i : I) →
                     Π (+x : Nat) → {tinc 0 ≡ tsquash (tinc 0) (tinc z) i : (_ : I) → Trunc Nat})
                   f

             def spec-affine-outer-in-reuse-dom-ok : spec
               Π (z : Trunc Nat) →
               Π (+g : Π (u : Nat) → {tinc 0 ≡ z : (_ : I) → Trunc Nat}) →
               Trunc Nat × Trunc Nat :=
               λ (z : Trunc Nat) →
                 coe i0 i1
                   (λ (i : I) →
                     Π (+g : Π (u : Nat) → {tinc 0 ≡ tsquash (tinc 0) z i : (_ : I) → Trunc Nat}) →
                       Trunc Nat × Trunc Nat)
                   (λ (+g : Π (u : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                     (g 0 @ i1, g 0 @ i1))
             """) == :ok
    end

    test "match and binders inside coe PathP endpoints keep gamma aligned" do
      # Regression for under_kan off-by-one gamma shift: unsound Nat match acceptance
      # when an outer (ω, ω) binder sits behind an inner (2, ω) binder.
      assert {:error, msg} =
               check_src("""
               def nat-unsound-0 : evidence
                 Π (x : (ω, ω) Nat) →
                 Π (y : (2, ω) Nat) →
                 Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 {tinc 0 ≡ tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => 0) : (_ : I) → Trunc Nat} × Nat :=
                 λ (x : (ω, ω) Nat) → λ (y : (2, ω) Nat) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   (coe i0 i1
                      (λ (i : I) →
                        {tinc 0 ≡ tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => 0)) i : (_ : I) → Trunc Nat})
                      p,
                    y)
               """)

      assert msg =~ "grade 2 does not allow 0 uses"

      assert {:error, msg} =
               check_src("""
               def nat-unsound-3 : evidence
                 Π (x : (ω, ω) Nat) →
                 Π (y : (2, ω) Nat) →
                 Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 {tinc 0 ≡ tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => plus (plus k k) k) : (_ : I) → Trunc Nat} × Nat :=
                 λ (x : (ω, ω) Nat) → λ (y : (2, ω) Nat) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   (coe i0 i1
                      (λ (i : I) →
                        {tinc 0 ≡ tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => plus (plus k k) k)) i : (_ : I) → Trunc Nat})
                      p,
                    y)
               """)

      assert msg =~ "grade 2 does not allow 3 uses"

      assert {:error, msg} =
               check_src("""
               def nat-left-end-0 : evidence
                 Π (x : (ω, ω) Nat) →
                 Π (y : (2, ω) Nat) →
                 Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 {tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => 0) ≡ tinc 0 : (_ : I) → Trunc Nat} × Nat :=
                 λ (x : (ω, ω) Nat) → λ (y : (2, ω) Nat) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   (coe i0 i1
                      (λ (i : I) →
                        {tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => 0)) i ≡ tinc 0 : (_ : I) → Trunc Nat})
                      p,
                    y)
               """)

      assert msg =~ "grade 2 does not allow 0 uses"

      # Regression for under_kan off-by-one gamma shift: unsound Opt wsome acceptance.
      assert {:error, msg} =
               check_src("""
               def opt-unsound-0 : evidence
                 Π (x : (ω, ω) Nat) →
                 Π (o : (2, ω) Opt U8) →
                 Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 {tinc 0 ≡ tinc (match o motive (λ _ → Nat) | wsome v => 0 | wnone => 0) : (_ : I) → Trunc Nat} × Opt U8 :=
                 λ (x : (ω, ω) Nat) → λ (o : (2, ω) Opt U8) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   (coe i0 i1
                      (λ (i : I) →
                        {tinc 0 ≡ tsquash (tinc 0) (tinc (match o motive (λ _ → Nat) | wsome v => 0 | wnone => 0)) i : (_ : I) → Trunc Nat})
                      p,
                    o)
               """)

      assert msg =~ "grade 2 does not allow 0 uses"

      assert {:error, msg} =
               check_src("""
               def opt-unsound-3 : evidence
                 Π (x : (ω, ω) Nat) →
                 Π (o : (2, ω) Opt U8) →
                 Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 {tinc 0 ≡ tinc (match o motive (λ _ → Nat) | wsome v => plus (plus (toNat v) (toNat v)) (toNat v) | wnone => 0) : (_ : I) → Trunc Nat} × Opt U8 :=
                 λ (x : (ω, ω) Nat) → λ (o : (2, ω) Opt U8) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   (coe i0 i1
                      (λ (i : I) →
                        {tinc 0 ≡ tsquash (tinc 0) (tinc (match o motive (λ _ → Nat) | wsome v => plus (plus (toNat v) (toNat v)) (toNat v) | wnone => 0)) i : (_ : I) → Trunc Nat})
                      p,
                    o)
               """)

      assert msg =~ "grade 2 does not allow 3 uses"

      # Regression for under_kan false rejections of valid Nat and Opt matches,
      # plus pred_grade inheriting reusable (+n / +o) outer and inner binders.
      assert check_src("""
             def nat-valid-2 : evidence
               Π (y : (2, ω) Nat) →
               Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               {tinc 0 ≡ tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => plus k k) : (_ : I) → Trunc Nat} × Nat :=
               λ (y : (2, ω) Nat) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 (coe i0 i1
                    (λ (i : I) →
                      {tinc 0 ≡ tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => plus k k)) i : (_ : I) → Trunc Nat})
                    p,
                  y)

             def nat-valid-omega : evidence
               Π (y : (ω, ω) Nat) →
               Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               {tinc 0 ≡ tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => plus k k) : (_ : I) → Trunc Nat} :=
               λ (y : (ω, ω) Nat) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 coe i0 i1
                   (λ (i : I) →
                     {tinc 0 ≡ tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => plus k k)) i : (_ : I) → Trunc Nat})
                   p

             def nat-valid-2-under-1 : evidence
               Π (x : (1, ω) Nat) →
               Π (y : (2, ω) Nat) →
               Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               {tinc 0 ≡ tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => plus k k) : (_ : I) → Trunc Nat} × (Nat × Nat) :=
               λ (x : (1, ω) Nat) → λ (y : (2, ω) Nat) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 (coe i0 i1
                    (λ (i : I) →
                      {tinc 0 ≡ tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => plus k k)) i : (_ : I) → Trunc Nat})
                    p,
                  (x, y))

             def opt-valid-2 : evidence
               Π (x : (1, ω) Nat) →
               Π (o : (2, ω) Opt U8) →
               Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               {tinc 0 ≡ tinc (match o motive (λ _ → Nat) | wsome v => plus (toNat v) (toNat v) | wnone => 0) : (_ : I) → Trunc Nat} × (Nat × Opt U8) :=
               λ (x : (1, ω) Nat) → λ (o : (2, ω) Opt U8) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 (coe i0 i1
                    (λ (i : I) →
                      {tinc 0 ≡ tsquash (tinc 0) (tinc (match o motive (λ _ → Nat) | wsome v => plus (toNat v) (toNat v) | wnone => 0)) i : (_ : I) → Trunc Nat})
                    p,
                  (x, o))

             def outer-reuse-nat : evidence
               Π (+n : Nat) →
               Π (y : (1, ω) Nat) →
               Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               {tinc 0 ≡ tinc (plus y (match n motive (λ _ → Nat) | 0 => 0 | suc k => plus k k)) : (_ : I) → Trunc Nat} :=
               λ (+n : Nat) → λ (y : (1, ω) Nat) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 coe i0 i1
                   (λ (i : I) →
                     {tinc 0 ≡ tsquash (tinc 0) (tinc (plus y (match n motive (λ _ → Nat) | 0 => 0 | suc k => plus k k))) i : (_ : I) → Trunc Nat})
                   p

             def outer-reuse-opt : evidence
               Π (+o : Opt U8) →
               Π (y : (1, ω) Nat) →
               Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               {tinc 0 ≡ tinc (plus y (match o motive (λ _ → Nat) | wsome v => plus (toNat v) (toNat v) | wnone => 0)) : (_ : I) → Trunc Nat} :=
               λ (+o : Opt U8) → λ (y : (1, ω) Nat) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 coe i0 i1
                   (λ (i : I) →
                     {tinc 0 ≡ tsquash (tinc 0) (tinc (plus y (match o motive (λ _ → Nat) | wsome v => plus (toNat v) (toNat v) | wnone => 0))) i : (_ : I) → Trunc Nat})
                   p

             def inner-reuse-lam : evidence
               Π (y : (1, ω) Nat) →
               Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               {tinc 0 ≡ tinc ((λ (+z : Nat) → match z motive (λ _ → Nat) | 0 => 0 | suc k => plus k k) y) : (_ : I) → Trunc Nat} :=
               λ (y : (1, ω) Nat) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 coe i0 i1
                   (λ (i : I) →
                     {tinc 0 ≡ tsquash (tinc 0) (tinc ((λ (+z : Nat) → match z motive (λ _ → Nat) | 0 => 0 | suc k => plus k k) y)) i : (_ : I) → Trunc Nat})
                   p

             def nested-reuse-match : evidence
               Π (+n : Nat) →
               Π (y : (1, ω) Nat) →
               Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               {tinc 0 ≡ tinc (plus y (match n motive (λ _ → Nat) | 0 => 0 | suc k => match k motive (λ _ → Nat) | 0 => 0 | suc m => plus m m)) : (_ : I) → Trunc Nat} :=
               λ (+n : Nat) → λ (y : (1, ω) Nat) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 coe i0 i1
                   (λ (i : I) →
                     {tinc 0 ≡ tsquash (tinc 0) (tinc (plus y (match n motive (λ _ → Nat) | 0 => 0 | suc k => match k motive (λ _ → Nat) | 0 => 0 | suc m => plus m m))) i : (_ : I) → Trunc Nat})
                   p
             """) == :ok

      # Additional binding forms inside coe PathP endpoints: inner graded λ, letp,
      # mdata, nested coe, hcom, 2D PathP/plam, Pi (codomain and domain), and trec.
      assert check_src("""
             data PairN : Type where
               mk : Π (a : Nat) → Π (b : Nat) → PairN

             def inner-graded-lam-ok : evidence
               Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               {tinc 0 ≡ tinc ((λ (z : (2, ω) Nat) → plus z z) 0) : (_ : I) → Trunc Nat} :=
               λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 coe i0 i1
                   (λ (i : I) →
                     {tinc 0 ≡ tsquash (tinc 0) (tinc ((λ (z : (2, ω) Nat) → plus z z) 0)) i : (_ : I) → Trunc Nat})
                   p

             def letp-ok : evidence
               Π (x : (1, ω) Nat) →
               Π (y : (2, ω) Nat) →
               Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               {tinc 0 ≡ tinc (let (a, b) = (0, 0) in match y motive (λ _ → Nat) | 0 => a | suc k => plus b (plus k k)) : (_ : I) → Trunc Nat} × (Nat × Nat) :=
               λ (x : (1, ω) Nat) → λ (y : (2, ω) Nat) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 (coe i0 i1
                    (λ (i : I) →
                      {tinc 0 ≡ tsquash (tinc 0) (tinc (let (a, b) = (0, 0) in match y motive (λ _ → Nat) | 0 => a | suc k => plus b (plus k k))) i : (_ : I) → Trunc Nat})
                    p,
                  (x, y))

             def mdata-ok : evidence
               Π (x : (1, ω) Nat) →
               Π (y : (2, ω) Nat) →
               Π (d : PairN) →
               Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               {tinc 0 ≡ tinc (match d motive (λ _ → Nat) | mk a b => match y motive (λ _ → Nat) | 0 => a | suc k => plus b (plus k k)) : (_ : I) → Trunc Nat} × (Nat × Nat) :=
               λ (x : (1, ω) Nat) → λ (y : (2, ω) Nat) → λ (d : PairN) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 (coe i0 i1
                    (λ (i : I) →
                      {tinc 0 ≡ tsquash (tinc 0) (tinc (match d motive (λ _ → Nat) | mk a b => match y motive (λ _ → Nat) | 0 => a | suc k => plus b (plus k k))) i : (_ : I) → Trunc Nat})
                    p,
                  (x, y))

             def nested-coe-ok : evidence
               Π (x : (1, ω) Nat) →
               Π (y : (2, ω) Nat) →
               Π (q : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               {tinc 0 ≡ (coe i0 i1 (λ (j : I) → {tinc 0 ≡ tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => plus k k)) j : (_ : I) → Trunc Nat}) q) @ i1 : (_ : I) → Trunc Nat} × (Nat × Nat) :=
               λ (x : (1, ω) Nat) → λ (y : (2, ω) Nat) →
               λ (q : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 (coe i0 i1
                    (λ (i : I) →
                      {tinc 0 ≡ tsquash (tinc 0) ((coe i0 i1 (λ (j : I) → {tinc 0 ≡ tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => plus k k)) j : (_ : I) → Trunc Nat}) q) @ i1) i : (_ : I) → Trunc Nat})
                    p,
                  (x, y))

             def hcom-ok : evidence
               Π (x : (1, ω) Nat) →
               Π (y : (2, ω) Nat) →
               Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               {tinc 0 ≡ hcom i0 i1 (λ (_ : I) → Trunc Nat) i1 (λ (_ : I) → tinc 0) (λ (k : I) → tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc m => plus m m)) k) (λ (_ : I) → tinc 0) : (_ : I) → Trunc Nat} × (Nat × Nat) :=
               λ (x : (1, ω) Nat) → λ (y : (2, ω) Nat) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 (coe i0 i1
                    (λ (i : I) →
                      {tinc 0 ≡ tsquash (tinc 0) (hcom i0 i1 (λ (_ : I) → Trunc Nat) i1 (λ (_ : I) → tinc 0) (λ (k : I) → tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc m => plus m m)) k) (λ (_ : I) → tinc 0)) i : (_ : I) → Trunc Nat})
                    p,
                  (x, y))

             def path2d-plam-ok : evidence
               Π (x : (1, ω) Nat) →
               Π (y : (2, ω) Nat) →
               Π (sq : {(λ (k : I) → tsquash (tinc 0) (tinc 0) k) ≡ (λ (k : I) → tsquash (tinc 0) (tinc 0) k) : (_ : I) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}}) →
               {(λ (k : I) → tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc m => plus m m)) k) ≡ (λ (k : I) → tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc m => plus m m)) k)
                : (_ : I) → {tinc 0 ≡ tinc (match y motive (λ _ → Nat) | 0 => 0 | suc m => plus m m) : (_ : I) → Trunc Nat}} × Nat :=
               λ (x : (1, ω) Nat) → λ (y : (2, ω) Nat) →
               λ (sq : {(λ (k : I) → tsquash (tinc 0) (tinc 0) k) ≡ (λ (k : I) → tsquash (tinc 0) (tinc 0) k) : (_ : I) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}}) →
                 (coe i0 i1
                    (λ (i : I) →
                      {(λ (k : I) → tsquash (tinc 0) (tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc m => plus m m)) i) k)
                       ≡
                       (λ (k : I) → tsquash (tinc 0) (tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc m => plus m m)) i) k)
                       : (_ : I) → {tinc 0 ≡ tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc m => plus m m)) i : (_ : I) → Trunc Nat}})
                    sq,
                  x)

             def pi-cod-and-dom-ok : evidence
               Π (x : (1, ω) Nat) →
               Π (y : (2, ω) Nat) →
               Π (g : Π (z : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               (Π (z : Nat) → {tinc 0 ≡ tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => plus k k) : (_ : I) → Trunc Nat}) × (Nat × Nat) :=
               λ (x : (1, ω) Nat) → λ (y : (2, ω) Nat) →
               λ (g : Π (z : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 (coe i0 i1
                    (λ (i : I) →
                      Π (z : Nat) →
                        {tinc 0 ≡ tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => plus k k)) i : (_ : I) → Trunc Nat})
                    g,
                  (x, y))

             def pi-dom-pathp-ok : evidence
               Π (x : (1, ω) Nat) →
               Π (y : (2, ω) Nat) →
               Π (g : Π (q : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) → Nat) →
               (Π (q : {tinc 0 ≡ tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => plus k k) : (_ : I) → Trunc Nat}) → Nat) × (Nat × Nat) :=
               λ (x : (1, ω) Nat) → λ (y : (2, ω) Nat) →
               λ (g : Π (q : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) → Nat) →
                 (coe i0 i1
                    (λ (i : I) →
                      Π (q : {tinc 0 ≡ tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => plus k k)) i : (_ : I) → Trunc Nat}) → Nat)
                    g,
                  (x, y))

             def trec-ok : evidence
               Π (x : (1, ω) Nat) →
               Π (y : (2, ω) Nat) →
               Π (t : Trunc Nat) →
               Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
               {tinc 0 ≡ trec Nat (Trunc Nat) (λ (a : Trunc Nat) → λ (b : Trunc Nat) → λ (k : I) → tsquash a b k) (λ (n : Nat) → tinc (plus n (match y motive (λ _ → Nat) | 0 => 0 | suc m => plus m m))) t : (_ : I) → Trunc Nat} × (Nat × Nat) :=
               λ (x : (1, ω) Nat) → λ (y : (2, ω) Nat) → λ (t : Trunc Nat) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 (coe i0 i1
                    (λ (i : I) →
                      {tinc 0 ≡ tsquash (tinc 0) (trec Nat (Trunc Nat) (λ (a : Trunc Nat) → λ (b : Trunc Nat) → λ (k : I) → tsquash a b k) (λ (n : Nat) → tinc (plus n (match y motive (λ _ → Nat) | 0 => 0 | suc m => plus m m))) t) i : (_ : I) → Trunc Nat})
                    p,
                  (x, y))
             """) == :ok

      # Soundness refusals across nested coe, letp, mdata, hcom, 2D PathP/plam,
      # Pi codomain/domain, inner graded λ, and trec.
      assert {:error, msg} =
               check_src("""
               def nested-coe-bad : evidence
                 Π (x : (ω, ω) Nat) →
                 Π (y : (2, ω) Nat) →
                 Π (q : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 {tinc 0 ≡ (coe i0 i1 (λ (j : I) → {tinc 0 ≡ tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => 0)) j : (_ : I) → Trunc Nat}) q) @ i1 : (_ : I) → Trunc Nat} × Nat :=
                 λ (x : (ω, ω) Nat) → λ (y : (2, ω) Nat) →
                 λ (q : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   (coe i0 i1
                      (λ (i : I) →
                        {tinc 0 ≡ tsquash (tinc 0) ((coe i0 i1 (λ (j : I) → {tinc 0 ≡ tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => 0)) j : (_ : I) → Trunc Nat}) q) @ i1) i : (_ : I) → Trunc Nat})
                      p,
                    y)
               """)

      assert msg =~ "grade 2 does not allow 0 uses"

      assert {:error, msg} =
               check_src("""
               def letp-bad : evidence
                 Π (x : (ω, ω) Nat) →
                 Π (y : (2, ω) Nat) →
                 Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 {tinc 0 ≡ tinc (let (a, b) = (0, 0) in match y motive (λ _ → Nat) | 0 => a | suc k => b) : (_ : I) → Trunc Nat} × Nat :=
                 λ (x : (ω, ω) Nat) → λ (y : (2, ω) Nat) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   (coe i0 i1
                      (λ (i : I) →
                        {tinc 0 ≡ tsquash (tinc 0) (tinc (let (a, b) = (0, 0) in match y motive (λ _ → Nat) | 0 => a | suc k => b)) i : (_ : I) → Trunc Nat})
                      p,
                    y)
               """)

      assert msg =~ "grade 2 does not allow 0 uses"

      assert {:error, msg} =
               check_src("""
               data PairN : Type where
                 mk : Π (a : Nat) → Π (b : Nat) → PairN

               def mdata-bad : evidence
                 Π (x : (ω, ω) Nat) →
                 Π (y : (2, ω) Nat) →
                 Π (d : PairN) →
                 Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 {tinc 0 ≡ tinc (match d motive (λ _ → Nat) | mk a b => match y motive (λ _ → Nat) | 0 => a | suc k => b) : (_ : I) → Trunc Nat} × Nat :=
                 λ (x : (ω, ω) Nat) → λ (y : (2, ω) Nat) → λ (d : PairN) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   (coe i0 i1
                      (λ (i : I) →
                        {tinc 0 ≡ tsquash (tinc 0) (tinc (match d motive (λ _ → Nat) | mk a b => match y motive (λ _ → Nat) | 0 => a | suc k => b)) i : (_ : I) → Trunc Nat})
                      p,
                    y)
               """)

      assert msg =~ "grade 2 does not allow 0 uses"

      assert {:error, msg} =
               check_src("""
               def hcom-bad : evidence
                 Π (x : (ω, ω) Nat) →
                 Π (y : (2, ω) Nat) →
                 Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 {tinc 0 ≡ hcom i0 i1 (λ (_ : I) → Trunc Nat) i1 (λ (_ : I) → tinc 0) (λ (k : I) → tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc m => 0)) k) (λ (_ : I) → tinc 0) : (_ : I) → Trunc Nat} × Nat :=
                 λ (x : (ω, ω) Nat) → λ (y : (2, ω) Nat) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   (coe i0 i1
                      (λ (i : I) →
                        {tinc 0 ≡ tsquash (tinc 0) (hcom i0 i1 (λ (_ : I) → Trunc Nat) i1 (λ (_ : I) → tinc 0) (λ (k : I) → tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc m => 0)) k) (λ (_ : I) → tinc 0)) i : (_ : I) → Trunc Nat})
                      p,
                    y)
               """)

      assert msg =~ "grade 2 does not allow 0 uses"

      assert {:error, msg} =
               check_src("""
               def path2d-plam-bad : evidence
                 Π (x : (ω, ω) Nat) →
                 Π (y : (2, ω) Nat) →
                 Π (sq : {(λ (k : I) → tsquash (tinc 0) (tinc 0) k) ≡ (λ (k : I) → tsquash (tinc 0) (tinc 0) k) : (_ : I) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}}) →
                 {(λ (k : I) → tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc m => 0)) k) ≡ (λ (k : I) → tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc m => 0)) k)
                  : (_ : I) → {tinc 0 ≡ tinc (match y motive (λ _ → Nat) | 0 => 0 | suc m => 0) : (_ : I) → Trunc Nat}} :=
                 λ (x : (ω, ω) Nat) → λ (y : (2, ω) Nat) →
                 λ (sq : {(λ (k : I) → tsquash (tinc 0) (tinc 0) k) ≡ (λ (k : I) → tsquash (tinc 0) (tinc 0) k) : (_ : I) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}}) →
                   coe i0 i1
                     (λ (i : I) →
                       {(λ (k : I) → tsquash (tinc 0) (tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc m => 0)) i) k)
                        ≡
                        (λ (k : I) → tsquash (tinc 0) (tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc m => 0)) i) k)
                        : (_ : I) → {tinc 0 ≡ tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc m => 0)) i : (_ : I) → Trunc Nat}})
                     sq
               """)

      assert msg =~ "grade 2 does not allow 0 uses"

      assert {:error, msg} =
               check_src("""
               def pi-cod-bad : evidence
                 Π (x : (ω, ω) Nat) →
                 Π (y : (2, ω) Nat) →
                 Π (g : Π (z : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 (Π (z : Nat) → {tinc 0 ≡ tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => 0) : (_ : I) → Trunc Nat}) × Nat :=
                 λ (x : (ω, ω) Nat) → λ (y : (2, ω) Nat) →
                 λ (g : Π (z : Nat) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   (coe i0 i1
                      (λ (i : I) →
                        Π (z : Nat) →
                          {tinc 0 ≡ tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => 0)) i : (_ : I) → Trunc Nat})
                      g,
                    y)
               """)

      assert msg =~ "grade 2 does not allow 0 uses"

      assert {:error, msg} =
               check_src("""
               def pi-dom-bad : evidence
                 Π (x : (ω, ω) Nat) →
                 Π (y : (2, ω) Nat) →
                 Π (g : Π (q : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) → Nat) →
                 (Π (q : {tinc 0 ≡ tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => 0) : (_ : I) → Trunc Nat}) → Nat) × Nat :=
                 λ (x : (ω, ω) Nat) → λ (y : (2, ω) Nat) →
                 λ (g : Π (q : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) → Nat) →
                   (coe i0 i1
                      (λ (i : I) →
                        Π (q : {tinc 0 ≡ tsquash (tinc 0) (tinc (match y motive (λ _ → Nat) | 0 => 0 | suc k => 0)) i : (_ : I) → Trunc Nat}) → Nat)
                      g,
                    y)
               """)

      assert msg =~ "grade 2 does not allow 0 uses"

      assert {:error, msg} =
               check_src("""
               def inner-graded-lam-bad : evidence
                 Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 {tinc 0 ≡ tinc ((λ (z : (2, ω) Nat) → plus z (match z motive (λ _ → Nat) | 0 => 0 | suc k => plus (plus k k) k)) 0) : (_ : I) → Trunc Nat} :=
                 λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   coe i0 i1
                     (λ (i : I) →
                       {tinc 0 ≡ tsquash (tinc 0) (tinc ((λ (z : (2, ω) Nat) → plus z (match z motive (λ _ → Nat) | 0 => 0 | suc k => plus (plus k k) k)) 0)) i : (_ : I) → Trunc Nat})
                     p
               """)

      assert msg =~ "grade 2 does not allow 3 uses"

      assert {:error, msg} =
               check_src("""
               def trec-bad : evidence
                 Π (x : (ω, ω) Nat) →
                 Π (y : (2, ω) Nat) →
                 Π (t : Trunc Nat) →
                 Π (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                 {tinc 0 ≡ trec Nat (Trunc Nat) (λ (a : Trunc Nat) → λ (b : Trunc Nat) → λ (k : I) → tsquash a b k) (λ (n : Nat) → tinc (plus n (match y motive (λ _ → Nat) | 0 => 0 | suc m => 0))) t : (_ : I) → Trunc Nat} × Nat :=
                 λ (x : (ω, ω) Nat) → λ (y : (2, ω) Nat) → λ (t : Trunc Nat) → λ (p : {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}) →
                   (coe i0 i1
                      (λ (i : I) →
                        {tinc 0 ≡ tsquash (tinc 0) (trec Nat (Trunc Nat) (λ (a : Trunc Nat) → λ (b : Trunc Nat) → λ (k : I) → tsquash a b k) (λ (n : Nat) → tinc (plus n (match y motive (λ _ → Nat) | 0 => 0 | suc m => 0))) t) i : (_ : I) → Trunc Nat})
                      p,
                    y)
               """)

      assert msg =~ "grade 2 does not allow 0 uses"
    end

    test "repr handles data types carrying erased Trunc fields" do
      src = """
      data Flag : Type where
        yes : Flag
        no : Flag

      def Witness : spec Type → Type :=
        λ (A : Type) → Trunc A

      def PickTrunc : spec Flag → Type :=
        λ (f : Flag) →
          match f motive (λ _ → Type)
            | yes => Trunc Nat
            | no => Trunc Empty

      data Stamped : Type where
        mk : Π (+n : Nat) → Π (-w : Trunc Nat) → Stamped

      repr Stamped := integer

      data Aliased : Type where
        amk : Π (+n : Nat) → Π (-w : Witness Nat) → Π (-p : PickTrunc yes) → Aliased

      repr Aliased := integer
      """

      assert check_src(src) == :ok
      assert {:ok, book} = Parser.parse(src)
      full = Prelude.for_check(book)
      assert {:ok, _} = Muro.Repr.plans(full, Muro.Emit.elixir_names(full))
      assert {:ok, _} = Muro.Emit.Go.Repr.plans(full)

      tmp =
        Path.join(
          System.tmp_dir!(),
          "muro_trunc_repr_#{System.unique_integer([:positive])}.muro"
        )

      mod_name = Module.concat(Muro, :"TruncReprOut#{System.unique_integer([:positive])}")

      try do
        File.write!(tmp, src)
        assert {:ok, elixir_src} = Muro.emit_file(tmp, mod_name)
        Code.compile_string(elixir_src)

        assert {:ok, {:mk, 7}, table1} = mod_name.decode_stamped(7)
        assert mod_name.encode_stamped({:mk, 7}, table1) == 7

        assert {:ok, {:amk, 9}, table2} = mod_name.decode_aliased(9)
        assert mod_name.encode_aliased({:amk, 9}, table2) == 9
      after
        File.rm(tmp)
      end
    end

    test "erased Trunc arguments and fields work across IR, Emit, MBI, Mutate, Fill, Explore, WGSL, and LSP" do
      tmp =
        Path.join(
          System.tmp_dir!(),
          "muro_trunc_tools_#{System.unique_integer([:positive])}.muro"
        )

      src = """
      data Stamped : Type where
        stamped : Π (n : Nat) → Π (-w : Trunc Nat) → Stamped

      def make-stamped : run Π (n : Nat) → Π (-w : Trunc Nat) → Stamped :=
        λ (n : Nat) → λ (-w : Trunc Nat) → stamped n w

      def keep-trunc : run Π (n : Nat) → Π (-w : Trunc Nat) → Nat :=
        λ (n : Nat) → λ (-w : Trunc Nat) →
          match make-stamped n w motive (λ _ → Nat)
            | stamped k _ => k

      def run-trunc : run Π (+n : Nat) → Nat :=
        λ (+n : Nat) → keep-trunc n (tinc n)

      def run-trunc-ok : evidence {run-trunc 5 ≡ 5 : Nat} := refl
      """

      try do
        File.write!(tmp, src)
        assert Muro.check_file(tmp) == :ok
        assert {:ok, elixir_src} = Muro.emit_file(tmp, Muro.TruncToolsOut)
        assert elixir_src =~ "def run_trunc("

        assert {:ok, book} = Load.file(tmp)
        assert {:ok, ir_funs} = Muro.IR.elaborate(Prelude.for_emit(book))
        assert Enum.find(ir_funs, &(&1.name == "keep-trunc")).params == [{"n", :nat, :affine}]

        assert {:ok, mut_report} = Muro.Mutate.report(tmp)
        assert mut_report.mutants != []
      after
        File.rm(tmp)
      end

      # MBI: direct erase refuses truncation forms, and emit_mbi erases a Trunc parameter on a graded run.
      assert Muro.Emit.Mbi.erase({:trunc, :nat}) == {:error, "trunc"}
      assert Muro.Emit.Mbi.erase({:tinc, :ze}) == {:error, "trunc"}
      assert Muro.Emit.Mbi.erase({:tsquash, :ze, :ze, :i0}) == {:error, "trunc"}
      assert Muro.Emit.Mbi.erase({:trec, :nat, :nat, :ze, :ze, :ze}) == {:error, "trunc"}

      mbi_dir =
        Path.join(System.tmp_dir!(), "muro_trunc_mbi_#{System.unique_integer([:positive])}")

      mbi_path = Path.join(mbi_dir, "graded_trunc.muro")

      mbi_src = """
      def bump : run Π (n : (1, 0) Nat) → Π (-w : Trunc Nat) → Nat :=
        λ (n : (1, 0) Nat) → λ (-w : Trunc Nat) → suc n
      """

      try do
        File.mkdir_p!(mbi_dir)
        File.write!(mbi_path, mbi_src)
        assert Muro.check_file(mbi_path) == :ok
        assert {:ok, [mbi_file]} = Muro.emit_mbi(mbi_path)
        assert File.read!(mbi_file) =~ "(glam (1 0) (glam (0 0) (gsu (gvar 1))))"
      after
        File.rm_rf(mbi_dir)
      end

      # Explore: dependency edges flow through Trunc, tinc, tsquash, and trec.
      explore_src = """
      def propNat : evidence Π (a : Trunc Nat) → Π (b : Trunc Nat) → {a ≡ b : (_ : I) → Trunc Nat} :=
        λ (a : Trunc Nat) → λ (b : Trunc Nat) → λ (i : I) → tsquash a b i

      def base : run Nat := 0

      def use-trunc : evidence Trunc Nat :=
        trec Nat (Trunc Nat) propNat (λ (n : Nat) → tinc n) (tsquash (tinc base) (tinc 1) i0)
      """

      assert {:ok, explore_book} = Parser.parse(explore_src)
      graph = Muro.Explore.graph(explore_book)
      use_id = Enum.find(graph.nodes, &(&1.name == "use-trunc")).id
      prop_id = Enum.find(graph.nodes, &(&1.name == "propNat")).id
      base_id = Enum.find(graph.nodes, &(&1.name == "base")).id
      assert Enum.any?(graph.edges, &(&1.from == use_id and &1.to == prop_id))
      assert Enum.any?(graph.edges, &(&1.from == use_id and &1.to == base_id))

      # WGSL: Trunc in an erased type argument passes value_free/3 and seal/3 cleanly.
      wgsl_src = """
      import "std:gpu.muro"

      data Tag : U32 → Type where
        mkTag : Π (-v : U32) → Tag v

      def base32 : run U32 := toU32 1

      def ignoreType : run Π (-A : Type) → Π (z : U32) → U32 :=
        λ (-A : Type) → λ (z : U32) → addi z base32

      def withTrunc : run Π (-A : Type) → Π (z : U32) → U32 :=
        λ (-A : Type) → λ (z : U32) → ignoreType (Trunc (Tag base32)) z

      def truncArg : run Π (+base32 : U32) → Π (-n : Nat) → Π (xs : Vec U32 n) → Vec U32 n :=
        λ (+base32 : U32) → λ (-n : Nat) → λ (xs : Vec U32 n) →
          gmap U32 U32 n (λ (x : U32) → withTrunc (Trunc (Tag x)) (addi x base32)) xs
      """

      wgsl_tmp =
        Path.join(System.tmp_dir!(), "muro_trunc_wgsl_#{System.unique_integer([:positive])}.muro")

      try do
        File.write!(wgsl_tmp, wgsl_src)
        assert Muro.check_file(wgsl_tmp) == :ok
        assert {:ok, wgsl_text} = Muro.emit_wgsl(wgsl_tmp)
        assert wgsl_text =~ "// kernel truncArg\n"
        refute wgsl_text =~ "// refused truncArg:"
      after
        File.rm(wgsl_tmp)
      end

      fill_src = """
      def witness0 : evidence Trunc Nat := tinc 0
      def need-trunc : evidence Trunc Nat := ?
      """

      fill_tmp =
        Path.join(
          System.tmp_dir!(),
          "muro_trunc_fill_#{System.unique_integer([:positive])}.muro"
        )

      try do
        File.write!(fill_tmp, fill_src)
        assert {:ok, _res} = Muro.Fill.fill(fill_tmp, name: "need-trunc")
        assert File.read!(fill_tmp) =~ "def need-trunc : evidence Trunc Nat := witness0"
      after
        File.rm(fill_tmp)
      end

      lsp_src = """
      def empty-prop : evidence Π (x : Empty) → Π (y : Empty) → {x ≡ y : (_ : I) → Empty} :=
        λ (x : Empty) →
          matchEmpty x motive (λ u → Π (y : Empty) → {u ≡ y : (_ : I) → Empty})

      def use-trec : evidence Π (e : Trunc Empty) → Empty :=
        λ (e : Trunc Empty) →
          trec Empty Empty empty-prop (λ (z : Empty) → z) e
      """

      lsp_path = Path.join(System.tmp_dir!(), "muro_trunc_lsp.muro")
      analysis = Muro.Lsp.Analyze.analyze(lsp_path, lsp_src)
      assert analysis.diagnostics == []

      hover_e = Muro.Lsp.Analyze.hover(analysis, %{"line" => 5, "character" => 5})
      assert hover_e["contents"]["value"] =~ "Trunc Empty"
    end
  end

  describe "walled set-quotients (Quot, qcls, qeq, qsquash, qind)" do
    test "examples/path_quot_bag.muro checks with no axioms and erases Quot evidence on emit" do
      assert Muro.check_file("examples/path_quot_bag.muro") == :ok
      assert {:ok, book} = Load.file("examples/path_quot_bag.muro")
      assert {:ok, db} = Ast.book_to_db(Prelude.for_check(book))
      assert Axiom.report(db) == {:ok, []}

      assert {:ok, elixir_src} =
               Muro.emit_file("examples/path_quot_bag.muro", Muro.PathQuotBagOut)

      assert elixir_src =~ "def mergeWithBagComm("
      assert elixir_src =~ "def sampleBagMerge do"
      refute elixir_src =~ "bagAppend"
      refute elixir_src =~ "quotIndPath"
      refute elixir_src =~ "qind"
    end

    test "qeq, qsquash, qind compute judgmentally, bdry projects endpoints, and Print.term round-trips" do
      {:ok, path_std} = Muro.Std.source("path.muro")

      src =
        path_std <>
          "\n" <>
          """
          def AllRel : spec Nat → Nat → Type :=
            λ (_ : Nat) → λ (_ : Nat) → Unit

          def QNat : spec Type :=
            Quot Nat AllRel

          def qeq-left : evidence {qeq 3 8 tt i0 ≡ qcls 3 : QNat} :=
            refl

          def qeq-right : evidence {qeq 3 8 tt i1 ≡ qcls 8 : QNat} :=
            refl

          def qsquash-left : evidence
            Π (p : {qcls 3 ≡ qcls 8 : (_ : I) → QNat}) →
            Π (q : {qcls 3 ≡ qcls 8 : (_ : I) → QNat}) →
            {qsquash p q i0 ≡ p : {qcls 3 ≡ qcls 8 : (_ : I) → QNat}} :=
            λ (p : {qcls 3 ≡ qcls 8 : (_ : I) → QNat}) →
            λ (q : {qcls 3 ≡ qcls 8 : (_ : I) → QNat}) →
              refl

          def qsquash-right : evidence
            Π (p : {qcls 3 ≡ qcls 8 : (_ : I) → QNat}) →
            Π (q : {qcls 3 ≡ qcls 8 : (_ : I) → QNat}) →
            {qsquash p q i1 ≡ q : {qcls 3 ≡ qcls 8 : (_ : I) → QNat}} :=
            λ (p : {qcls 3 ≡ qcls 8 : (_ : I) → QNat}) →
            λ (q : {qcls 3 ≡ qcls 8 : (_ : I) → QNat}) →
              refl

          def qind-beta : evidence
            {qrec Nat AllRel (Trunc Nat)
              (truncIsSet Nat)
              (λ (_ : Nat) → tinc 0)
              (λ (_ : Nat) → λ (_ : Nat) → λ (_ : Unit) → reflP (Trunc Nat) (tinc 0))
              (qcls 42) ≡ tinc 0 : Trunc Nat} :=
            refl

          def qrec-qeq-check : evidence
            {(λ (i : I) →
               qrec Nat AllRel (Trunc Nat)
                 (truncIsSet Nat)
                 (λ (_ : Nat) → tinc 0)
                 (λ (_ : Nat) → λ (_ : Nat) → λ (_ : Unit) → reflP (Trunc Nat) (tinc 0))
                 (qeq 1 2 tt i)) ≡
             (λ (i : I) → reflP (Trunc Nat) (tinc 0) @ i) :
               (_ : I) → {tinc 0 ≡ tinc 0 : (_ : I) → Trunc Nat}} :=
            qrec_qeq Nat AllRel (Trunc Nat)
              (truncIsSet Nat)
              (λ (_ : Nat) → tinc 0)
              (λ (_ : Nat) → λ (_ : Nat) → λ (_ : Unit) → reflP (Trunc Nat) (tinc 0))
              1 2 tt

          def qsquash-bdry : evidence
            Π (p : {qcls 3 ≡ qcls 8 : (_ : I) → QNat}) →
            Π (q : {qcls 3 ≡ qcls 8 : (_ : I) → QNat}) →
            {p ≡ q : (_ : I) → {qcls 3 ≡ qcls 8 : (_ : I) → QNat}} :=
            λ (p : {qcls 3 ≡ qcls 8 : (_ : I) → QNat}) →
            λ (q : {qcls 3 ≡ qcls 8 : (_ : I) → QNat}) →
              λ (i : I) → qsquash p q i

          def ConstQ : spec Π (_ : Nat) → Type :=
            λ (_ : Nat) → QNat

          def qsquash-reducible-line : evidence
            Π (line : {0 ≡ 0 : (_ : I) → Nat}) →
            Π (p : {qcls 3 ≡ qcls 8 : (i : I) → ConstQ (line @ i)}) →
            Π (q : {qcls 3 ≡ qcls 8 : (i : I) → ConstQ (line @ i)}) →
            {qcls 3 ≡ qcls 8 : (i : I) → ConstQ (line @ i)} :=
            λ (line : {0 ≡ 0 : (_ : I) → Nat}) →
            λ (p : {qcls 3 ≡ qcls 8 : (i : I) → ConstQ (line @ i)}) →
            λ (q : {qcls 3 ≡ qcls 8 : (i : I) → ConstQ (line @ i)}) →
              qsquash p q i0
          """

      assert check_src(src) == :ok

      for {ty_s, body_s} <- [
            {"Type", "Quot Nat (λ (_ : Nat) → λ (_ : Nat) → Unit)"},
            {"Quot Nat R", "qcls (suc 0)"},
            {"Quot Nat R", "qeq 0 1 tt i0"},
            {"{qcls 0 ≡ qcls 1 : (_ : I) → Quot Nat R}", "qsquash p q i0"},
            {"B e",
             "qind Nat R B h (λ (n : Nat) → f n) (λ (a : Nat) → λ (b : Nat) → λ (rel : R a b) → resp a b rel) e"}
          ] do
        {:ok, [d]} = Parser.parse("def sample : spec #{ty_s} := #{body_s}\n")
        {:ok, db_body} = Ast.to_db(d.body, [], Ast.book_scope([d]))
        printed = Muro.Print.term(db_body, [])
        {:ok, [d2]} = Parser.parse("def sample : spec #{ty_s} := " <> printed <> "\n")
        {:ok, db_body2} = Ast.to_db(d2.body, [], Ast.book_scope([d2]))
        assert db_body2 == db_body
      end
    end

    test "set-quotients enforce mode wall, Kan exclusion, positivity, descent, and affinity" do
      rel = "(λ (_ : Nat) → λ (_ : Nat) → Unit)"

      assert {:error, msg} = check_src("def bad : run Type := Quot Nat #{rel}\n")
      assert msg =~ "no promotion"

      assert {:error, msg} = check_src("def bad : evidence Type := Quot Nat #{rel}\n")
      assert msg =~ "no promotion: Quot type is an erased term"

      assert {:error, msg} =
               check_src(
                 "def bad : spec Type := Quot Type (λ (_ : Type) → λ (_ : Type) → Unit)\n"
               )

      assert msg =~ "Type"

      assert {:error, msg} =
               check_src("def bad : spec Type := Quot I (λ (_ : I) → λ (_ : I) → Unit)\n")

      assert msg =~ "I is the interval, not a type"

      assert {:error, msg} =
               check_src("""
               def bad : evidence Π (+x : Quot Nat #{rel}) → Quot Nat #{rel} :=
                 λ (+x : Quot Nat #{rel}) → x
               """)

      assert msg =~ "copy"

      assert check_src("def ok-era : run Nat := (λ (-x : Quot Nat #{rel}) → 0) (qcls 0)\n") ==
               :ok

      assert {:error, msg} =
               check_src("""
               def Q : spec Type := Quot Nat #{rel}
               def bad : run Nat := (λ (x : Q) → 0) (qcls 0)
               """)

      assert msg =~ "no promotion: qcls in run mode"

      assert {:error, msg} =
               check_src("""
               def Q : spec Type := Quot Nat #{rel}
               def bad : run Nat := (λ (x : Q) → 0) (qeq 0 1 tt i0)
               """)

      assert msg =~ "no promotion: qeq in run mode"

      assert {:error, msg} =
               check_src("""
               def Q : spec Type := Quot Nat #{rel}
               def P : spec Type := {qcls 0 ≡ qcls 0 : (_ : I) → Q}
               def bad : run Nat := (λ (p : P) → 0) (qsquash (λ (_ : I) → qcls 0) (λ (_ : I) → qcls 0) i0)
               """)

      assert msg =~ "no promotion: qsquash in run mode"

      assert {:error, msg} =
               check_src("""
               def Q : spec Type := Quot Nat #{rel}
               def bad : run Nat :=
                 qind Nat #{rel} (λ (_ : Q) → Nat)
                   (λ (_ : Q) → λ (x : Nat) → λ (y : Nat) → λ (p : {x ≡ y : (_ : I) → Nat}) → λ (q : {x ≡ y : (_ : I) → Nat}) → λ (_ : I) → λ (j : I) → p @ j)
                   (λ (n : Nat) → n)
                   (λ (a : Nat) → λ (_ : Nat) → λ (_ : Unit) → λ (_ : I) → a)
                   (qcls 0)
               """)

      assert msg =~ "no promotion: qind in run mode"

      assert {:error, msg} = check_src("def bad : evidence Nat := (qcls 0) 0\n")
      assert msg =~ "qcls requires an expected Quot type"

      assert {:error, msg} = check_src("def bad : evidence Nat := (qeq 0 1 tt i0) 0\n")
      assert msg =~ "qeq requires an expected Quot type"

      assert {:error, msg} =
               check_src(
                 "def bad : evidence Nat := (qsquash (λ (_ : I) → qcls 0) (λ (_ : I) → qcls 0) i0) 0\n"
               )

      assert msg =~ "qsquash requires an expected path type in Quot"

      assert {:error, msg} =
               check_src("""
               def bad : evidence {0 ≡ 0 : (_ : I) → Nat} :=
                 qsquash (λ (_ : I) → 0) (λ (_ : I) → 0) i0
               """)

      assert msg =~ "expected Quot type, got Nat"

      # Dependent (non-constant) path line in Quot is refused by qsquash (strengthen fails).
      assert {:error, msg} =
               check_src("""
               def bad : evidence
                 Π (Fam : Π (n : Nat) → Type) →
                 Π (line : {0 ≡ 0 : (_ : I) → Nat}) →
                 Π (x0 : Quot (Fam (line @ i0)) (λ (_ : Fam (line @ i0)) → λ (_ : Fam (line @ i0)) → Unit)) →
                 Π (x1 : Quot (Fam (line @ i1)) (λ (_ : Fam (line @ i1)) → λ (_ : Fam (line @ i1)) → Unit)) →
                 Π (p : {x0 ≡ x1 : (i : I) → Quot (Fam (line @ i)) (λ (_ : Fam (line @ i)) → λ (_ : Fam (line @ i)) → Unit)}) →
                 {x0 ≡ x1 : (i : I) → Quot (Fam (line @ i)) (λ (_ : Fam (line @ i)) → λ (_ : Fam (line @ i)) → Unit)} :=
                 λ (Fam : Π (n : Nat) → Type) →
                 λ (line : {0 ≡ 0 : (_ : I) → Nat}) →
                 λ (x0 : Quot (Fam (line @ i0)) (λ (_ : Fam (line @ i0)) → λ (_ : Fam (line @ i0)) → Unit)) →
                 λ (x1 : Quot (Fam (line @ i1)) (λ (_ : Fam (line @ i1)) → λ (_ : Fam (line @ i1)) → Unit)) →
                 λ (p : {x0 ≡ x1 : (i : I) → Quot (Fam (line @ i)) (λ (_ : Fam (line @ i)) → λ (_ : Fam (line @ i)) → Unit)}) →
                   qsquash p p i0
               """)

      assert msg =~ "not a weakening"

      # Quot is deliberately NOT Kan fibrant (coe across Quot is refused).
      assert {:error, msg} =
               check_src("""
               def bad : evidence Quot Nat #{rel} :=
                 coe i0 i1 (λ _ → Quot Nat #{rel}) (qcls 0)
               """)

      assert msg =~ "coe requires a Kan fibrant type family"

      # Strict positivity refuses recursive occurrences in BOTH carrier A and relation R.
      assert {:error, msg} =
               check_src("""
               data Bad : Type where
                 mkBad : Quot Bad (λ (_ : Bad) → λ (_ : Bad) → Unit) → Bad
               """)

      assert msg =~ "constructor is not strictly positive"

      assert {:error, msg} =
               check_src("""
               data Bad : Type where
                 mkBad : Quot Nat (λ (_ : Nat) → λ (_ : Nat) → Bad) → Bad
               """)

      assert msg =~ "constructor is not strictly positive"

      # Affinity, %1 linear, and (c, t) grade checks across Quot, qcls, qeq, qsquash, and qind.
      assert {:error, msg} =
               check_src("""
               def Q : spec Type := Quot Nat #{rel}
               def dup : evidence Π (x : Q) → Q × Q :=
                 λ (x : Q) → (x, x)
               """)

      assert msg =~ "affine"

      assert check_src("""
             def quotTypeGrade : evidence
               Π (R : (0, [1, 2]) (Nat → Nat → Type)) →
               Π (q : (1, 0) Quot Nat R) →
               Quot Nat R :=
               λ (R : (0, [1, 2]) (Nat → Nat → Type)) →
               λ (q : (1, 0) Quot Nat R) →
                 q

             def qclsGradeOk : evidence Π (n : (1, 0) Nat) → Quot Nat #{rel} :=
               λ (n : (1, 0) Nat) → qcls n

             def qeqGradeOk : evidence Π (a : (1, 0) Nat) → Π (b : (1, 0) Nat) → Quot Nat #{rel} :=
               λ (a : (1, 0) Nat) → λ (b : (1, 0) Nat) → qeq a b tt i0

             def qsquashGradeOk : evidence
               Π (p : (1, 0) {qcls 0 ≡ qcls 0 : (_ : I) → Quot Nat #{rel}}) →
               Π (q : (1, 0) {qcls 0 ≡ qcls 0 : (_ : I) → Quot Nat #{rel}}) →
               {qcls 0 ≡ qcls 0 : (_ : I) → Quot Nat #{rel}} :=
               λ (p : (1, 0) {qcls 0 ≡ qcls 0 : (_ : I) → Quot Nat #{rel}}) →
               λ (q : (1, 0) {qcls 0 ≡ qcls 0 : (_ : I) → Quot Nat #{rel}}) →
                 qsquash p q i0

             def qindGradeOk : evidence
               Π (x : (1, 0) Quot Nat #{rel}) →
               Π (e : (1, 0) Quot Nat #{rel}) →
               Quot Nat #{rel} :=
               λ (x : (1, 0) Quot Nat #{rel}) →
               λ (e : (1, 0) Quot Nat #{rel}) →
                 qind Nat #{rel} (λ (_ : Quot Nat #{rel}) → Quot Nat #{rel})
                   (λ (_ : Quot Nat #{rel}) →
                     λ (u : Quot Nat #{rel}) → λ (v : Quot Nat #{rel}) →
                     λ (p : {u ≡ v : (_ : I) → Quot Nat #{rel}}) →
                     λ (q : {u ≡ v : (_ : I) → Quot Nat #{rel}}) →
                       λ (i : I) → qsquash (λ (j : I) → p @ j) (λ (j : I) → q @ j) i)
                   (λ (_ : Nat) → x)
                   (λ (_ : Nat) → λ (_ : Nat) → λ (_ : Unit) → λ (_ : I) → x)
                   e
             """) == :ok

      assert {:error, msg} =
               check_src("""
               def badTypeGrade : spec Π (R : (0, 0) (Nat → Nat → Type)) → Type :=
                 λ (R : (0, 0) (Nat → Nat → Type)) → Quot Nat R
               """)

      assert msg =~ "type grade 0 does not allow 1 uses"

      assert {:error, msg} =
               check_src("""
               def dropLinearQcls : evidence Π (%1 n : Nat) → Quot Nat #{rel} :=
                 λ (%1 n : Nat) → qcls 0
               """)

      assert msg =~ "linear variable unused"

      assert {:error, msg} =
               check_src("""
               def dropLinearQind : evidence
                 Π (%1 x : Quot Nat #{rel}) →
                 Π (e : Quot Nat #{rel}) →
                 Quot Nat #{rel} :=
                 λ (%1 x : Quot Nat #{rel}) →
                 λ (e : Quot Nat #{rel}) →
                   qind Nat #{rel} (λ (_ : Quot Nat #{rel}) → Quot Nat #{rel})
                     (λ (_ : Quot Nat #{rel}) →
                       λ (u : Quot Nat #{rel}) → λ (v : Quot Nat #{rel}) →
                       λ (p : {u ≡ v : (_ : I) → Quot Nat #{rel}}) →
                       λ (q : {u ≡ v : (_ : I) → Quot Nat #{rel}}) →
                         λ (i : I) → qsquash (λ (j : I) → p @ j) (λ (j : I) → q @ j) i)
                     (λ (_ : Nat) → qcls 0)
                     (λ (_ : Nat) → λ (_ : Nat) → λ (_ : Unit) → λ (_ : I) → qcls 0)
                     e
               """)

      assert msg =~ "linear variable unused"

      assert {:error, msg} =
               check_src("""
               def dupGradeQcls : evidence Π (n : (2, 0) Nat) → Quot Nat #{rel} :=
                 λ (n : (2, 0) Nat) → qcls n
               """)

      assert msg =~ "grade 2 does not allow 1 uses"

      assert {:error, msg} =
               check_src("""
               def dupGradeQind : evidence
                 Π (x : (2, 0) Nat) →
                 Π (e : Quot Nat #{rel}) →
                 Quot Nat #{rel} :=
                 λ (x : (2, 0) Nat) →
                 λ (e : Quot Nat #{rel}) →
                   qind Nat #{rel} (λ (_ : Quot Nat #{rel}) → Quot Nat #{rel})
                     (λ (_ : Quot Nat #{rel}) →
                       λ (u : Quot Nat #{rel}) → λ (v : Quot Nat #{rel}) →
                       λ (p : {u ≡ v : (_ : I) → Quot Nat #{rel}}) →
                       λ (q : {u ≡ v : (_ : I) → Quot Nat #{rel}}) →
                         λ (i : I) → qsquash (λ (j : I) → p @ j) (λ (j : I) → q @ j) i)
                     (λ (_ : Nat) → qcls x)
                     (λ (_ : Nat) → λ (_ : Nat) → λ (_ : Unit) → λ (_ : I) → qcls x)
                     e
               """)

      assert msg =~ "grade 2 does not allow 1 uses"

      assert {:error, _} =
               check_src("""
               def Q : spec Type := Quot Nat #{rel}
               def loopA : evidence Π (n : Nat) → Q :=
                 λ (n : Nat) → qeq n n tt i0

               def loopB : evidence Π (n : Nat) → Q :=
                 λ (n : Nat) → loopB n
               """)

      assert {:error, _} =
               check_src("""
               def Q : spec Type := Quot Nat #{rel}
               def loopInQind : evidence Π (n : Nat) → Q :=
                 λ (n : Nat) →
                   qind Nat #{rel} (λ (_ : Q) → Q)
                     (λ (_ : Q) →
                       λ (x : Q) → λ (y : Q) →
                       λ (p : {x ≡ y : (_ : I) → Q}) →
                       λ (q : {x ≡ y : (_ : I) → Q}) →
                         λ (i : I) → qsquash (λ (j : I) → p @ j) (λ (j : I) → q @ j) i)
                     (λ (a : Nat) → qcls a)
                     (λ (a : Nat) → λ (b : Nat) → λ (rel : Unit) → λ (i : I) → qeq a b rel i)
                     (loopInQind n)
               """)
    end

    test "erased Quot arguments and fields work across Repr, IR, Emit, MBI, Mutate, Fill, Explore, WGSL, and LSP" do
      rel = "(λ (_ : Nat) → λ (_ : Nat) → Unit)"

      repr_src = """
      def QNat : spec Type := Quot Nat #{rel}

      data StampedQ : Type where
        mkQ : Π (+n : Nat) → Π (-w : QNat) → StampedQ

      repr StampedQ := integer
      """

      assert check_src(repr_src) == :ok
      assert {:ok, rbook} = Parser.parse(repr_src)
      rfull = Prelude.for_check(rbook)
      assert {:ok, _} = Muro.Repr.plans(rfull, Muro.Emit.elixir_names(rfull))
      assert {:ok, _} = Muro.Emit.Go.Repr.plans(rfull)

      assert Muro.Emit.Mbi.erase({:quot, :nat, :ze}) == {:error, "quot"}
      assert Muro.Emit.Mbi.erase({:qcls, :ze}) == {:error, "quot"}
      assert Muro.Emit.Mbi.erase({:qeq, :ze, :ze, :one, :i0}) == {:error, "quot"}
      assert Muro.Emit.Mbi.erase({:qsquash, :ze, :ze, :i0}) == {:error, "quot"}
      assert Muro.Emit.Mbi.erase({:qind, :nat, :ze, :ze, :ze, :ze, :ze, :ze}) == {:error, "quot"}

      mbi_dir =
        Path.join(System.tmp_dir!(), "muro_quot_mbi_#{System.unique_integer([:positive])}")

      mbi_path = Path.join(mbi_dir, "graded_quot.muro")

      mbi_src = """
      def bumpQ : run Π (n : (1, 0) Nat) → Π (-w : Quot Nat #{rel}) → Nat :=
        λ (n : (1, 0) Nat) → λ (-w : Quot Nat #{rel}) → suc n
      """

      try do
        File.mkdir_p!(mbi_dir)
        File.write!(mbi_path, mbi_src)
        assert Muro.check_file(mbi_path) == :ok
        assert {:ok, [mbi_file]} = Muro.emit_mbi(mbi_path)
        assert File.read!(mbi_file) =~ "(glam (1 0) (glam (0 0) (gsu (gvar 1))))"
      after
        File.rm_rf(mbi_dir)
      end

      explore_src = """
      def R0 : spec Nat → Nat → Type := λ (_ : Nat) → λ (_ : Nat) → Unit
      def base0 : run Nat := 0
      def use-quot : evidence Quot Nat R0 := qeq base0 1 tt i0
      """

      assert {:ok, explore_book} = Parser.parse(explore_src)
      graph = Muro.Explore.graph(explore_book)
      use_id = Enum.find(graph.nodes, &(&1.name == "use-quot")).id
      base_id = Enum.find(graph.nodes, &(&1.name == "base0")).id
      assert Enum.any?(graph.edges, &(&1.from == use_id and &1.to == base_id))

      wgsl_src = """
      import "std:gpu.muro"

      def ignoreQ : run Π (-A : Type) → Π (z : U32) → U32 :=
        λ (-A : Type) → λ (z : U32) → z

      def quotArg : run Π (+base32 : U32) → Π (-n : Nat) → Π (xs : Vec U32 n) → Vec U32 n :=
        λ (+base32 : U32) → λ (-n : Nat) → λ (xs : Vec U32 n) →
          gmap U32 U32 n
            (λ (x : U32) →
              ignoreQ (Quot U32 (λ (_ : U32) → λ (_ : U32) → Unit)) (addi x base32))
            xs
      """

      wgsl_tmp =
        Path.join(System.tmp_dir!(), "muro_quot_wgsl_#{System.unique_integer([:positive])}.muro")

      try do
        File.write!(wgsl_tmp, wgsl_src)
        assert Muro.check_file(wgsl_tmp) == :ok
        assert {:ok, wgsl_text} = Muro.emit_wgsl(wgsl_tmp)
        assert wgsl_text =~ "// kernel quotArg\n"
        refute wgsl_text =~ "// refused quotArg:"
      after
        File.rm(wgsl_tmp)
      end

      fill_src = """
      def R0 : spec Nat → Nat → Type := λ (_ : Nat) → λ (_ : Nat) → Unit
      def qwitness : evidence Quot Nat R0 := qcls 0
      def need-quot : evidence Quot Nat R0 := ?
      """

      fill_tmp =
        Path.join(
          System.tmp_dir!(),
          "muro_quot_fill_#{System.unique_integer([:positive])}.muro"
        )

      try do
        File.write!(fill_tmp, fill_src)
        assert {:ok, _res} = Muro.Fill.fill(fill_tmp, name: "need-quot")
        assert File.read!(fill_tmp) =~ "def need-quot : evidence Quot Nat R0 := qwitness"
      after
        File.rm(fill_tmp)
      end

      lsp_src = """
      def R0 : spec Nat → Nat → Type := λ (_ : Nat) → λ (_ : Nat) → Unit
      def id-quot : evidence Π (q : Quot Nat R0) → Quot Nat R0 :=
        λ (q : Quot Nat R0) → q
      """

      lsp_path = Path.join(System.tmp_dir!(), "muro_quot_lsp.muro")
      analysis = Muro.Lsp.Analyze.analyze(lsp_path, lsp_src)
      assert analysis.diagnostics == []

      hover_q = Muro.Lsp.Analyze.hover(analysis, %{"line" => 2, "character" => 5})
      assert hover_q["contents"]["value"] =~ "Quot Nat R0"
    end
  end

  describe "walled discrete isSet and pdiscr (pdiscr, unitIsSet, natIsSet, retractIsSet)" do
    test "discrete isSet theorems and untruncated Bag Nat eliminators check and erase cleanly" do
      assert Muro.check_file("lib/muro/std/path.muro") == :ok
      assert Muro.check_file("examples/path_quot_bag.muro") == :ok

      assert {:ok, elixir_src} =
               Muro.emit_file("examples/path_quot_bag.muro", Muro.PathQuotBagDiscreteOut)

      assert elixir_src =~ "def mergeWithBagComm("
      assert elixir_src =~ "def sampleBagMerge do"
      refute elixir_src =~ "pdiscr"
      refute elixir_src =~ "natIsSet"
      refute elixir_src =~ "bagLength"
      refute elixir_src =~ "bagCountKey"
      refute elixir_src =~ "boolIsSet"
      refute elixir_src =~ "listNatIsSet"
      refute elixir_src =~ "boolToNat"
      refute elixir_src =~ "natToBool"
      refute elixir_src =~ "listHeadOr"
      refute elixir_src =~ "listTail"
    end

    test "pdiscr and Unit match round-trip Print.term, preserve multi-arm tt data match, and project bdry" do
      for {ty_s, body_s} <- [
            {"Empty", "pdiscr (suc 0) p"},
            {"Unit", "match u motive (λ _ → Unit) | tt => tt"}
          ] do
        {:ok, [d]} = Parser.parse("def sample : spec #{ty_s} := #{body_s}\n")
        {:ok, db_body} = Ast.to_db(d.body, [], Ast.book_scope([d]))
        printed = Muro.Print.term(db_body, [])
        {:ok, [d2]} = Parser.parse("def sample : spec #{ty_s} := " <> printed <> "\n")
        {:ok, db_body2} = Ast.to_db(d2.body, [], Ast.book_scope([d2]))
        assert db_body2 == db_body
      end

      # Multi-arm data match starting with `| tt =>` stays a data match.
      multi_tt_src = """
      data TwoVal : Type where
        tt : TwoVal
        ff : TwoVal

      def checkTwo : run Π (v : TwoVal) → Nat :=
        λ (v : TwoVal) →
          match v motive (λ _ → Nat)
            | tt => 0
            | ff => 1
      """

      assert check_src(multi_tt_src) == :ok

      # Single-arm `| tt x => ...` with field binders stays a data match.
      one_arg_tt_src = """
      data OneArg : Type where
        tt : Nat → OneArg

      def checkOneArg : run Π (v : OneArg) → Nat :=
        λ (v : OneArg) →
          match v motive (λ _ → Nat)
            | tt n => n
      """

      assert check_src(one_arg_tt_src) == :ok

      # Single-arm nullary `| tt => ...` always parses as a Unit match, so a
      # single-constructor data type with sole nullary constructor `tt` is
      # refused against Unit (documented in manual/grammar.md).
      one_val_tt_src = """
      data OneVal : Type where
        tt : OneVal

      def checkOneVal : run Π (v : OneVal) → Nat :=
        λ (v : OneVal) →
          match v motive (λ _ → Nat)
            | tt => 0
      """

      assert {:error, one_val_msg} = check_src(one_val_tt_src)
      assert one_val_msg =~ "cannot convert OneVal"
      assert one_val_msg =~ "Unit"

      # Boundary projection walks under pdiscr cleanly.
      bdry_src = """
      def pdiscr-bdry : evidence
        Π (-b : Nat) →
        Π (p : {0 ≡ suc b : (_ : I) → Nat}) →
        {matchEmpty (pdiscr b p) motive (λ _ → Nat) ≡
         matchEmpty (pdiscr b p) motive (λ _ → Nat) : (_ : I) → Nat} :=
        λ (-b : Nat) →
        λ (p : {0 ≡ suc b : (_ : I) → Nat}) →
          matchEmpty (pdiscr b p) motive (λ _ →
            {matchEmpty (pdiscr b p) motive (λ _ → Nat) ≡
             matchEmpty (pdiscr b p) motive (λ _ → Nat) : (_ : I) → Nat})
      """

      assert check_src(bdry_src) == :ok
    end

    test "pdiscr enforces mode wall, path endpoints, spec-mode b, grades, linearity, descent, and tooling" do
      assert {:error, msg} =
               check_src("""
               def bad : run Π (p : {0 ≡ 1 : (_ : I) → Nat}) → Empty :=
                 λ (p : {0 ≡ 1 : (_ : I) → Nat}) → pdiscr 0 p
               """)

      assert msg =~ "no promotion: pdiscr in run mode"

      assert {:error, msg} =
               check_src("""
               def bad : evidence Empty :=
                 pdiscr 0 (λ (_ : I) → 0)
               """)

      assert msg =~ "cannot convert 0"

      assert {:error, msg} =
               check_src("""
               def bad : evidence Empty :=
                 pdiscr 0 (λ (_ : I) → 1)
               """)

      assert msg =~ "cannot convert suc(0)"

      assert {:error, msg} =
               check_src("""
               def bad : evidence Empty :=
                 pdiscr tt (λ (_ : I) → 0)
               """)

      assert msg =~ "cannot convert Unit"

      # First argument b of pdiscr b p is checked in spec, so an erased binder `-b` is allowed,
      # and grade pairs charge type grade on b and computational grade on p.
      assert check_src("""
             def pdiscrErasedB : evidence
               Π (-b : Nat) →
               Π (p : {0 ≡ suc b : (_ : I) → Nat}) →
               Empty :=
               λ (-b : Nat) →
               λ (p : {0 ≡ suc b : (_ : I) → Nat}) →
                 pdiscr b p

             def pdiscrGradeOk : evidence
               Π (b : (0, [1, 2]) Nat) →
               Π (p : (1, 0) {0 ≡ suc b : (_ : I) → Nat}) →
               Empty :=
               λ (b : (0, [1, 2]) Nat) →
               λ (p : (1, 0) {0 ≡ suc b : (_ : I) → Nat}) →
                 pdiscr b p
             """) == :ok

      assert {:error, msg} =
               check_src("""
               def badTypeGradePdiscr : evidence
                 Π (b : (0, 0) Nat) →
                 Π (p : (1, 0) {0 ≡ suc b : (_ : I) → Nat}) →
                 Empty :=
                 λ (b : (0, 0) Nat) →
                 λ (p : (1, 0) {0 ≡ suc b : (_ : I) → Nat}) →
                   pdiscr b p
               """)

      assert msg =~ "type grade 0 does not allow"

      assert {:error, msg} =
               check_src("""
               def dropLinearPdiscr : evidence
                 Π (%1 q : {0 ≡ 1 : (_ : I) → Nat}) →
                 Π (p : {0 ≡ 1 : (_ : I) → Nat}) →
                 Empty :=
                 λ (%1 q : {0 ≡ 1 : (_ : I) → Nat}) →
                 λ (p : {0 ≡ 1 : (_ : I) → Nat}) →
                   pdiscr 0 p
               """)

      assert msg =~ "linear variable unused"

      assert {:error, msg} =
               check_src("""
               def nonCopyPathGrade : evidence
                 Π (p : (2, 0) {0 ≡ 1 : (_ : I) → Nat}) →
                 Empty :=
                 λ (p : (2, 0) {0 ≡ 1 : (_ : I) → Nat}) →
                   pdiscr 0 p
               """)

      assert msg =~ "+ requires a copyable type"

      assert {:error, msg} =
               check_src("""
               def dupGradePdiscr : evidence
                 Π (f : (2, 0) (Unit → {0 ≡ 1 : (_ : I) → Nat})) →
                 Empty :=
                 λ (f : (2, 0) (Unit → {0 ≡ 1 : (_ : I) → Nat})) →
                   pdiscr 0 (f tt)
               """)

      assert msg =~ "grade 2 does not allow 1 uses"

      assert {:error, _} =
               check_src("""
               def loopPdiscr : evidence Π (n : Nat) → {0 ≡ 1 : (_ : I) → Nat} :=
                 λ (n : Nat) →
                   matchEmpty (pdiscr 0 (loopPdiscr n)) motive (λ _ → {0 ≡ 1 : (_ : I) → Nat})
               """)

      assert Muro.Emit.Mbi.erase({:pdiscr, :ze, :ze}) == {:error, "path"}

      explore_src = """
      def b0 : run Nat := 0
      def use-pdiscr : evidence Π (p : {0 ≡ suc b0 : (_ : I) → Nat}) → Empty :=
        λ (p : {0 ≡ suc b0 : (_ : I) → Nat}) → pdiscr b0 p
      """

      assert {:ok, explore_book} = Parser.parse(explore_src)
      graph = Muro.Explore.graph(explore_book)
      use_id = Enum.find(graph.nodes, &(&1.name == "use-pdiscr")).id
      b0_id = Enum.find(graph.nodes, &(&1.name == "b0")).id
      assert Enum.any?(graph.edges, &(&1.from == use_id and &1.to == b0_id))

      mut_tmp =
        Path.join(
          System.tmp_dir!(),
          "muro_pdiscr_mut_#{System.unique_integer([:positive])}.muro"
        )

      mut_src = """
      def keep-pdiscr : evidence Π (p : {0 ≡ 1 : (_ : I) → Nat}) → Empty :=
        λ (p : {0 ≡ 1 : (_ : I) → Nat}) → pdiscr 0 p
      """

      try do
        File.write!(mut_tmp, mut_src)
        assert {:ok, mut_report} = Muro.Mutate.report(mut_tmp)
        assert is_list(mut_report.mutants)
      after
        File.rm(mut_tmp)
      end

      lsp_src = """
      def absurd-pdiscr : evidence Π (p : {0 ≡ 1 : (_ : I) → Nat}) → Empty :=
        λ (p : {0 ≡ 1 : (_ : I) → Nat}) →
          pdiscr 0 p
      """

      lsp_path = Path.join(System.tmp_dir!(), "muro_pdiscr_lsp.muro")
      analysis = Muro.Lsp.Analyze.analyze(lsp_path, lsp_src)
      assert analysis.diagnostics == []

      hover_def = Muro.Lsp.Analyze.hover(analysis, %{"line" => 0, "character" => 5})
      assert hover_def["contents"]["value"] =~ "Empty"

      hover_p = Muro.Lsp.Analyze.hover(analysis, %{"line" => 2, "character" => 13})
      assert hover_p["contents"]["value"] =~ "Nat"
    end

    test "Unit match (:munit) works across Mutate, Fill, Run, Emit.Js, and Repr" do
      # Fill.show, Fill.refers?, and Fill.Enum.subst handle :munit with motive binder shadowing.
      munit_term = {:munit, {:var, "u"}, "x", {:var, "x"}, {:su, {:var, "x"}}}
      assert Muro.Fill.show(munit_term) == "match u motive (λ x → x) | tt => suc(x)"

      nested = {:munit, {:var, "u"}, "_", :nat, {:munit, {:var, "v"}, "_", :nat, :ze}}

      assert Muro.Fill.show(nested) ==
               "match u motive (λ _ → Nat) | tt => (match v motive (λ _ → Nat) | tt => 0)"

      assert Muro.Fill.refers?(munit_term, "x")
      refute Muro.Fill.refers?({:munit, {:var, "u"}, "x", {:var, "x"}, :ze}, "x")
      assert Muro.Fill.refers?({:munit, {:var, "u"}, "y", {:var, "x"}, :ze}, "x")

      assert Muro.Fill.Enum.subst(munit_term, "x", :ze) ==
               {:munit, {:var, "u"}, "x", {:var, "x"}, {:su, :ze}}

      assert Muro.Fill.Enum.subst({:munit, {:var, "u"}, "y", {:var, "x"}, :ze}, "x", :nat) ==
               {:munit, {:var, "u"}, "y", :nat, :ze}

      # Mutate skips the motive of :munit and does not mutate types inside it.
      munit_tmp =
        Path.join(
          System.tmp_dir!(),
          "muro_munit_tools_#{System.unique_integer([:positive])}.muro"
        )

      munit_src = """
      def unitVal : run Π (u : Unit) → Nat :=
        λ (u : Unit) →
          match u motive (λ _ → Nat)
            | tt => suc 0

      def unitDep : run match tt motive (λ _ → Type) | tt => Nat :=
        suc 0
      """

      try do
        File.write!(munit_tmp, munit_src)
        assert {:ok, mut_report} = Muro.Mutate.report(munit_tmp)
        assert is_list(mut_report.mutants)
        assert Enum.all?(mut_report.mutants, &(&1.before != "Nat" and &1.after != "Type"))

        # Run evaluates a Unit match and unfolds a dependent Unit-match codomain.
        assert {:ok, "1"} = Muro.Run.eval(munit_tmp, "unitVal", ["tt"])
        assert {:ok, "1"} = Muro.Run.eval(munit_tmp, "unitDep", [])
      after
        File.rm(munit_tmp)
      end

      # Emit.JS handles :munit with a motive binder that shares a session name.
      js_src = """
      session S := end

      def f : run Π (u : Unit) → Nat :=
        λ (u : Unit) →
          match u motive (λ S → Nat)
            | tt => 0
      """

      assert {:ok, js_book} = Parser.parse(js_src)
      assert check_src(js_src) == :ok
      assert {:ok, js_out, js_dts} = Muro.Emit.JS.render(js_book, "unit_js")
      assert is_binary(js_out)
      assert is_binary(js_dts)

      # Repr refuses a :munit constraint as an unsupported match evidence field.
      repr_munit_src = """
      def UnitOk : spec Π (u : Unit) → Type :=
        λ (u : Unit) →
          match u motive (λ _ → Type)
            | tt => Unit

      data UnitRow : Type where
        mkUnitRow : Π (x : Nat) → Π (u : Unit) → Π (ok : UnitOk u) → UnitRow

      repr UnitRow := map open { "x" => integer, "u" => null }
      """

      assert {:error, msg} = check_src(repr_munit_src)
      assert msg =~ "constructor mkUnitRow field ok: a match evidence field is not supported"
      refute msg =~ "fields but the shape binds"
    end

    test "erased pdiscr argument checks, erases across runtime backends, and refuses axioms, non-positivity, and unused linear b" do
      dir =
        Path.join(
          System.tmp_dir!(),
          "muro_pdiscr_edges_#{System.unique_integer([:positive])}"
        )

      File.mkdir_p!(dir)

      try do
        # 1. A run passing pdiscr b p as an erased argument checks and emits with zero pdiscr leakage.
        erased_src = """
        def keep : run Π (x : Nat) → Π (-e : Empty) → Nat :=
          λ (x : Nat) → λ (-e : Empty) → x

        def erasedProof : run Π (n : Nat) → Π (-p : {0 ≡ suc n : (_ : I) → Nat}) → Nat :=
          λ (n : Nat) → λ (-p : {0 ≡ suc n : (_ : I) → Nat}) →
            keep n (pdiscr n p)
        """

        erased_path = Path.join(dir, "erased_proof.muro")
        File.write!(erased_path, erased_src)
        assert Muro.check_file(erased_path) == :ok

        assert {:ok, ex_src} = Muro.emit_file(erased_path, Muro.ErasedProofOut)
        assert ex_src =~ "def erasedProof("
        refute ex_src =~ "pdiscr"

        for {backend, res} <- [
              {:c, elem(ExUnit.CaptureIO.with_io(fn -> Muro.emit_c(erased_path) end), 0)},
              {:rust, Muro.emit_rust(erased_path)},
              {:zig, Muro.emit_zig(erased_path)},
              {:go, Muro.emit_go(erased_path)},
              {:js, Muro.emit_js(erased_path)},
              {:python, Muro.emit_python(erased_path)},
              {:haskell, Muro.emit_haskell(erased_path)},
              {:v, Muro.emit_v(erased_path)},
              {:bend, Muro.emit_bend(erased_path)},
              {:cobol, Muro.emit_cobol(erased_path)},
              {:rattle, Muro.emit_rattle(erased_path)},
              {:lean, Muro.emit_lean(erased_path)},
              {:asm, Muro.emit_asm(erased_path)}
            ] do
          assert {:ok, paths} = res, "#{backend} failed: #{inspect(res)}"

          for out_path <- paths do
            refute File.read!(out_path) =~ "pdiscr",
                   "#{backend} leaked pdiscr in #{Path.basename(out_path)}"
          end
        end

        # 2. A run reaching an axiom through b of pdiscr b p is refused.
        ax_src = """
        axiom axNat : evidence Nat

        def keep : run Π (x : Nat) → Π (-e : Empty) → Nat :=
          λ (x : Nat) → λ (-e : Empty) → x

        def badAxRun : run Π (-p : {0 ≡ suc axNat : (_ : I) → Nat}) → Nat :=
          λ (-p : {0 ≡ suc axNat : (_ : I) → Nat}) →
            keep 0 (pdiscr axNat p)
        """

        ax_path = Path.join(dir, "ax_run.muro")
        File.write!(ax_path, ax_src)
        assert {:error, ax_msg} = Muro.check_file(ax_path)
        assert ax_msg =~ "a run depends on"
        assert ax_msg =~ "axNat"

        # 3. Strict-positivity refusal when declared data type appears stuck in b or p of pdiscr b p.
        assert {:error, pos_b_msg} =
                 check_src("""
                 data BadPdiscrB : Type where
                   mk : Π (f : Π (-T : Type) → Nat) →
                        Π (p : {0 ≡ suc (f BadPdiscrB) : (_ : I) → Nat}) →
                        Π (q : {pdiscr (f BadPdiscrB) p ≡ pdiscr (f BadPdiscrB) p : (_ : I) → Empty}) →
                        BadPdiscrB
                 """)

        assert pos_b_msg =~ "strictly positive"

        assert {:error, pos_p_msg} =
                 check_src("""
                 data BadPdiscrP : Type where
                   mk : Π (f : Π (-T : Type) → {0 ≡ 1 : (_ : I) → Nat}) →
                        Π (q : {pdiscr 0 (f BadPdiscrP) ≡ pdiscr 0 (f BadPdiscrP) : (_ : I) → Empty}) →
                        BadPdiscrP
                 """)

        assert pos_p_msg =~ "strictly positive"

        # 4. Linear %1 b used only in the spec argument of pdiscr is refused, while affine b reused
        # in both pdiscr b p and a computational result is accepted.
        assert {:error, lin_b_msg} =
                 check_src("""
                 def badLinB : evidence
                   Π (%1 b : Nat) →
                   Π (p : {0 ≡ suc b : (_ : I) → Nat}) →
                   Empty :=
                   λ (%1 b : Nat) →
                   λ (p : {0 ≡ suc b : (_ : I) → Nat}) →
                     pdiscr b p
                 """)

        assert lin_b_msg =~ "linear variable unused"

        assert check_src("""
               def okAffineB : evidence
                 Π (b : Nat) →
                 Π (p : {0 ≡ suc b : (_ : I) → Nat}) →
                 Empty × Nat :=
                 λ (b : Nat) →
                 λ (p : {0 ≡ suc b : (_ : I) → Nat}) →
                   (pdiscr b p, b)
               """) == :ok

        # 5. Run-mode Unit match (:munit) checks and emits across backends, including JS motive-binder
        # shadowing of a session name and linear Haskell mode.
        unit_src = """
        def useUnit : run Π (u : Unit) → Nat :=
          λ (u : Unit) → match u motive (λ _ → Nat) | tt => 7

        def useUnitLin : run Π (%1 u : Unit) → Nat :=
          λ (%1 u : Unit) → match u motive (λ _ → Nat) | tt => 7
        """

        unit_path = Path.join(dir, "unit_match.muro")
        File.write!(unit_path, unit_src)
        assert Muro.check_file(unit_path) == :ok
        assert {:ok, unit_ex} = Muro.emit_file(unit_path, Muro.UnitMatchOut)
        assert unit_ex =~ "def useUnit("

        for {backend, res} <- [
              {:c, elem(ExUnit.CaptureIO.with_io(fn -> Muro.emit_c(unit_path) end), 0)},
              {:rust, Muro.emit_rust(unit_path)},
              {:zig, Muro.emit_zig(unit_path)},
              {:go, Muro.emit_go(unit_path)},
              {:js, Muro.emit_js(unit_path)},
              {:python, Muro.emit_python(unit_path)},
              {:haskell, Muro.emit_haskell(unit_path)},
              {:haskell_linear, Muro.emit_haskell(unit_path, linear: true)},
              {:v, Muro.emit_v(unit_path)},
              {:bend, Muro.emit_bend(unit_path)},
              {:cobol, Muro.emit_cobol(unit_path)},
              {:rattle, Muro.emit_rattle(unit_path)},
              {:lean, Muro.emit_lean(unit_path)}
            ] do
          assert {:ok, [_ | _]} = res, "#{backend} failed on run-mode Unit match: #{inspect(res)}"
        end

        shadow_src = """
        session ping := send Nat end
        def idTy : spec Π (_ : Unit) → Type := λ (_ : Unit) → Nat
        def useUnit : run Π (u : Unit) → Nat :=
          λ (u : Unit) → match u motive (λ ping → idTy ping) | tt => 7
        """

        shadow_path = Path.join(dir, "unit_shadow.muro")
        File.write!(shadow_path, shadow_src)
        assert Muro.check_file(shadow_path) == :ok
        assert {:ok, [mjs_path | _]} = Muro.emit_js(shadow_path)
        assert File.read!(mjs_path) =~ "export function useUnit("

        js_alpha_src = """
        def Choose : spec Type → Nat → Type :=
          λ (T : Type) → λ (n : Nat) →
            match n motive (λ _ → Type)
              | 0 => U32
              | suc _ => T

        def KeepOuter : spec Type → Type :=
          λ (T : Type) → Π (-A : Type) → T → A

        data Box (A : Type) : Type where
          mkShadow : ((λ (_ : Type) → match suc 0 motive (λ A → Type) | 0 => A | suc A => Choose String A) A) → Box A
          mkRenamed : ((λ (_ : Type) → match suc 0 motive (λ n → Type) | 0 => A | suc n => Choose String n) A) → Box A
          mkBareMatch : (match suc 0 motive (λ A → Type) | 0 => A | suc A => Choose String A) → Box A
          mkBareUnit : (match tt motive (λ _ → Type) | tt => U32) → Box A
          mkShadowPi : (Π (-A : Type) → U32 → A) → Box A
          mkShadowValPi : (Π (A : Type) → U32 → A) → Box A
          mkKeepOuter : KeepOuter A → Box A

        def z : run Box String → Nat := λ (_ : Box String) → 0
        """

        js_alpha_path = Path.join(dir, "js_alpha_shadow.muro")
        File.write!(js_alpha_path, js_alpha_src)
        assert Muro.check_file(js_alpha_path) == :ok
        assert {:ok, [alpha_mjs, alpha_dts | _]} = Muro.emit_js(js_alpha_path)
        dts_text = File.read!(alpha_dts)
        mjs_text = File.read!(alpha_mjs)
        assert dts_text =~ ~s(tag: "mkShadow"; readonly fields: readonly [U32])
        assert dts_text =~ ~s(tag: "mkRenamed"; readonly fields: readonly [U32])
        assert dts_text =~ ~s(tag: "mkBareMatch"; readonly fields: readonly [U32])
        assert dts_text =~ ~s(tag: "mkBareUnit"; readonly fields: readonly [U32])

        assert dts_text =~
                 ~s{tag: "mkShadowPi"; readonly fields: readonly [(arg: U32) => unknown]}

        assert dts_text =~
                 ~s{tag: "mkShadowValPi"; readonly fields: readonly [(arg: unknown) => ((arg: U32) => unknown)]}

        assert dts_text =~
                 ~s{tag: "mkKeepOuter"; readonly fields: readonly [(arg: A) => unknown]}

        assert length(Regex.scan(~r/BigInt\.asUintN\(32,/, mjs_text)) >= 4

        js_cap_alias_src = """
        data Inner : Type where
          mkI : U32 → Inner

        def Id : spec Type → Type := λ (T : Type) → T

        def AliasPair : spec Type → Type :=
          λ (T : Type) → U32 × (match tt motive (λ _ → Type) | tt => T)

        data CapBox (A : Type) : Type where
          mkDirect : (U32 × (match tt motive (λ _ → Type) | tt => U32)) → CapBox A
          mkAlias : AliasPair U32 → CapBox A
          mkAliasParam : AliasPair A → CapBox A
          mkCapDirect : (Π (-Inner : Type) → A) → CapBox A
          mkCapRedex : ((λ (_ : Type) → Π (-Inner : Type) → A) A) → CapBox A
          mkShadowGlobal : (Π (-Inner : Type) → Inner) → CapBox A
          mkShadowGlobalFn : (Π (-Inner : Type) → U32 → Inner) → CapBox A
          mkShadowGlobalAlias : (Π (-Inner : Type) → Id Inner) → CapBox A

        data StreamBox (A : Type) : Type where
          mkDirectStream : ((λ (_ : Type) → Stream U32) Nat) → StreamBox A
          mkParamStream : ((λ (_ : Type) → A) Nat) → StreamBox A

        def useCap : run CapBox Inner → Nat := λ (_ : CapBox Inner) → 0
        def useShadowFn : run (Π (-Inner : Type) → U32 → Inner) → Nat := λ (_ : Π (-Inner : Type) → U32 → Inner) → 0
        def polyShadow : run Π (-Inner : Type) → Inner → Inner := λ (-Inner : Type) → λ (x : Inner) → x
        def shadowVal : run Π (-A : Type) → Π (x : A) → Π (A : Nat) → Nat := λ (-A : Type) → λ (_ : A) → λ (_ : Nat) → 0
        def shadowTwice : run Π (-A : Type) → Π (x : A) → Π (-A : Type) → Π (y : A) → A := λ (-A : Type) → λ (_ : A) → λ (-A : Type) → λ (y : A) → y
        def useStreamBox : run StreamBox (Stream U32) → Nat := λ (_ : StreamBox (Stream U32)) → 0
        """

        js_cap_alias_path = Path.join(dir, "js_cap_alias.muro")
        File.write!(js_cap_alias_path, js_cap_alias_src)
        assert Muro.check_file(js_cap_alias_path) == :ok
        assert {:ok, [cap_mjs, cap_dts | _]} = Muro.emit_js(js_cap_alias_path)
        cap_dts_text = File.read!(cap_dts)
        cap_mjs_text = File.read!(cap_mjs)
        assert cap_dts_text =~ ~s(tag: "mkDirect"; readonly fields: readonly [Pair<U32, U32>])
        assert cap_dts_text =~ ~s(tag: "mkAlias"; readonly fields: readonly [Pair<U32, U32>])
        assert cap_dts_text =~ ~s(tag: "mkAliasParam"; readonly fields: readonly [Pair<U32, A>])
        assert cap_dts_text =~ ~s(tag: "mkCapDirect"; readonly fields: readonly [A])
        assert cap_dts_text =~ ~s(tag: "mkCapRedex"; readonly fields: readonly [A])
        assert cap_dts_text =~ ~s(tag: "mkShadowGlobal"; readonly fields: readonly [unknown])

        assert cap_dts_text =~
                 ~s{tag: "mkShadowGlobalFn"; readonly fields: readonly [(arg: U32) => unknown]}

        assert cap_dts_text =~ ~s(tag: "mkShadowGlobalAlias"; readonly fields: readonly [unknown])
        assert cap_dts_text =~ ~s(tag: "mkDirectStream"; readonly fields: readonly [Stream<U32>])
        assert cap_dts_text =~ ~s(tag: "mkParamStream"; readonly fields: readonly [A])

        assert cap_dts_text =~
                 ~r/export function useShadowFn\([^)]*: \(arg: U32\) => unknown\): Nat;/

        assert cap_dts_text =~ ~r/export function polyShadow<Inner_2>\(x: Inner_2\): Inner_2;/
        assert cap_dts_text =~ ~r/export function shadowVal<A>\(_: A, _2: Nat\): Nat;/
        assert cap_dts_text =~ ~r/export function shadowTwice<A, A_2>\(_: A, y: A_2\): A_2;/
        assert cap_dts_text =~ ~r/export function shadowTwice__js<A, A_2>\(_: A, y: A_2\): A_2;/

        assert cap_dts_text =~
                 ~r/export function useStreamBox\([^)]*: StreamBox<Stream<U32>>\): Nat;/

        assert cap_mjs_text =~ ~r/case "mkAlias":.*asUintN\(32,.*asUintN\(32,/
        assert cap_mjs_text =~ ~r/case "mkAliasParam":.*asUintN\(32,.*muro__in_1\(/
        assert cap_mjs_text =~ ~r/case "mkCapDirect":.*muro__in_1\(v\.fields\[0\]\)/
        assert cap_mjs_text =~ ~r/case "mkCapRedex":.*muro__in_1\(v\.fields\[0\]\)/
        refute cap_mjs_text =~ ~r/case "mkShadowGlobal":/
        refute cap_mjs_text =~ ~r/case "mkShadowGlobalAlias":/
        refute cap_mjs_text =~ ~r/case "mkShadowGlobalFn":[^\n]*muro__in_1\(/

        [use_shadow_fn_js] =
          Regex.run(~r/export function useShadowFn[\s\S]*?(?=\nexport |\z)/, cap_mjs_text)

        refute use_shadow_fn_js =~ "muro__in_"

        [poly_shadow_js] =
          Regex.run(~r/export function polyShadow[\s\S]*?(?=\nexport |\z)/, cap_mjs_text)

        refute poly_shadow_js =~ "muro__in_"
        refute poly_shadow_js =~ "muro__out_"
        assert cap_mjs_text =~ ~r/case "mkDirectStream":[^\n]*BigInt\.asUintN\(32,/
        assert cap_mjs_text =~ ~r/case "mkParamStream":[^\n]*BigInt\.asUintN\(32,/
      after
        File.rm_rf!(dir)
      end
    end

    test "LSP hover, Mutate, and Ast.subst_named avoid variable capture and respect binder shadowing" do
      # Direct unit checks for capture-avoiding simultaneous substitution.
      assert Muro.Ast.subst_named(
               {:pi, :affine, :typ, "B", {:prod, {:var, "A"}, {:var, "B"}}},
               %{"A" => {:var, "B"}, "B" => {:var, "A"}}
             ) == {:pi, :affine, :typ, "B1", {:prod, {:var, "B"}, {:var, "B1"}}}

      assert Muro.Ast.subst_named(
               {:letp, {:var, "p"}, "x", "x", {:pair, {:var, "x"}, {:var, "y"}}},
               %{"y" => {:var, "x"}}
             ) == {:letp, {:var, "p"}, "x1", "x2", {:pair, {:var, "x2"}, {:var, "x"}}}

      dir =
        Path.join(
          System.tmp_dir!(),
          "muro-binder-shadow-tools-#{System.unique_integer([:positive])}"
        )

      File.mkdir_p!(dir)

      try do
        lsp_src = """
        def idUnit : spec Π (_ : Unit) → Type := λ (_ : Unit) → Unit

        def Pick : spec Type → Nat → Type :=
          λ (T : Type) → λ (n : Nat) →
            match n motive (λ _ → Type)
              | 0 => T
              | suc _ => Unit

        data SwapBox (A : Type) (B : Type) : Type where
          mkSwap : (match (match tt motive (λ A → idUnit A) | tt => tt) motive (λ _ → Type) | tt => A) → (match 0 motive (λ B → Type) | 0 => B | suc B => Pick Unit B) → (Π (B : Type) → A) → SwapBox A B

        def usePoly : spec Π (A : Type) → Π (B : Type) → Π (s : SwapBox B A) → Unit :=
          λ (A : Type) → λ (B : Type) → λ (s : SwapBox B A) →
            match s motive (λ _ → Unit)
              | mkSwap u n f => tt
        """

        lsp_path = Path.join(dir, "lsp_shadow.muro")
        File.write!(lsp_path, lsp_src)
        assert Muro.check_file(lsp_path) == :ok

        analysis = Muro.Lsp.Analyze.analyze(lsp_path, lsp_src, workspace_root: dir)

        u_hover = Muro.Lsp.Analyze.hover(analysis, %{"line" => 14, "character" => 15})
        assert is_map(u_hover)
        u_val = u_hover["contents"]["value"]
        assert u_val =~ "| tt => B"
        refute u_val =~ "idUnit B"

        n_hover = Muro.Lsp.Analyze.hover(analysis, %{"line" => 14, "character" => 17})
        assert is_map(n_hover)
        n_val = n_hover["contents"]["value"]
        assert n_val =~ "| 0 => A"
        refute n_val =~ "Pick Unit A"

        f_hover = Muro.Lsp.Analyze.hover(analysis, %{"line" => 14, "character" => 19})
        assert is_map(f_hover)
        f_val = f_hover["contents"]["value"]
        assert f_val =~ "Π (B1 : Type) → B"
        refute f_val =~ "Π (B : Type) → B"

        mut_src = """
        def Choose : spec Type → Nat → Type :=
          λ (T : Type) → λ (n : Nat) →
            match n motive (λ _ → Type)
              | 0 => Nat
              | suc _ => T

        data Box (A : Type) : Type where
          mk : (match suc 0 motive (λ A → Type) | 0 => A | suc A => Choose Unit A) → Box A

        def get : run Π (b : Box Unit) → Π (y : Nat) → Nat :=
          λ (b : Box Unit) → λ (y : Nat) →
            match b motive (λ _ → Nat)
              | mk x => y

        data CaptureBox (A : Type) (B : Type) : Type where
          mkCap : (Π (B : Type) → A) → CaptureBox A B

        def pickConst : run
          Π (-B : Type) →
          Π (box : CaptureBox B Nat) →
          Π (idFn : Π (T : Type) → T) →
          Π (constFn : Π (T : Type) → B) →
          Π (T : Type) → B :=
          λ (-B : Type) →
          λ (box : CaptureBox B Nat) →
          λ (idFn : Π (T : Type) → T) →
          λ (constFn : Π (T : Type) → B) →
            match box motive (λ _ → Π (T : Type) → B)
              | mkCap f => constFn

        def pickId : run
          Π (-B : Type) →
          Π (box : CaptureBox B Nat) →
          Π (idFn : Π (T : Type) → T) →
          Π (constFn : Π (T : Type) → B) →
          Π (T : Type) → T :=
          λ (-B : Type) →
          λ (box : CaptureBox B Nat) →
          λ (idFn : Π (T : Type) → T) →
          λ (constFn : Π (T : Type) → B) →
            match box motive (λ _ → Π (T : Type) → T)
              | mkCap f => idFn
        """

        mut_path = Path.join(dir, "mut_shadow.muro")
        File.write!(mut_path, mut_src)
        assert Muro.check_file(mut_path) == :ok
        assert {:ok, rep} = Muro.Mutate.report(mut_path)

        assert Enum.any?(rep.mutants, fn m ->
                 m.operator == "replace_var" and m.before == "y" and m.after == "x"
               end)

        assert Enum.any?(rep.mutants, fn m ->
                 m.def == "pickConst" and m.operator == "replace_var" and m.before == "constFn" and
                   m.after == "f"
               end)

        refute Enum.any?(rep.mutants, fn m ->
                 m.def == "pickId" and m.operator == "replace_var" and m.before == "idFn" and
                   m.after == "f"
               end)
      after
        File.rm_rf!(dir)
      end
    end

    test "examples/path_quot_tower.muro checks with no axioms, erases quotient-tower evidence, runs, and emits across backends" do
      assert Muro.check_file("examples/path_quot_tower.muro") == :ok
      assert {:ok, book} = Load.file("examples/path_quot_tower.muro")
      assert Enum.all?(book, &(Map.get(&1, :kind, :def) != :axiom))

      assert {:ok, emitted} =
               Muro.emit_file("examples/path_quot_tower.muro", Muro.PathQuotTowerTestOut)

      assert emitted =~ "def sampleTowerLoad do"
      assert emitted =~ "def migratedTotalLoad("

      for erased <- [
            "LoadQuot",
            "SameLoad",
            "qLoad",
            "qStep",
            "qActionStep",
            "quotIdMap",
            "quotComposeMap",
            "quotActionMap",
            "quotIterComm",
            "quotSpanIterAgree",
            "quotSpanObsAgree",
            "workQueue_acc",
            "natIsSet"
          ] do
        refute emitted =~ erased
      end

      [{mod, _}] = Code.compile_string(emitted)
      assert apply(mod, :sampleTowerLoad, []) == 6
      q0 = apply(mod, :sampleWorkQueue, [])
      assert apply(mod, :sumList, [apply(mod, :runWorkQueue, [3, q0])]) == 6

      dir =
        Path.join(
          System.tmp_dir!(),
          "muro-quot-tower-emit-#{System.unique_integer([:positive])}"
        )

      File.mkdir_p!(dir)

      try do
        tmp = Path.join(dir, "path_quot_tower.muro")
        File.cp!("examples/path_quot_tower.muro", tmp)

        for {backend, res} <- [
              {:c, elem(ExUnit.CaptureIO.with_io(fn -> Muro.emit_c(tmp) end), 0)},
              {:rust, Muro.emit_rust(tmp)},
              {:zig, Muro.emit_zig(tmp)},
              {:go, Muro.emit_go(tmp)},
              {:js, Muro.emit_js(tmp)},
              {:python, Muro.emit_python(tmp)},
              {:haskell, Muro.emit_haskell(tmp)},
              {:v, Muro.emit_v(tmp)},
              {:bend, Muro.emit_bend(tmp)}
            ] do
          assert {:ok, [_ | _]} = res,
                 "#{backend} failed on path_quot_tower.muro: #{inspect(res)}"
        end
      after
        File.rm_rf!(dir)
      end
    end
  end
end
