Code.require_file("emit_examples.exs", __DIR__)

defmodule Muro.QuotientSugarTest do
  use ExUnit.Case, async: false

  alias Muro.{Agree, Lexer, Load, Prelude, Words}
  alias Muro.Ast.Visibility
  alias Muro.Check.Report
  alias Muro.Emit.QuotientRaw
  alias Muro.Lsp.{Analyze, Position}

  @agree_checker "agda/_build/agree/Main"

  defp with_temp_dir(stem, fun) do
    dir =
      Path.join(
        System.tmp_dir!(),
        "muro_quotient_#{stem}_#{System.unique_integer([:positive])}"
      )

    File.mkdir_p!(dir)

    try do
      fun.(dir)
    after
      File.rm_rf!(dir)
    end
  end

  defp with_temp_muro(stem, src, fun) do
    with_temp_dir(stem, fn dir ->
      path = Path.join(dir, "#{stem}.muro")
      File.write!(path, src)
      fun.(path)
    end)
  end

  defp assert_agda_agree(path, expected_status) do
    checker = Path.expand(@agree_checker)

    if File.exists?(checker) do
      root = Path.dirname(Path.expand(path))
      rel = Path.basename(path)

      assert {:ok, out} =
               Agree.run(
                 root: root,
                 checker: checker,
                 allow: Path.expand("scripts/agda-agree/allow.txt"),
                 paths: [rel],
                 jobs: 1
               )

      assert out =~ "#{expected_status} #{rel}"
      assert out =~ "0 mismatch, 0 bad"
    end
  end

  defp assert_agda_covered_accept(path, book) do
    full = Prelude.for_check(book)
    assert :ok = Agree.coverage(full)
    assert {:ok, sexpr} = Agree.signature(full)
    assert sexpr =~ "(quot "
    assert_agda_agree(path, "accept")
  end

  defp assert_agda_covered_refuse(path) do
    assert {:ok, flat, _lines} = Load.open(path, check: false)
    full = Prelude.for_check(flat)
    assert :ok = Agree.coverage(full)
    assert {:ok, _sexpr} = Agree.signature(full)
    assert {:error, _msg} = Load.file(path)
    assert_agda_agree(path, "refuse")
  end

  test "examples/quotient_algebra.muro checks with zero axioms, agrees with Agda, and runs batchSum" do
    path = "examples/quotient_algebra.muro"
    assert {:ok, book} = Load.file(path)
    assert {:ok, survey} = Load.survey(path)
    assert survey.outcome == :accepted
    assert survey.axioms == []

    assert_agda_covered_accept(path, book)

    assert {:ok, "12"} = Muro.Run.eval(path, "batchSum", ["3", "4", "5"])
  end

  test "Form A works standalone without std:path.muro, including value parameters, Q-ind, and hygiene" do
    # Intentionally uses parameter names C, D, Q-cls, and value parameter k : Nat.
    src = """
    def FullRel : spec Π (-C : Type) → Π (_ : C) → Π (_ : C) → Type :=
      λ (-C : Type) → λ (_ : C) → λ (_ : C) → Unit

    quotient Collapse (C : Type) (D : Type) := (C × D) / (FullRel (C × D))

    def c0 : evidence Collapse Unit Nat :=
      Collapse-cls Unit Nat (tt, 0)

    def c1 : evidence Collapse Unit Nat :=
      Collapse-cls Unit Nat (tt, 9)

    def c0-eq-c1 : evidence {c0 ≡ c1 : (_ : I) → Collapse Unit Nat} :=
      Collapse-eq Unit Nat (tt, 0) (tt, 9) tt

    def resetCollapse : evidence Collapse Unit Nat → Collapse Unit Nat :=
      Collapse-rec Unit Nat
        (Collapse Unit Nat)
        (Collapse-isSet Unit Nat)
        (λ (_ : Unit × Nat) → Collapse-cls Unit Nat (tt, 0))
        (λ (_ : Unit × Nat) → λ (_ : Unit × Nat) → λ (_ : Unit) →
          λ (_ : I) → Collapse-cls Unit Nat (tt, 0))

    def resetCollapse-beta : evidence
      {resetCollapse (Collapse-cls Unit Nat (tt, 42)) ≡ Collapse-cls Unit Nat (tt, 0) : Collapse Unit Nat} :=
      refl

    def swapSnd : evidence Collapse Unit Nat → Collapse Unit Nat :=
      Collapse-map Unit Nat
        (λ (p : Unit × Nat) → let (u, n) = p in (u, suc n))
        (λ (_ : Unit × Nat) → λ (_ : Unit × Nat) → λ (_ : Unit) → tt)

    def swapSnd-beta : evidence
      {swapSnd (Collapse-cls Unit Nat (tt, 4)) ≡ Collapse-cls Unit Nat (tt, 5) : Collapse Unit Nat} :=
      refl

    def mergeCollapse : evidence Collapse Unit Nat → Collapse Unit Nat → Collapse Unit Nat :=
      Collapse-map2 Unit Nat
        (λ (p1 : Unit × Nat) → λ (p2 : Unit × Nat) →
          let (u, n1) = p1 in let (_, n2) = p2 in (u, plus n1 n2))
        (λ (_ : Unit × Nat) → λ (_ : Unit × Nat) → λ (_ : Unit × Nat) → λ (_ : Unit) → tt)
        (λ (_ : Unit × Nat) → λ (_ : Unit × Nat) → λ (_ : Unit × Nat) → λ (_ : Unit) → tt)

    def mergeCollapse-beta : evidence
      {mergeCollapse (Collapse-cls Unit Nat (tt, 2)) (Collapse-cls Unit Nat (tt, 3)) ≡
       Collapse-cls Unit Nat (tt, 5) : Collapse Unit Nat} :=
      refl

    def collapseAllEq : evidence Π (z : Collapse Unit Nat) →
      {z ≡ Collapse-cls Unit Nat (tt, 0) : (_ : I) → Collapse Unit Nat} :=
      Collapse-indPath Unit Nat
        (Collapse Unit Nat)
        (Collapse-pathIsProp Unit Nat)
        (λ (z : Collapse Unit Nat) → z)
        (λ (_ : Collapse Unit Nat) → Collapse-cls Unit Nat (tt, 0))
        (λ (p : Unit × Nat) → Collapse-eq Unit Nat p (tt, 0) tt)

    -- Dependent set induction via Form A `Q-ind`.
    def DepFam : spec Collapse Unit Nat → Type :=
      λ (z : Collapse Unit Nat) → Collapse Unit Nat

    def collapseIndId : evidence Π (z : Collapse Unit Nat) → DepFam z :=
      Collapse-ind Unit Nat
        DepFam
        (λ (_ : Collapse Unit Nat) → Collapse-isSet Unit Nat)
        (λ (p : Unit × Nat) → Collapse-cls Unit Nat p)
        (λ (a : Unit × Nat) → λ (b : Unit × Nat) → λ (r : Unit) →
          Collapse-eq Unit Nat a b r)

    def collapseIndId-beta : evidence
      {collapseIndId (Collapse-cls Unit Nat (tt, 7)) ≡ Collapse-cls Unit Nat (tt, 7) : Collapse Unit Nat} :=
      refl

    -- Hygiene: Form A parameter named after generated `Q-cls` and `Q`, plus value parameter `k : Nat`.
    quotient HygA (HygA-cls : Type) (HygA : Type) := (HygA-cls × HygA) / (FullRel (HygA-cls × HygA))

    def hygA-elem : evidence HygA Nat Unit := HygA-cls Nat Unit (0, tt)

    def EqShift : spec Nat → Nat → Nat → Type :=
      λ (k : Nat) → λ (a : Nat) → λ (b : Nat) → {plus a k ≡ plus b k : Nat}

    quotient ShiftQ (k : Nat) := Nat / (EqShift k)

    def shift0 : evidence ShiftQ 3 := ShiftQ-cls 3 5
    """

    with_temp_muro("form_a_standalone", src, fn path ->
      assert {:ok, book} = Load.file(path)
      assert_agda_covered_accept(path, book)
    end)
  end

  test "Form B handles nullary equations, ternary recursive constructors, idempotence, Q-ind, and explicit path targets" do
    src = """
    import "std:bool.muro"
    import "std:path.muro"

    quotient BAlg : Type where
      bF    : BAlg
      bT    : BAlg
      bOr   : BAlg → BAlg → BAlg
      bMux  : Bool → BAlg → BAlg → BAlg → BAlg
      muxT  : Π (x : BAlg) → Π (y : BAlg) → Π (z : BAlg) →
              {bMux true x y z ≡ x : (_ : I) → BAlg}
      orFF  : {bOr bF bF ≡ bF : BAlg}
      orId  : Π (x : BAlg) → {bOr x x ≡ x : BAlg}

    def or-idem-path : evidence Π (b : Bool) → {or b b ≡ b : (_ : I) → Bool} :=
      λ (b : Bool) →
        match b motive (λ v → {or v v ≡ v : (_ : I) → Bool})
          | true => reflP Bool true
          | false => reflP Bool false

    def boolToNat : run Bool → Nat :=
      λ (b : Bool) →
        match b motive (λ _ → Nat)
          | true => 1
          | false => 0

    def natToBool : run Nat → Bool :=
      λ (n : Nat) →
        match n motive (λ _ → Bool)
          | 0 => false
          | suc _ => true

    def boolRetr : evidence Π (b : Bool) → {natToBool (boolToNat b) ≡ b : (_ : I) → Bool} :=
      λ (b : Bool) →
        match b motive (λ v → {natToBool (boolToNat v) ≡ v : (_ : I) → Bool})
          | true => reflP Bool true
          | false => reflP Bool false

    def boolSet : evidence isSet Bool :=
      retractIsSet Bool Nat natIsSet boolToNat natToBool boolRetr

    def evalBAlg : evidence BAlg → Bool :=
      BAlg-rec Bool boolSet
        false
        true
        or
        (λ (c : Bool) → λ (x : Bool) → λ (y : Bool) → λ (_ : Bool) →
          match c motive (λ _ → Bool)
            | true => x
            | false => y)
        (λ (x : Bool) → λ (_ : Bool) → λ (_ : Bool) → reflP Bool x)
        (reflP Bool false)
        or-idem-path

    def evalBAlg-beta : evidence
      {evalBAlg (bMux true (bOr bF bT) bF bF) ≡ true : Bool} :=
      refl

    def muxT-id : evidence Π (z : BAlg) → {bMux true z z z ≡ z : (_ : I) → BAlg} :=
      BAlg-elimPath BAlg BAlg-pathIsProp
        (λ (z : BAlg) → bMux true z z z)
        (λ (z : BAlg) → z)
        (muxT bF bF bF)
        (muxT bT bT bT)
        (λ (x : BAlg) → λ (y : BAlg) →
          λ (_ : {bMux true x x x ≡ x : (_ : I) → BAlg}) →
          λ (_ : {bMux true y y y ≡ y : (_ : I) → BAlg}) →
            muxT (bOr x y) (bOr x y) (bOr x y))
        (λ (c : Bool) → λ (x : BAlg) → λ (y : BAlg) → λ (z : BAlg) →
          λ (_ : {bMux true x x x ≡ x : (_ : I) → BAlg}) →
          λ (_ : {bMux true y y y ≡ y : (_ : I) → BAlg}) →
          λ (_ : {bMux true z z z ≡ z : (_ : I) → BAlg}) →
            muxT (bMux c x y z) (bMux c x y z) (bMux c x y z))

    -- Dependent set induction via Form B `Q-ind`.
    def BAlgDep : spec BAlg → Type :=
      λ (z : BAlg) → {z ≡ z : (_ : I) → BAlg}

    def balgIndRefl : evidence Π (z : BAlg) → BAlgDep z :=
      BAlg-ind
        BAlgDep
        (λ (z : BAlg) →
          propIsSet {z ≡ z : (_ : I) → BAlg} (BAlg-pathIsProp z z))
        (λ (u : BAlg-raw) → reflP BAlg (BAlg-cls u))
        (λ (a : BAlg-raw) → λ (b : BAlg-raw) → λ (r : BAlg-rel a b) →
          λ (i : I) → reflP BAlg (qeq a b r i))

    def balgIndRefl-beta : evidence
      {balgIndRefl bF ≡ reflP BAlg bF : {bF ≡ bF : (_ : I) → BAlg}} :=
      refl
    """

    with_temp_muro("form_b_ternary_idem", src, fn path ->
      assert {:ok, book} = Load.file(path)
      assert_agda_covered_accept(path, book)
    end)
  end

  test "Form B supports dependent non-recursive binders, shadowed telescopes, and polymorphic repeated variables (FinSet)" do
    src = """
    data Box : Nat → Type where
      mkBox : Π (n : Nat) → Box n

    quotient DepQ : Type where
      leaf   : Π (n : Nat) → Π (b : Box n) → DepQ
      shadow : Π (x : Unit) → Π (x : Nat) → Π (b : Box x) → DepQ
      idem   : Π (n : Nat) → Π (b : Box n) → {leaf n b ≡ leaf n b : DepQ}
      shEq   : Π (x : Unit) → Π (x : Nat) → Π (b : Box x) →
               {leaf x b ≡ leaf x b : DepQ}

    quotient FinSet (A : Type) : Type where
      emptyS    : FinSet A
      insS      : A → FinSet A → FinSet A
      insS-comm : Π (x : A) → Π (y : A) → Π (s : FinSet A) →
                  {insS x (insS y s) ≡ insS y (insS x s) : FinSet A}
      insS-idem : Π (x : A) → Π (s : FinSet A) →
                  {insS x (insS x s) ≡ insS x s : FinSet A}
    """

    with_temp_muro("form_b_dep_and_finset", src, fn path ->
      assert {:ok, loaded} = Load.file(path)
      assert_agda_covered_accept(path, loaded)

      idem_decl = Enum.find(loaded, &(Map.get(&1, :name) == "idem"))
      assert Muro.Print.term(idem_decl.type) =~ "(n : Nat)"
      assert Muro.Print.term(idem_decl.type) =~ "(b : "
    end)
  end

  test "cross-file import and diamond import preserve all generated Form A and Form B quotient declarations" do
    with_temp_dir("cross_import", fn dir ->
      File.write!(Path.join(dir, "form_a.muro"), """
      def EqN : spec Nat → Nat → Type :=
        λ (a : Nat) → λ (b : Nat) → {a ≡ b : Nat}

      quotient QN := Nat / EqN
      """)

      File.write!(Path.join(dir, "form_b.muro"), """
      quotient Bag (B : Type) : Type where
        nilB  : Bag B
        consB : B → Bag B → Bag B
        swapB : Π (x : B) → Π (y : B) → Π (xs : Bag B) →
                {consB y (consB x xs) ≡ consB x (consB y xs) : Bag B}
      """)

      File.write!(Path.join(dir, "left.muro"), """
      import "form_a.muro"
      import "form_b.muro"
      import "std:path.muro"

      def qnZero : evidence QN := QN-cls 0
      def qnZeroEq : evidence {qnZero ≡ QN-cls 0 : (_ : I) → QN} := QN-eq 0 0 refl

      def leftBag : evidence Bag Nat := consB Nat 1 (consB Nat 2 (nilB Nat))
      def leftBagSwap : evidence
        {consB Nat 2 (consB Nat 1 (nilB Nat)) ≡ leftBag : (_ : I) → Bag Nat} :=
        swapB Nat 1 2 (nilB Nat)

      def leftBagLen : evidence Bag Nat → Nat :=
        Bag-rec Nat Nat natIsSet
          0
          (λ (_ : Nat) → λ (n : Nat) → suc n)
          (λ (_ : Nat) → λ (_ : Nat) → λ (n : Nat) → reflP Nat (suc (suc n)))

      def leftBagLen-beta : evidence {leftBagLen leftBag ≡ 2 : Nat} := refl
      """)

      File.write!(Path.join(dir, "right.muro"), """
      import "form_a.muro"
      import "form_b.muro"

      def qnInc : evidence QN → QN :=
        QN-map (λ (n : Nat) → suc n) (λ (a : Nat) → λ (b : Nat) → λ (r : EqN a b) → cong Nat Nat (λ (k : Nat) → suc k) a b r)

      def rightBag : evidence Bag Nat := consB Nat 3 (nilB Nat)
      """)

      diamond_path = Path.join(dir, "diamond.muro")

      File.write!(diamond_path, """
      import "left.muro"
      import "right.muro"

      def combinedA : evidence {qnInc qnZero ≡ QN-cls 1 : QN} := refl
      def combinedB : evidence {leftBagLen rightBag ≡ 1 : Nat} := refl
      """)

      assert {:ok, _} = Load.file(Path.join(dir, "left.muro"))
      assert {:ok, _} = Load.file(Path.join(dir, "right.muro"))
      assert {:ok, diamond_book} = Load.file(diamond_path)
      assert_agda_covered_accept(diamond_path, diamond_book)

      # Importing two distinct files defining the same quotient name must still be rejected.
      File.write!(Path.join(dir, "dup_a.muro"), """
      def EqDup1 : spec Nat → Nat → Type := λ (a : Nat) → λ (b : Nat) → {a ≡ b : Nat}
      quotient ClashQ := Nat / EqDup1
      """)

      File.write!(Path.join(dir, "dup_b.muro"), """
      def EqDup2 : spec Nat → Nat → Type := λ (a : Nat) → λ (b : Nat) → {a ≡ b : Nat}
      quotient ClashQ := Nat / EqDup2
      """)

      clash_path = Path.join(dir, "clash.muro")

      File.write!(clash_path, """
      import "dup_a.muro"
      import "dup_b.muro"
      """)

      assert {:error, msg} = Load.file(clash_path)
      assert msg =~ "duplicate name ClashQ"
    end)
  end

  test "an importing file cannot name Form B internal quotient names across any AST form" do
    with_temp_dir("hide_raw", fn dir ->
      File.write!(Path.join(dir, "base.muro"), """
      import "std:path.muro"

      def EqN : spec Nat → Nat → Type := λ (a : Nat) → λ (b : Nat) → {a ≡ b : Nat}

      quotient QN := Nat / EqN

      quotient Two : Type where
        | aTwo : Two
        | bTwo : Two
        | abEq : {aTwo ≡ bTwo : Two}

      def mkRaw : run Two-raw := aTwo-raw
      def localCls : evidence Π (u : Two-raw) → Two := λ (u : Two-raw) → Two-cls u
      def localEq : evidence Π (u : Two-raw) → Π (v : Two-raw) → Two-rel u v → {Two-cls u ≡ Two-cls v : (_ : I) → Two} :=
        λ (u : Two-raw) → λ (v : Two-raw) → λ (r : Two-rel u v) → Two-eq u v r
      """)

      assert {:ok, base_book} = Load.file(Path.join(dir, "base.muro"))

      # Importers can use Form A `QN-cls`/`QN-eq`/`QN-ind`/`QN-indPath` and Form B's
      # public surface (`Two`, `aTwo`, `bTwo`, `abEq`, `Two-rec`, `Two-elimPath`).
      File.write!(Path.join(dir, "ok.muro"), """
      import "base.muro"
      import "std:path.muro"

      def okA : evidence QN := QN-cls 0
      def okAEq : evidence {QN-cls 0 ≡ QN-cls 0 : (_ : I) → QN} := QN-eq 0 0 refl

      def via : evidence Two → Nat :=
        Two-rec Nat natIsSet 0 0 (reflP Nat 0)

      def beta : evidence {via aTwo ≡ 0 : Nat} := refl

      def okLocalShadow : run Nat → Nat := λ (aTwo-raw : Nat) → aTwo-raw
      """)

      assert {:ok, _} = Load.file(Path.join(dir, "ok.muro"))

      # Every cross-file reference form to Form B internal names must be rejected
      # through the normal parser and loader.
      bypasses = [
        {"var_type",
         """
         import "base.muro"
         def peek : evidence Π (u : Two-raw) → Two := λ (u : Two-raw) → aTwo
         """, "Two-raw"},
        {"var_ctor",
         """
         import "base.muro"
         def peekCtor : evidence {aTwo-raw ≡ aTwo-raw : Nat} := refl
         """, "aTwo-raw"},
        {"match_pattern",
         """
         import "base.muro"
         def peek : run Nat :=
           match mkRaw motive (λ _ → Nat)
             | aTwo-raw => 0
             | bTwo-raw => 1
         """, "aTwo-raw"},
        {"session_payload",
         """
         import "base.muro"
         session s := send Two-raw end
         """, "Two-raw"},
        {"choreography_payload",
         """
         import "base.muro"
         choreography c
           roles alice, bob
           alice -> bob : msg Two-raw
         """, "Two-raw"},
        {"talk_payload",
         """
         import "base.muro"
         talk t := say alice bob Two-raw over
         """, "Two-raw"},
        {"repr_target",
         """
         import "base.muro"
         repr Two-raw := aTwo-raw => "a" | bTwo-raw => "b"
         """, "Two-raw"},
        {"repr_nested_ref",
         """
         import "base.muro"
         data Wrap : Type where
           mkW : Nat → Wrap
         repr Wrap := map { "v" => Two-raw }
         """, "Two-raw"},
        {"repr_else_ctor",
         """
         import "base.muro"
         data Wrap : Type where
           mkW : Nat → Wrap
         repr Wrap := integer else aTwo-raw
         """, "aTwo-raw"},
        {"conform_put",
         """
         import "base.muro"
         session s := send Nat end
         conform p : s := put aTwo-raw done
         """, "aTwo-raw"},
        {"read_put",
         """
         import "base.muro"
         place home := ambient
         scheme local := fixed home
         session s := send Nat end
         endpoint ep := s at local
         read stay r : ep at home := put aTwo-raw done
         """, "aTwo-raw"},
        {"session_case_arm",
         """
         import "base.muro"
         session s := recv (x : Nat) (case x | aTwo-raw => end)
         """, "aTwo-raw"},
        {"conform_match_arm",
         """
         import "base.muro"
         session s := recv Nat end
         conform p : s := get (x : Nat) (match x | aTwo-raw => done)
         """, "aTwo-raw"},
        {"conform_match_scrut",
         """
         import "base.muro"
         session s := recv Nat end
         conform p : s := get (x : Nat) (match aTwo-raw | zero => done | suc n => done)
         """, "aTwo-raw"},
        {"read_match_scrut",
         """
         import "base.muro"
         place home := ambient
         scheme local := fixed home
         session s := recv Nat end
         endpoint ep := s at local
         read stay r : ep at home := get (x : Nat) (match aTwo-raw done done)
         """, "aTwo-raw"},
        {"family_key",
         """
         import "base.muro"
         data Rep : Type where
           repOk : Rep
         session s-work := send Rep end
         session s-wait := recv Rep end
         conform p-work : s-work := put repOk done
         conform p-wait : s-wait := get (r : Rep) done
         meet slot : p-wait with p-work buffer 1
         family fam : slot per key of Two-raw
           aTwo-raw never held
         """, "Two-raw"},
        {"prefix_move",
         """
         import "base.muro"
         session s := send Nat end
         prefix pr : s :=
           send aTwo-raw
         """, "aTwo-raw"},
        {"temporal_forall_and_atom",
         """
         import "base.muro"
         data Rep : Type where
           repOk : Rep
         session s-work := send Rep end
         session s-wait := recv Rep end
         conform p-work : s-work := put repOk done
         conform p-wait : s-wait := get (r : Rep) done
         meet slot : p-wait with p-work buffer 1
         temporal t : slot := forall (k : Two-raw). always true
         """, "Two-raw"},
        {"temporal_member_key",
         """
         import "base.muro"
         data Rep : Type where
           repOk : Rep
         session s-work := send Rep end
         session s-wait := recv Rep end
         conform p-work : s-work := put repOk done
         conform p-wait : s-wait := get (r : Rep) done
         meet slot : p-wait with p-work buffer 1
         temporal t : slot := always (member aTwo-raw)
         """, "aTwo-raw"},
        {"temporal_opened_key",
         """
         import "base.muro"
         data Rep : Type where
           repOk : Rep
         session s-work := send Rep end
         session s-wait := recv Rep end
         conform p-work : s-work := put repOk done
         conform p-wait : s-wait := get (r : Rep) done
         meet slot : p-wait with p-work buffer 1
         temporal t : slot := always (opened aTwo-raw repOk)
         """, "aTwo-raw"},
        {"temporal_held_key",
         """
         import "base.muro"
         data Rep : Type where
           repOk : Rep
         session s-work := send Rep end
         session s-wait := recv Rep end
         conform p-work : s-work := put repOk done
         conform p-wait : s-wait := get (r : Rep) done
         meet slot : p-wait with p-work buffer 1
         temporal t : slot := always (held aTwo-raw repOk)
         """, "aTwo-raw"},
        {"temporal_resolved_key",
         """
         import "base.muro"
         data Rep : Type where
           repOk : Rep
         session s-work := send Rep end
         session s-wait := recv Rep end
         conform p-work : s-work := put repOk done
         conform p-wait : s-wait := get (r : Rep) done
         meet slot : p-wait with p-work buffer 1
         temporal t : slot := always (resolved aTwo-raw repOk)
         """, "aTwo-raw"},
        {"temporal_some_resolved_key",
         """
         import "base.muro"
         data Rep : Type where
           repOk : Rep
         session s-work := send Rep end
         session s-wait := recv Rep end
         conform p-work : s-work := put repOk done
         conform p-wait : s-wait := get (r : Rep) done
         meet slot : p-wait with p-work buffer 1
         temporal t : slot := always (some_resolved aTwo-raw repOk)
         """, "aTwo-raw"},
        {"temporal_earlier_resolved_key",
         """
         import "base.muro"
         data Rep : Type where
           repOk : Rep
         session s-work := send Rep end
         session s-wait := recv Rep end
         conform p-work : s-work := put repOk done
         conform p-wait : s-wait := get (r : Rep) done
         meet slot : p-wait with p-work buffer 1
         temporal t : slot := always (earlier_resolved aTwo-raw repOk)
         """, "aTwo-raw"},
        {"temporal_did_key",
         """
         import "base.muro"
         data Rep : Type where
           repOk : Rep
         session s-work := send Rep end
         session s-wait := recv Rep end
         conform p-work : s-work := put repOk done
         conform p-wait : s-wait := get (r : Rep) done
         meet slot : p-wait with p-work buffer 1
         temporal t : slot := always (done aTwo-raw (alice -> bob : msg))
         """, "aTwo-raw"},
        {"temporal_did_pick_key",
         """
         import "base.muro"
         data Rep : Type where
           repOk : Rep
         session s-work := send Rep end
         session s-wait := recv Rep end
         conform p-work : s-work := put repOk done
         conform p-wait : s-wait := get (r : Rep) done
         meet slot : p-wait with p-work buffer 1
         temporal t : slot := always (done aTwo-raw (alice chooses go))
         """, "aTwo-raw"},
        {"doc_clause",
         """
         import "base.muro"
         doc Two-raw "doc from importer"
         """, "Two-raw"},
        {"form_b_rel",
         """
         import "base.muro"
         def badRel : spec Type := Two-rel
         """, "Two-rel"},
        {"form_b_cls",
         """
         import "base.muro"
         def badCls : evidence Two := Two-cls mkRaw
         """, "Two-cls"},
        {"form_b_eq",
         """
         import "base.muro"
         def badEq : evidence Nat := (λ (_ : Type) → 0) Two-eq
         """, "Two-eq"},
        {"form_b_ind",
         """
         import "base.muro"
         def badInd : evidence Nat := (λ (_ : Type) → 0) Two-ind
         """, "Two-ind"},
        {"form_b_indPath",
         """
         import "base.muro"
         def badIndPath : evidence Nat := (λ (_ : Type) → 0) Two-indPath
         """, "Two-indPath"}
      ]

      for {label, src, expected_name} <- bypasses do
        p = Path.join(dir, "bad_#{label}.muro")
        File.write!(p, src)

        assert {:error, msg} = Load.file(p),
               "expected #{label} to be refused, got {:ok, _}"

        assert msg =~ "#{expected_name} is internal to the file that declares its quotient",
               "expected #{label} error to name #{expected_name}, got: #{inspect(msg)}"
      end

      # Local binders shadowing `aTwo-raw` remain allowed in `conform`/`read` match
      # scrutinees and in `forall (aTwo-raw : key)` family temporal formulas.
      shadow_proc_path = Path.join(dir, "shadow_proc_match.muro")

      File.write!(shadow_proc_path, """
      import "base.muro"

      data Flag : Type where
        f0 : Flag
        f1 : Flag

      place home := ambient
      scheme local := fixed home
      session sFlag := recv Flag end
      endpoint epFlag := sFlag at local

      conform pShadow : sFlag :=
        get (aTwo-raw : Flag) (match aTwo-raw | f0 => done | f1 => done)

      read stay rShadow : epFlag at home :=
        get (aTwo-raw : Flag) (match aTwo-raw done done)
      """)

      assert {:ok, _} = Load.file(shadow_proc_path)

      shadow_fam_path = Path.join(dir, "shadow_temporal_family.muro")

      File.write!(shadow_fam_path, """
      import "base.muro"

      data Step : Type where
        front : Step
        worker : Step

      data Rep : Type where
        repOk : Rep

      session s-work := send Rep end
      session s-wait := recv Rep end
      conform p-work : s-work := put repOk done
      conform p-wait : s-wait := get (r : Rep) done
      meet slot : p-wait with p-work buffer 1

      family fam : slot per key of Step
        front never held
        worker held until front resolved
        publish once, held until worker resolved for every key

      temporal shadow-hold : fam :=
        forall (aTwo-raw : key). always ((opened aTwo-raw worker) implies (some_resolved aTwo-raw front))

      temporal shadow-member : fam :=
        forall (aTwo-raw : key). always (((opened publish) and (member aTwo-raw)) implies (some_resolved aTwo-raw worker))

      temporal shadow-atoms : fam :=
        forall (aTwo-raw : key). always (((held aTwo-raw worker) or (resolved aTwo-raw front) or (earlier_resolved aTwo-raw front)) implies true)

      choreography plan
        roles alice, bob
        alice -> bob : msg
        alice chooses
          go: alice -> bob : go
          stop: alice -> bob : stop

      family rollout : plan per key

      temporal shadow-did : rollout :=
        forall (aTwo-raw : key). always ((done aTwo-raw (alice chooses go)) implies (done aTwo-raw (alice -> bob : msg)))
      """)

      assert {:ok, _} = Load.file(shadow_fam_path)

      # Per-declaration diagnostic isolation in `Load.survey` (`muro check --json`) and LSP:
      # healthy sibling definitions stay `proved`, the offending declaration is `failed` with
      # an exact LSP range (not 0:0), and cross-file hover/definition refuses hidden names.
      iso_path = Path.join(dir, "survey_isolation.muro")

      File.write!(iso_path, """
      import "base.muro"

      def healthyRun : run Nat := 42

      def sneakMatch : run Nat :=
        match mkRaw motive (λ _ → Nat)
          | aTwo-raw => 0
          | bTwo-raw => 1
      """)

      assert {:ok, iso_survey} = Load.survey(iso_path)
      assert iso_survey.checked == true
      iso_report = Report.document([iso_survey], "0.29.66")
      [iso_file_doc] = iso_report["files"]
      iso_defs = Map.new(iso_file_doc["definitions"], &{&1["name"], &1})
      assert iso_defs["healthyRun"]["status"] == "proved"
      assert iso_defs["sneakMatch"]["status"] == "failed"
      assert hd(iso_defs["sneakMatch"]["messages"])["text"] =~ "aTwo-raw is internal"

      iso_src = File.read!(iso_path)
      iso_an = Analyze.analyze(iso_path, iso_src)
      assert [lsp_diag] = iso_an.diagnostics
      assert lsp_diag["range"]["start"]["line"] == 4
      assert lsp_diag["message"] =~ "sneakMatch: aTwo-raw is internal"

      {atwo_raw_off, _} = :binary.match(iso_src, "aTwo-raw")
      atwo_raw_pos = Position.byte_to_lsp(iso_src, atwo_raw_off, iso_an.encoding)
      assert Analyze.hover(iso_an, atwo_raw_pos) == nil
      assert Analyze.definition(iso_an, atwo_raw_pos) == nil

      # Even inside the defining file, `doc` refuses `quotient_internal` helpers omitted from `definitions`.
      own_doc_path = Path.join(dir, "own_doc.muro")

      File.write!(own_doc_path, """
      quotient LocalQ : Type where
        lpt : LocalQ

      doc LocalQ--eval "internal helper"
      """)

      assert {:error, own_doc_err} = Load.file(own_doc_path)
      assert own_doc_err =~ "doc LocalQ--eval: not a definition in scope"

      # Exhaustiveness: unknown declaration kinds or AST forms raise instead of bypassing.
      hidden = MapSet.new(["Two-raw", "aTwo-raw"])

      assert_raise ArgumentError, ~r/unhandled declaration kind/, fn ->
        Visibility.check_decl(%{kind: :future_decl, name: "x"}, hidden)
      end

      assert_raise ArgumentError, ~r/unhandled term/, fn ->
        Visibility.check_decl(%{name: "x", mode: :run, type: :nat, body: {:future_tm}}, hidden)
      end

      assert_raise ArgumentError, ~r/unhandled repr shape/, fn ->
        Visibility.check_decl(%{kind: :repr, name: "Nat", body: {:future_shape}}, hidden)
      end

      assert_raise ArgumentError, ~r/unhandled session protocol/, fn ->
        Visibility.check_decl(
          %{kind: :session, name: "s", params: [], proto: {:future_proto}},
          hidden
        )
      end

      assert_raise ArgumentError, ~r/unhandled choreography node/, fn ->
        Visibility.check_decl(%{kind: :choreography, name: "c", body: {:future_choreo}}, hidden)
      end

      assert_raise ArgumentError, ~r/unhandled talk node/, fn ->
        Visibility.check_decl(%{kind: :talk, name: "t", body: {:future_talk}}, hidden)
      end

      assert_raise ArgumentError, ~r/unhandled process node/, fn ->
        Visibility.check_decl(
          %{kind: :conform, name: "p", session: "s", proc: {:future_proc}},
          hidden
        )
      end

      assert_raise ArgumentError, ~r/unhandled payload type/, fn ->
        Visibility.check_decl(
          %{kind: :session, name: "s", params: [], proto: {:send, {:future_pay}, :end}},
          hidden
        )
      end

      assert_raise ArgumentError, ~r/unhandled temporal formula/, fn ->
        Visibility.check_decl(
          %{kind: :temporal, name: "t", meeting: "m", formula: {:future_formula}},
          hidden
        )
      end

      assert_raise ArgumentError, ~r/unhandled temporal key/, fn ->
        Visibility.check_decl(
          %{kind: :temporal, name: "t", meeting: "m", formula: {:member, :not_a_binary}},
          hidden
        )
      end

      assert_raise ArgumentError, ~r/unhandled family hold/, fn ->
        Visibility.check_decl(
          %{
            kind: :family,
            name: "f",
            meeting: "m",
            key: nil,
            rules: [%{ctor: "a", hold: :future}]
          },
          hidden
        )
      end

      # Direct `check_book` on a book with no cross-file violations succeeds cleanly.
      assert :ok = Visibility.check_book(base_book)
    end)
  end

  test "Form B telescope renaming preserves dependent constructors, dependent equations, and generated-name hygiene" do
    valid_src = """
    import "std:path.muro"

    data Box : Nat → Type where
      mkBox : Π (n : Nat) → Box n

    -- 1. Anonymous field before `x0`, shadowed `n` binders, and self-dependent shadowing.
    quotient DepAnon : Type where
      mkAnon  : Nat → Π (x0 : Nat) → Box x0 → DepAnon
      mkShad  : Π (n : Nat) → Π (n : Nat) → Box n → DepAnon
      mkBoth  : Π (n : Nat) → Box n → Π (n : Nat) → Box n → DepAnon
      mkChain : Π (n : Nat) → Π (n : Box n) → Unit → DepAnon

    def depAnonOk  : evidence DepAnon := mkAnon 0 1 (mkBox 1)
    def depShadOk  : evidence DepAnon := mkShad 0 1 (mkBox 1)
    def depBothOk  : evidence DepAnon := mkBoth 2 (mkBox 2) 5 (mkBox 5)
    def depChainOk : evidence DepAnon := mkChain 2 (mkBox 2) tt

    -- 2. Parameter named `x0` is not captured by generated field names.
    quotient BagX0 (x0 : Type) : Type where
      nilX0  : BagX0 x0
      consX0 : x0 → BagX0 x0 → BagX0 x0

    def bagX0Ok : evidence BagX0 Nat := consX0 Nat 5 (nilX0 Nat)

    -- 3. Dependent non-Q binders in equations (including shadowed dependent binders and mixed Q/dependent binders).
    quotient DepEq : Type where
      mkD  : Π (n : Nat) → Box n → DepEq
      stepD : DepEq → DepEq
      eq1  : Π (zz123 : Nat) → Π (bb456 : Box zz123) →
             {mkD zz123 bb456 ≡ mkD zz123 bb456 : DepEq}
      eq2  : Π (n : Nat) → Π (n : Nat) → Π (b : Box n) →
             {mkD n b ≡ mkD n b : DepEq}
      eq3  : Π (n : Nat) → Π (x : DepEq) → Π (b : Box n) →
             {stepD x ≡ stepD x : DepEq}

    def evalDepEq : evidence DepEq → Nat :=
      DepEq-rec Nat natIsSet
        (λ (n : Nat) → λ (_ : Box n) → n)
        (λ (k : Nat) → suc k)
        (λ (zz123 : Nat) → λ (_ : Box zz123) → reflP Nat zz123)
        (λ (_ : Nat) → λ (n : Nat) → λ (_ : Box n) → reflP Nat n)
        (λ (_ : Nat) → λ (k : Nat) → λ (_ : Box _) → reflP Nat (suc k))

    def evalDepEq-beta : evidence {evalDepEq (stepD (mkD 4 (mkBox 4))) ≡ 5 : Nat} := refl

    -- 4. Hygiene against generated names in Form B parameters and fields.
    quotient HygBParam (HygBParam-raw : Type) (HygBParam-cls : Type) : Type where
      nilHP  : HygBParam HygBParam-raw HygBParam-cls
      consHP : HygBParam-raw → HygBParam-cls → HygBParam HygBParam-raw HygBParam-cls →
               HygBParam HygBParam-raw HygBParam-cls
      eqHP   : Π (a : HygBParam-raw) → Π (b : HygBParam-cls) →
               Π (xs : HygBParam HygBParam-raw HygBParam-cls) →
               {consHP a b xs ≡ consHP a b xs : HygBParam HygBParam-raw HygBParam-cls}

    def hygBParamVal : evidence HygBParam Nat Unit :=
      consHP Nat Unit 9 tt (nilHP Nat Unit)

    quotient HygBField (B : Type) : Type where
      nilHF  : HygBField B
      consHF : Π (HygBField-cls : Nat) → Π (HygBField--eval : Nat) →
               Π (HygBField--elimPath-raw : Nat) →
               B → HygBField B → HygBField B
      eqHF   : Π (HygBField-cls : Nat) → Π (HygBField--eval : Nat) →
               Π (HygBField--elimPath-raw : Nat) →
               Π (a : B) → Π (xs : HygBField B) →
               {consHF HygBField-cls HygBField--eval HygBField--elimPath-raw a xs ≡
                consHF HygBField-cls HygBField--eval HygBField--elimPath-raw a xs : HygBField B}

    def hygBFieldVal : evidence HygBField Nat :=
      consHF Nat 1 2 3 9 (nilHF Nat)
    """

    with_temp_muro("form_b_dep_hygiene", valid_src, fn path ->
      assert {:ok, book} = Load.file(path)
      assert_agda_covered_accept(path, book)
    end)

    # Ill-typed dependent calls must expand cleanly and be refused by the type checker.
    type_refused_cases = [
      {"dep_anon_wrong_arg",
       """
       data Box : Nat → Type where
         mkBox : Π (n : Nat) → Box n
       quotient DepAnon : Type where
         mk : Nat → Π (x0 : Nat) → Box x0 → DepAnon
       def wrong : evidence DepAnon := mk 0 1 (mkBox 0)
       """},
      {"dep_shadow_wrong_arg",
       """
       data Box : Nat → Type where
         mkBox : Π (n : Nat) → Box n
       quotient DepC2 : Type where
         mk : Π (n : Nat) → Π (n : Nat) → Box n → DepC2
       def wrong : evidence DepC2 := mk 0 1 (mkBox 0)
       """},
      {"dep_both_wrong_second",
       """
       data Box : Nat → Type where
         mkBox : Π (n : Nat) → Box n
       quotient DepBoth : Type where
         mkBoth : Π (n : Nat) → Box n → Π (n : Nat) → Box n → DepBoth
       def wrong : evidence DepBoth := mkBoth 2 (mkBox 2) 5 (mkBox 2)
       """},
      {"dep_chain_wrong_arg",
       """
       data Box : Nat → Type where
         mkBox : Π (n : Nat) → Box n
       quotient DepChain : Type where
         mkChain : Π (n : Nat) → Π (n : Box n) → Unit → DepChain
       def wrong : evidence DepChain := mkChain 2 (mkBox 3) tt
       """}
    ]

    for {label, src} <- type_refused_cases do
      with_temp_muro("refuse_#{label}", src, fn path ->
        assert_agda_covered_refuse(path)
      end)
    end

    # Parameter-shadowing, self-shadowing, and constructor-shadowing clauses must be refused upfront.
    expand_refused_cases = [
      {"eq_shadows_param_nat",
       """
       quotient Foo (A : Type) : Type where
         z  : Foo A
         eq : Π (A : Nat) → {z ≡ z : Foo A}
       """, "must equate terms in Foo A"},
      {"eq_shadows_param_type",
       """
       quotient Foo (A : Type) : Type where
         mk : A → Foo A
         eq : Π (A : Type) → Π (x : A) → {mk x ≡ mk x : Foo A}
       """, "must equate terms in Foo A"},
      {"ctor_shadows_param",
       """
       data Box : Nat → Type where
         mkBox : Π (n : Nat) → Box n
       quotient Foo (A : Type) : Type where
         mk : Π (A : Nat) → Box A → Foo A
       """, "must target Foo A"},
      {"eq_shadows_self_q",
       """
       quotient Foo : Type where
         z  : Foo
         eq : Π (Foo : Type) → Π (x : Foo) → {x ≡ x : Foo}
       """, "must equate terms in Foo"},
      {"eq_shadows_ctor_with_nat",
       """
       quotient Foo : Type where
         z  : Foo
         eq : Π (z : Nat) → {z ≡ z : Foo}
       """, "endpoints must be built from point constructors of Foo and equation variables"},
      {"eq_shadows_rec_binder_with_nat",
       """
       quotient Foo : Type where
         z  : Foo
         eq : Π (z : Foo) → Π (z : Nat) → {z ≡ z : Foo}
       """, "endpoints must be built from point constructors of Foo and equation variables"}
    ]

    for {label, src, expected} <- expand_refused_cases do
      with_temp_muro("refuse_#{label}", src, fn path ->
        assert {:error, msg} = Load.open(path, check: false),
               "expected #{label} to fail expansion"

        assert msg =~ expected
        assert {:error, msg2} = Load.file(path)
        assert msg2 =~ expected
      end)
    end
  end

  test "mode wall refuses run definitions returning, consuming, or constructing surface quotients" do
    cases = [
      {"run_ret",
       """
       def EqN : spec Nat → Nat → Type := λ (a : Nat) → λ (b : Nat) → {a ≡ b : Nat}
       quotient QN := Nat / EqN
       def bad : run QN := QN-cls 0
       """},
      {"run_ctor_b",
       """
       quotient BoxQ : Type where
         mkBox : Nat → BoxQ
         eqBox : Π (n : Nat) → {mkBox n ≡ mkBox n : BoxQ}
       def bad : run Nat → Nat := λ (n : Nat) → (λ (_ : BoxQ) → n) (mkBox n)
       """},
      {"run_live_arg",
       """
       quotient BoxQ : Type where
         mkBox : Nat → BoxQ
       def bad : run BoxQ → Nat := λ (b : BoxQ) → (λ (_ : BoxQ) → 0) b
       """},
      {"run_rec_call",
       """
       import "std:path.muro"
       quotient BoxQ : Type where
         mkBox : Nat → BoxQ
       def bad : run BoxQ → Nat := BoxQ-rec Nat natIsSet (λ (n : Nat) → n)
       """}
    ]

    for {label, src} <- cases do
      with_temp_muro("wall_#{label}", src, fn path ->
        assert_agda_covered_refuse(path)
      end)
    end
  end

  test "parser and expander report clear diagnostics on malformed quotient declarations" do
    bad_cases = [
      {"missing_sep",
       """
       quotient Q
       """, "expected := Carrier / Rel or : Type where"},
      {"missing_where",
       """
       quotient Q : Type
       def x : run Nat := 0
       """, "expected where"},
      {"missing_slash",
       """
       def R : spec Nat → Nat → Type := λ (a : Nat) → λ (b : Nat) → {a ≡ b : Nat}
       quotient Q := Nat R
       """, "expected / after quotient carrier"},
      {"dup_param_a",
       """
       def R : spec Nat → Nat → Type := λ (a : Nat) → λ (b : Nat) → {a ≡ b : Nat}
       quotient Q (A : Type) (A : Type) := Nat / R
       """, "duplicate quotient parameter A"},
      {"dup_param_b",
       """
       quotient Q (A : Type) (A : Type) : Type where
         c : Q A A
       """, "duplicate quotient parameter A"},
      {"wildcard_param_a",
       """
       def R : spec Nat → Nat → Type := λ (a : Nat) → λ (b : Nat) → {a ≡ b : Nat}
       quotient Q (_ : Type) := Nat / R
       """, "quotient parameter cannot be _"},
      {"wildcard_param_b",
       """
       quotient Q (_ : Type) : Type where
         c : Q Nat
       """, "quotient parameter cannot be _"},
      {"param_same_as_q_b",
       """
       quotient Q (Q : Type) : Type where
         c : Q Q
       """, "quotient parameter Q cannot have the same name as quotient Q"},
      {"non_type_param_b",
       """
       quotient Pointed (A : Type) (pt : A) : Type where
         base : Pointed A pt
       """, "algebraic quotient parameter pt must have type Type"},
      {"bad_sort",
       """
       quotient Q : Nat where
         c : Q
       """, "a quotient sort must be Type"},
      {"empty_where",
       """
       quotient Q : Type where
       """, "a quotient block requires at least one constructor"},
      {"no_point_ctor",
       """
       quotient Q : Type where
         eqOnly : Π (x : Q) → {x ≡ x : Q}
       """, "requires at least one point constructor"},
      {"wrong_eq_target",
       """
       quotient Q : Type where
         zQ : Q
         badEq : {0 ≡ 0 : Nat}
       """, "must equate terms in Q"},
      {"non_dep_interval_ok",
       """
       quotient Q (B : Type) : Type where
         zQ : Q B
         okEq : {zQ ≡ zQ : (i : I) → Q B}
       """, nil},
      {"negative_field",
       """
       quotient Q : Type where
         zQ : Q
         bad : (Q → Nat) → Q
       """, "recursive occurrences of Q must be direct fields of type Q"},
      {"dup_ctor",
       """
       quotient Q : Type where
         zQ : Q
         zQ : Nat → Q
       """, "duplicate quotient constructor zQ"},
      {"reserved_ctor",
       """
       quotient Q : Type where
         Q-rec : Q
       """, "collides with generated definition Q-rec"},
      {"reserved_internal_eval",
       """
       quotient Q : Type where
         zQ : Q
         Q--eval : Q
       """, "collides with generated definition Q--eval"},
      {"reserved_internal_lift",
       """
       quotient Q : Type where
         zQ : Q
         stepQ : Q → Q
         Q--lift-stepQ-s0 : Q
       """, "collides with generated definition Q--lift-stepQ-s0"},
      {"reserved_internal_eq_stage",
       """
       quotient Q : Type where
         zQ : Q
         idQ : Π (x : Q) → {x ≡ x : Q}
         Q--eq-idQ-s0 : Q
       """, "collides with generated definition Q--eq-idQ-s0"},
      {"raw_ctor_collision",
       """
       quotient Q : Type where
         foo : Q
         foo-raw : Q
       """, "collides with generated raw constructor foo-raw of foo"},
      {"raw_ctor_collides_with_q_name",
       """
       quotient Foo-raw : Type where
         Foo : Foo-raw
       """, "generates raw constructor Foo-raw which collides with generated definition Foo-raw"},
      {"param_shadow_ctor",
       """
       quotient Q (B : Type) : Type where
         mk : Π (B : Nat) → Q B
       """, "must target Q B"},
      {"param_shadow_eq",
       """
       quotient Q (B : Type) : Type where
         mk : B → Q B
         eq : Π (x : B) → Π (B : Nat) → {mk x ≡ mk x : Q B}
       """, "must equate terms in Q B"},
      {"erased_rec_field",
       """
       quotient Q : Type where
         zQ : Q
         sQ : Π (-x : Q) → Q
       """, "recursive Q fields must use an unmarked affine binder"},
      {"linear_rec_field",
       """
       quotient Q : Type where
         zQ : Q
         sQ : Π (%1 x : Q) → Q
       """, "recursive Q fields must use an unmarked affine binder"},
      {"reuse_rec_field",
       """
       quotient Q : Type where
         zQ : Q
         sQ : Π (+x : Q) → Q
       """, "recursive Q fields must use an unmarked affine binder"},
      {"non_affine_eq_q_binder",
       """
       quotient Q : Type where
         zQ : Q
         eqQ : Π (-x : Q) → {zQ ≡ zQ : Q}
       """, "must use an unmarked affine binder"},
      {"linear_non_rec_field_no_rec",
       """
       quotient Q : Type where
         mk : Π (%1 x : Nat) → Q
       """,
       "quotient constructor mk: linear (%1) binder x is not supported on quotient constructors"},
      {"linear_non_rec_field_with_rec",
       """
       quotient Q : Type where
         z : Q
         mk : Π (%1 x : Nat) → Q → Q
       """,
       "quotient constructor mk: linear (%1) binder x is not supported on quotient constructors"},
      {"linear_grade_non_rec_field",
       """
       quotient Q : Type where
         mk : Π (x : (1, 0) Nat) → Q
       """,
       "quotient constructor mk: linear grade on binder x is not supported on quotient constructors"},
      {"linear_non_q_eq_binder",
       """
       quotient Q : Type where
         z : Q
         mk : Nat → Q
         eq : Π (%1 x : Nat) → {mk x ≡ z : Q}
       """, "quotient equation eq: linear (%1) binder x is not supported on quotient equations"},
      {"bounded_grade_0w_field",
       """
       quotient Q : Type where
         z : Q
         mk : Π (n : (0, ω) Nat) → Q → Q
       """,
       "quotient constructor mk: bounded grade (0, ω) on binder n is not supported on quotient constructors"},
      {"bounded_grade_2w_field",
       """
       quotient Q : Type where
         z : Q
         mk : Π (n : (2, ω) Nat) → Q → Q
       """,
       "quotient constructor mk: bounded grade (2, ω) on binder n is not supported on quotient constructors"},
      {"bounded_grade_01_field",
       """
       quotient Q : Type where
         z : Q
         mk : Π (n : (0, 1) Nat) → Q → Q
       """,
       "quotient constructor mk: bounded grade (0, 1) on binder n is not supported on quotient constructors"},
      {"bounded_grade_iv_field",
       """
       quotient Q : Type where
         z : Q
         mk : Π (n : ([0, 1], [0, ω]) Nat) → Q → Q
       """,
       "quotient constructor mk: bounded grade ([0, 1], [0, ω]) on binder n is not supported on quotient constructors"},
      {"bounded_grade_eq_binder",
       """
       quotient Q : Type where
         z : Q
         mk : Nat → Q
         eq : Π (n : (0, ω) Nat) → {mk n ≡ z : Q}
       """,
       "quotient equation eq: bounded grade (0, ω) on binder n is not supported on quotient equations"},
      {"reuse_param_b",
       """
       quotient Q (+A : Type) : Type where
         z : Q A
       """, "algebraic quotient parameter A: reusable grade on Type parameter is not supported"},
      {"bounded_type_grade_param_b",
       """
       quotient Q (A : (0, 1) Type) : Type where
         z : Q A
       """,
       "algebraic quotient parameter A: bounded type grade 1 is not supported on algebraic quotient parameters"},
      {"dup_inline_and_clause_doc",
       """
       quotient Q : Type where
         zQ : Q doc "inline"
       doc zQ "clause"
       """, "doc zQ: this name already has a doc"},
      {"nat_bound_ctor",
       """
       quotient Q : Type where
         c : (n : Nat) {n ≤ 3} → Q
       """, "quotient constructors do not take nat bounds"},
      {"double_doc_ctor",
       """
       quotient Q : Type where
         c : Q doc "first" doc "second"
       """, "a constructor has one doc"},
      {"bad_eq_arity",
       """
       quotient Q : Type where
         mkQ : Nat → Q
         badEq : {mkQ ≡ mkQ : Q}
       """, "constructor mkQ expects 1 argument"},
      {"q_in_non_rec_slot",
       """
       quotient Q : Type where
         mkQ : Nat → Q
         badEq : Π (x : Q) → {mkQ x ≡ mkQ 0 : Q}
       """, "non-recursive argument of mkQ cannot mention Q"}
    ]

    for {label, src, expected} <- bad_cases do
      if expected == nil do
        with_temp_muro("ok_#{label}", src, fn path ->
          assert {:ok, _} = Load.file(path)
        end)
      else
        with_temp_muro("bad_#{label}", src, fn path ->
          assert {:error, msg} = Load.file(path)
          assert msg =~ expected, "expected #{inspect(msg)} to match #{inspect(expected)}"
        end)
      end
    end
  end

  test "quotient remains usable as a term-level identifier alongside surface quotient declarations" do
    src = """
    def quotient : run Nat := 1

    def addQuotL : run Nat → Nat :=
      λ (quotient : Nat) → plus quotient 1

    def addQuotGlobalL : run Nat := plus quotient 2

    def addQuotGlobalR : run Nat := plus 2 quotient

    def matchQuot : run Nat → Nat :=
      λ (n : Nat) →
        match n motive (λ quotient → Nat)
          | 0 => 0
          | suc quotient => plus quotient 1

    def multiLineAppQuot : run (Nat → Nat) → Nat → Nat :=
      λ (f : Nat → Nat) → λ (quotient : Nat) → f
        quotient

    def EqN : spec Nat → Nat → Type := λ (a : Nat) → λ (b : Nat) → {a ≡ b : Nat}
    quotient Q1 := Nat / EqN
    quotient Q2 : Type where
      z2 : Q2
    """

    with_temp_muro("quotient_ident_compat", src, fn path ->
      assert {:ok, _book} = Load.file(path)
      assert {:ok, "6"} = Muro.Run.eval(path, "addQuotL", ["5"])
      assert {:ok, "3"} = Muro.Run.eval(path, "addQuotGlobalL", [])
      assert {:ok, "3"} = Muro.Run.eval(path, "addQuotGlobalR", [])
      assert {:ok, "4"} = Muro.Run.eval(path, "matchQuot", ["4"])
    end)

    with_temp_muro(
      "quotient_ctor_compat",
      """
      data QuotBox : Type where
        quotient : QuotBox

      quotient QAfterCtor : Type where
        qac : QAfterCtor
      """,
      fn path ->
        assert {:ok, _} = Load.file(path)
      end
    )

    with_temp_muro(
      "quotient_payload_compat",
      """
      data quotient : Type where
        mkQuotPayload : Nat → quotient

      session sendQuotType := send quotient end
      """,
      fn path ->
        assert {:ok, _} = Load.file(path)
      end
    )
  end

  test "quotient_algebra.muro emits cleanly with zero Form B raw carrier residue across every backend" do
    path = "examples/quotient_algebra.muro"
    {:ok, loaded} = Load.file(path)

    assert Enum.any?(loaded, &(Map.get(&1, :name) == "BagH-raw"))
    assert Enum.any?(loaded, &(Map.get(&1, :name) == "CMon-raw"))

    emitted_book = Prelude.for_emit(loaded)
    erased = Muro.Grade.erase_book(emitted_book)

    assert {:ok, ir_funs} = Muro.IR.elaborate(erased, refuse_f32: true)
    assert :ok = Muro.IR.Check.check(ir_funs)
    pruned = QuotientRaw.prune(erased, funs: ir_funs)
    refute Enum.any?(pruned, &(Map.get(&1, :name) in ["BagH-raw", "CMon-raw"]))

    pic = Muro.EmitExamples.picture(path)

    for backend <- [
          :elixir,
          :c,
          :rust,
          :zig,
          :asm,
          :js,
          :go,
          :lean,
          :haskell,
          :otp,
          :node,
          :mbi,
          :exunit,
          :wgsl
        ] do
      res = Map.fetch!(pic, backend)

      assert is_tuple(res) and elem(res, 0) == :ok,
             "expected backend #{inspect(backend)} to succeed, got: #{inspect(res)}"

      text = flatten_output(res)
      refute text =~ "BagH-raw", "unexpected BagH-raw in #{backend}"
      refute text =~ "CMon-raw", "unexpected CMon-raw in #{backend}"
      refute text =~ "nilB-raw", "unexpected nilB-raw in #{backend}"
      refute text =~ "zeroM-raw", "unexpected zeroM-raw in #{backend}"
    end

    for {label, res} <- [
          {:python, Muro.Emit.Python.render(erased, "quotient_algebra")},
          {:rattle, Muro.Emit.Rattle.render(erased, "quotient_algebra")},
          {:v, Muro.Emit.V.render(erased, path)},
          {:bend, Muro.Emit.Bend.render(emitted_book, path)},
          {:cobol, Muro.Emit.Cobol.render(erased, path)},
          {:haskell_linear, Muro.Emit.Haskell.render(emitted_book, path, linear: true)},
          {:pytest, Muro.emit_pytest(path)},
          {:rust_test, Muro.emit_rust_test(path)},
          {:csharp_test, Muro.emit_csharp_test(path)},
          {:fsharp_test, Muro.emit_fsharp_test(path)}
        ] do
      assert is_tuple(res) and elem(res, 0) == :ok,
             "expected #{label} to succeed, got: #{inspect(res)}"

      text = flatten_output(res)
      refute text =~ "BagH-raw", "unexpected BagH-raw in #{label}"
      refute text =~ "CMon-raw", "unexpected CMon-raw in #{label}"
      refute text =~ "BagHzdraw", "unexpected BagHzdraw in #{label}"
      refute text =~ "CMonzdraw", "unexpected CMonzdraw in #{label}"
    end

    assert {:ok, "12"} = Muro.Run.eval(path, "batchSum", ["3", "4", "5"])
  end

  test "per-backend QuotientRaw pruning strips erased Q-raw and retains live Q-raw across data, param, alias, protocol, repr, and import kinds" do
    bag = """
    quotient Bag (B : Type) : Type where
      nilB  : Bag B
      consB : B → Bag B → Bag B
      swapB : Π (x : B) → Π (y : B) → Π (xs : Bag B) →
              {consB y (consB x xs) ≡ consB x (consB y xs) : Bag B}
    """

    two = """
    quotient Two : Type where
      aTwo : Two
      bTwo : Two
      abEq : {aTwo ≡ bTwo : Two}
    """

    # 1. Erased run positions and erased data fields drop Q-raw across backends.
    for {label, src, eval_fn, expected_val} <- [
          {"erased_raw_strip",
           bag <>
             """
             def fEq : run Π (-h : {Bag-cls Nat nilB-raw ≡ nilB Nat : Bag Nat}) → Nat :=
               λ (-h : {Bag-cls Nat nilB-raw ≡ nilB Nat : Bag Nat}) → 10
             def gEq : run Nat := fEq refl
             def fRaw : run Π (-b : Bag-raw Nat) → Nat := λ (-b : Bag-raw Nat) → 20
             def gRaw : run Nat := fRaw nilB-raw
             def eq-gEq : evidence {gEq ≡ 10 : Nat} := refl
             def eq-gRaw : evidence {gRaw ≡ 20 : Nat} := refl
             """, "gRaw", "20"},
          {"erased_wrap_raw_strip",
           bag <>
             """
             data Wrap : Type where
               mkWrap : Π (-b : Bag-raw Nat) → Nat → Wrap
             def mkW : run Wrap := mkWrap nilB-raw 42
             def gWrap : run Nat := match mkW motive (λ _ → Nat) | mkWrap _ n => n
             """, "gWrap", "42"},
          {"erased_poly_raw_strip",
           bag <>
             """
             data WrapP (A : Type) : Type where
               mkWrapP : Π (-b : Bag-raw A) → A → WrapP A
             def mkWP : run WrapP Nat := mkWrapP nilB-raw 7
             def gWrapP : run Nat := match mkWP motive (λ _ → Nat) | mkWrapP _ n => n
             """, "gWrapP", "7"},
          {"erased_field_box_and_unboxed_drop",
           bag <>
             """
             data Box (-A : Type) : Type where
               mkBox : A → Box A
             data WrapE : Type where
               mkWE : Π (-b : Box (Bag-raw Nat)) → Nat → WrapE
             unboxed data WordWrap : Type where
               mkWW : Π (-b : Bag-raw Nat) → U32 → WordWrap
             def mkW : run WrapE := mkWE (mkBox nilB-raw) 7
             def unW : run Nat := match mkW motive (λ _ → Nat) | mkWE _ n => n
             def mkU : run WordWrap := mkWW nilB-raw (toU32 3)
             """, "unW", "7"},
          {"data_value_index_drop",
           bag <>
             """
             data Idx : Bag-raw Nat → Type where
               mkIdx : Idx nilB-raw
             data IdxE : Π (-b : Bag-raw Nat) → Type where
               mkIdxE : IdxE nilB-raw
             def f1 : run Idx nilB-raw → Nat :=
               λ (v : Idx nilB-raw) →
                 match v motive (λ (b : Bag-raw Nat) → λ (_ : Idx b) → Nat)
                   | mkIdx => 1
             def f2 : run IdxE nilB-raw → Nat :=
               λ (v : IdxE nilB-raw) →
                 match v motive (λ (-b : Bag-raw Nat) → λ (_ : IdxE b) → Nat)
                   | mkIdxE => 2
             def g : run Nat := plus (f1 mkIdx) (f2 mkIdxE)
             """, "g", "3"},
          {"quantity_grade0_proof_type_drop",
           bag <>
             """
             def f : run Π (h : (0, ω) {Bag-cls Nat nilB-raw ≡ nilB Nat : Bag Nat}) → Nat :=
               λ (h : (0, ω) {Bag-cls Nat nilB-raw ≡ nilB Nat : Bag Nat}) → 5
             def g : run Nat := f refl
             """, "g", "5"},
          {"poly_run_erased_type_arg_quot_drop",
           bag <>
             """
             def tag : run Π (-A : Type) → Nat := λ (-A : Type) → 42
             def useQuot : run Nat := tag (Bag Nat)
             """, "useQuot", "42"},
          {"closed_aliases_and_beta_drop",
           bag <>
             """
             def K : spec Π (-A : Type) → Π (-B : Type) → Type := λ (-A : Type) → λ (-B : Type) → B
             def ViaDrop : spec Type := (λ (-A : Type) → Nat) (Bag-raw Nat)
             def Choose : spec Nat → Type :=
               λ (n : Nat) → match n motive (λ _ → Type) | 0 => Bag-raw Nat | suc _ => Nat
             def fK : run K (Bag-raw Nat) Nat := 5
             def fV : run ViaDrop → Nat := λ (x : ViaDrop) → x
             def fC : run Choose 1 := 9
             def g : run Nat := fV 1
             """, "g", "1"}
        ] do
      with_temp_muro(label, src, fn path ->
        assert {:ok, loaded} = Load.file(path)
        emitted = Prelude.for_emit(loaded)
        erased = Muro.Grade.erase_book(emitted)
        assert {:ok, ^expected_val} = Muro.Run.eval(path, eval_fn, [])

        # Bend (which respects `(0, ω)` kernel erasure) and JS/Haskell/Go/Rust/C all drop Bag-raw
        # when the book is within their fragments.
        if label != "quantity_grade0_proof_type_drop" do
          assert {:ok, mjs, dts} = Muro.Emit.JS.render(erased, label, path: path)
          refute mjs <> "\n" <> dts =~ "Bag_raw"
          refute mjs <> "\n" <> dts =~ "Bag-raw"
        end

        if label in [
             "erased_raw_strip",
             "erased_wrap_raw_strip",
             "quantity_grade0_proof_type_drop"
           ] do
          assert {:ok, bend_src} = Muro.Emit.Bend.render(emitted, path)
          refute bend_src =~ "Bagzdraw"
        end

        if label == "poly_run_erased_type_arg_quot_drop" do
          assert {:ok, rs_src} = Muro.Emit.Rust.render(erased, label)
          refute rs_src =~ "Bagzdraw"

          assert {:ok, c_h, c_c} =
                   Muro.Emit.C.render(erased, label, path: path)
                   |> then(fn {:ok, {h, c}} -> {:ok, h, c} end)

          refute c_h <> "\n" <> c_c =~ "Bag_raw"
        end

        if label in ["erased_raw_strip", "erased_wrap_raw_strip"] do
          assert {:ok, cobol_src} = Muro.Emit.Cobol.render(erased, path)
          refute cobol_src =~ "Bag-raw"
        end
      end)
    end

    # 2. Live Q-raw uses (direct, spec alias, erased type params, type index, Bend type arg,
    #    transitive Form B, repr, session, choreography, talk, family) retain Q-raw.
    with_temp_muro(
      "live_raw_keep",
      bag <>
        """
        def MyRaw : spec Type := Bag-raw Nat

        data BoxRaw : Type where
          mkBR : MyRaw → BoxRaw

        def rawCount : run MyRaw → Nat :=
          λ (b : MyRaw) →
            match b motive (λ _ → Nat)
              | nilB-raw => 0
              | consB-raw _ rest => suc (rawCount rest)

        def mkBox : run BoxRaw := mkBR (consB-raw 7 nilB-raw)

        def sampleRaw : run Nat :=
          match mkBox motive (λ _ → Nat)
            | mkBR b => rawCount b
        """,
      fn path ->
        assert {:ok, loaded} = Load.file(path)
        erased = loaded |> Prelude.for_emit() |> Muro.Grade.erase_book()
        assert {:ok, "1"} = Muro.Run.eval(path, "sampleRaw", [])
        pruned = QuotientRaw.prune(erased, funs: [])
        assert Enum.any?(pruned, &(Map.get(&1, :name) == "Bag-raw"))
      end
    )

    with_temp_muro(
      "live_raw_direct_all_backends",
      bag <>
        """
        def rawCount : run Bag-raw Nat → Nat :=
          λ (b : Bag-raw Nat) →
            match b motive (λ _ → Nat)
              | nilB-raw => 0
              | consB-raw _ rest => suc (rawCount rest)

        def sampleRaw : run Nat := rawCount (consB-raw 7 nilB-raw)
        def eqSample : evidence {sampleRaw ≡ 1 : Nat} := refl
        """,
      fn path ->
        assert {:ok, "1"} = Muro.Run.eval(path, "sampleRaw", [])
        res = run_all_backends(path, "live_raw_direct_all_backends")

        for bk <- [
              :elixir,
              :c,
              :rust,
              :rattle,
              :zig,
              :js,
              :python,
              :go,
              :lean,
              :haskell,
              :haskell_linear,
              :v,
              :bend
            ] do
          assert elem(res[bk], 0) == :ok, "expected #{bk} ok, got #{inspect(res[bk])}"
        end

        for bk <- [:c, :rust, :rattle, :zig, :js, :go, :lean, :haskell, :v, :bend] do
          text = flatten_output(res[bk])

          assert String.contains?(text, "Bag") and
                   (String.contains?(text, "raw") or String.contains?(text, "Raw")),
                 "expected #{bk} to emit Bag-raw"
        end

        for bk <- [:exunit, :pytest, :rust_test, :csharp_test, :fsharp_test] do
          assert {:ok, %{tests: 1, skips: []}} = res[bk]
        end
      end
    )

    with_temp_muro(
      "erased_tparam_idbox_and_type_index_keep",
      bag <>
        """
        data Box (-A : Type) : Type where
          mkBox : A → Box A

        data TIdx : Type → Type where
          mkT : TIdx (Bag-raw Nat)

        def idBox : run Box (Bag-raw Nat) → Box (Bag-raw Nat) :=
          λ (b : Box (Bag-raw Nat)) → b

        def useTIdx : run TIdx (Bag-raw Nat) → Nat :=
          λ (v : TIdx (Bag-raw Nat)) →
            match v motive (λ (A : Type) → λ (_ : TIdx A) → Nat)
              | mkT => 1
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        emitted = Prelude.for_emit(book)
        erased = Muro.Grade.erase_book(emitted)
        assert {:ok, hs} = Muro.Emit.Haskell.render(erased, path)
        assert hs =~ "Bagzdraw"
        assert {:ok, lean} = Muro.Emit.Lean.render(erased, path)
        assert lean =~ "«Bag-raw»"
        assert {:ok, bend} = Muro.Emit.Bend.render(emitted, path)
        assert bend =~ "Bagzdraw"
        assert {:ok, go_src} = Muro.Emit.Go.render(erased, path)
        assert go_src =~ "func IdBox(b Box[BagRaw[MuroNat]]) (Box[BagRaw[MuroNat]], error)"
        assert {:ok, v_src} = Muro.Emit.V.render(erased, path)
        assert v_src =~ "pub fn id_box(b Box[Bagzdraw[u64]]) Box[Bagzdraw[u64]]"
      end
    )

    with_temp_muro(
      "poly_run_erased_type_arg_raw_keep_in_bend",
      bag <>
        """
        def tag : run Π (-A : Type) → Nat := λ (-A : Type) → 42
        def tag0 : run Π (A : (0, ω) Type) → Nat := λ (A : (0, ω) Type) → 42
        def useRaw : run Nat := tag (Bag-raw Nat)
        def useProd : run Nat := tag0 (Bag-raw Nat × Nat)
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        emitted = Prelude.for_emit(book)
        assert {:ok, bend_src} = Muro.Emit.Bend.render(emitted, path)
        assert bend_src =~ "tag(Bagzdraw<Nat>)"
        assert bend_src =~ "Bagzdraw<Nat>"
        assert {:ok, "42"} = Muro.Run.eval(path, "useRaw", [])
        assert {:error, "evaluation failed: erased term"} = Muro.Run.eval(path, "useProd", [])
      end
    )

    with_temp_muro(
      "formB_transitive_live_vs_erased",
      two <>
        """
        quotient OuterLive : Type where
          mkOutL : Two-raw → OuterLive

        def fL : run OuterLive-raw → Nat :=
          λ (o : OuterLive-raw) → match o motive (λ _ → Nat) | mkOutL-raw _ => 1
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        erased = book |> Prelude.for_emit() |> Muro.Grade.erase_book()
        assert {:ok, hs} = Muro.Emit.Haskell.render(erased, path)
        assert hs =~ "OuterLivezdraw"
        assert hs =~ "Twozdraw"
      end
    )

    with_temp_muro(
      "formB_transitive_erased_inner_drop",
      two <>
        """
        quotient OuterErased : Type where
          mkOutE : Π (-x : Two-raw) → Nat → OuterErased

        def fE : run OuterErased-raw → Nat :=
          λ (o : OuterErased-raw) → match o motive (λ _ → Nat) | mkOutE-raw _ n => n
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        erased = book |> Prelude.for_emit() |> Muro.Grade.erase_book()
        assert {:ok, hs} = Muro.Emit.Haskell.render(erased, path)
        assert hs =~ "OuterErasedzdraw"
        refute hs =~ "Twozdraw"
      end
    )

    # 3. Protocols, repr, family, and non-payload name collisions.
    for {label, extra, expect_kept?} <- [
          {"repr_keep",
           """
           repr Two-raw := aTwo-raw => "a" | bTwo-raw => "b"
           def ok : run Nat := 1
           """, true},
          {"repr_string_and_atom_collision_drop",
           """
           data Flag : Type where
             onF : Flag
             offF : Flag
           repr Flag := onF => "Two-raw" | offF => "other"
           def ok : run Nat := 1
           """, false},
          {"session_keep",
           """
           session Ping := send Two-raw end
           def ok : run Nat := 1
           """, true},
          {"session_drop",
           """
           session Ping := send Nat end
           def ok : run Nat := 1
           """, false},
          {"choreography_keep",
           """
           choreography send-two
             roles a, b
             a -> b : msg Two-raw
           def ok : run Nat := 1
           """, true},
          {"choreography_label_role_choice_collision_drop",
           """
           choreography c_label
             roles aTwo-raw, b
             aTwo-raw -> b : Two-raw { aTwo-raw : Nat }
           def ok : run Nat := 1
           """, false},
          {"family_key_keep",
           """
           data Rep : Type where
             repOk : Rep
           session s-work := send Rep end
           session s-wait := recv Rep end
           conform p-work : s-work := put repOk done
           conform p-wait : s-wait := get (r : Rep) done
           meet slot : p-wait with p-work buffer 1
           family fam : slot per key of Two-raw
             aTwo-raw never held
             bTwo-raw held until aTwo-raw resolved
           def ok : run Nat := 1
           """, true},
          {"family_once_collision_drop",
           """
           data Step : Type where
             stepA : Step
           data Rep : Type where
             repOk : Rep
           session s-work := send Rep end
           session s-wait := recv Rep end
           conform p-work : s-work := put repOk done
           conform p-wait : s-wait := get (r : Rep) done
           meet slot : p-wait with p-work buffer 1
           family fam : slot per key of Step
             stepA never held
             aTwo-raw once, held until stepA resolved for every key
           def ok : run Nat := 1
           """, false}
        ] do
      with_temp_muro(label, two <> extra, fn path ->
        assert {:ok, book} = Load.file(path)
        erased = book |> Prelude.for_emit() |> Muro.Grade.erase_book()
        {:ok, funs} = Muro.IR.elaborate(erased, refuse_f32: true)
        pruned = QuotientRaw.prune(erased, funs: funs)
        kept? = Enum.any?(pruned, &(Map.get(&1, :name) == "Two-raw"))

        assert kept? == expect_kept?,
               "expected #{label} kept=#{expect_kept?}, got #{kept?}"

        assert {:ok, go_src} = Muro.Emit.Go.render(erased, path)
        assert go_src =~ "TwoRaw" == expect_kept?
      end)
    end

    # 4. Open `param : run` library with `rust-test` and cross-file imports.
    with_temp_dir("param_and_import_retention", fn dir ->
      param_lib = Path.join(dir, "lib_param.muro")
      supply_path = Path.join(dir, "use_supply.muro")

      File.write!(
        param_lib,
        two <>
          """
          data WrapTwo : Type where
            mkWT : Two-raw → WrapTwo

          def sampleWT : run WrapTwo := mkWT aTwo-raw
          def tagWT : run WrapTwo → Nat :=
            λ (w : WrapTwo) →
              match w motive (λ _ → Nat)
                | mkWT t => match t motive (λ _ → Nat) | aTwo-raw => 0 | bTwo-raw => 1
          param extTag : run WrapTwo → Nat
          param ax : evidence {extTag sampleWT ≡ 0 : Nat}
          def eq1 : evidence {extTag sampleWT ≡ 0 : Nat} := ax
          """
      )

      File.write!(
        supply_path,
        """
        import "lib_param.muro"

        def extTag : run WrapTwo → Nat := λ (w : WrapTwo) → tagWT w
        def ax : evidence {extTag sampleWT ≡ 0 : Nat} := refl
        """
      )

      assert {:ok, %{tests: 1, skips: [], source: rs_test}} = Muro.emit_rust_test(param_lib)
      assert rs_test =~ "extTag("
      assert rs_test =~ "aTwozdraw()"
      assert {:ok, %{tests: 1, skips: []}} = Muro.emit_exunit(param_lib, ParamRetTest)
      assert {:ok, %{tests: 1, skips: []}} = Muro.emit_pytest(param_lib)

      assert {:ok, supply_book} = Load.file(supply_path)
      erased = supply_book |> Prelude.for_emit() |> Muro.Grade.erase_book()
      assert {:ok, rs} = Muro.Emit.Rust.render(erased, "supply")
      assert rs =~ "Twozdraw"
      assert {:ok, hs} = Muro.Emit.Haskell.render(erased, supply_path)
      assert hs =~ "Twozdraw"
    end)
  end

  test "Words, Lexer, LSP Analyze, and Check Report integrate cleanly with quotient declarations" do
    by_word = Map.new(Words.entries(), &{&1["word"], &1})

    assert by_word["quotient"] == %{
             "word" => "quotient",
             "kind" => "declaration",
             "lexer" => true,
             "contexts" => ["declaration"]
           }

    assert "/" in Words.symbolic_operators()

    path = Path.expand("examples/quotient_algebra.muro")
    src = File.read!(path)

    tokens = Lexer.tokenize(src)
    refute Enum.any?(tokens, fn {kind, _, _} -> kind == :text end)

    reconstructed =
      tokens
      |> Enum.map(fn {_kind, s, e} -> binary_part(src, s, e - s) end)
      |> IO.iodata_to_binary()

    assert reconstructed == src

    # LSP analysis: symbols, hover, go-to-definition
    analysis = Analyze.analyze(path, src)
    assert analysis.diagnostics == []

    symbols = Analyze.document_symbols(analysis)
    sym_by_name = Map.new(symbols, &{&1["name"], &1})

    assert Map.has_key?(sym_by_name, "Mod2")
    assert Map.has_key?(sym_by_name, "BagH")
    assert Map.has_key?(sym_by_name, "CMon")
    refute Map.has_key?(sym_by_name, "BagH-raw")
    refute Map.has_key?(sym_by_name, "BagH--eval")
    refute Map.has_key?(sym_by_name, "Mod2--respSquare")

    bag_children = Enum.map(sym_by_name["BagH"]["children"], & &1["name"])
    assert bag_children == ["nilB", "consB", "swapB"]

    cmon_children = sym_by_name["CMon"]["children"]

    assert Enum.map(cmon_children, & &1["name"]) == [
             "zeroM",
             "ofNat",
             "addM",
             "addM-zeroL",
             "addM-comm",
             "addM-assoc"
           ]

    # Single-line `|`-prefixed clauses must not bleed onto the next line.
    cmon_by_name = Map.new(cmon_children, &{&1["name"], &1})

    for cname <- ["zeroM", "ofNat", "addM", "addM-zeroL", "addM-comm"] do
      r = cmon_by_name[cname]["range"]

      assert r["start"]["line"] == r["end"]["line"],
             "expected #{cname} symbol range #{inspect(r)} to stay on one line"
    end

    assoc_range = cmon_by_name["addM-assoc"]["range"]
    assert assoc_range["end"]["line"] == assoc_range["start"]["line"] + 1

    # Go-to-definition on Form A `Mod2-rec` highlights `Mod2` (not the `quotient` keyword).
    {mod2_rec_off, _} = :binary.match(src, "Mod2-rec Nat")
    mod2_rec_pos = Position.byte_to_lsp(src, mod2_rec_off, analysis.encoding)
    mod2_rec_def = Analyze.definition(analysis, mod2_rec_pos)
    assert mod2_rec_def["uri"] == analysis.uri

    {mod2_decl_off, _} = :binary.match(src, "\nquotient Mod2 :=")

    mod2_name_start =
      Position.byte_to_lsp(src, mod2_decl_off + byte_size("\nquotient "), analysis.encoding)

    mod2_name_end =
      Position.byte_to_lsp(src, mod2_decl_off + byte_size("\nquotient Mod2"), analysis.encoding)

    assert mod2_rec_def["range"] == %{"start" => mod2_name_start, "end" => mod2_name_end}
    rec_s = Position.lsp_to_byte(src, mod2_rec_def["range"]["start"], analysis.encoding)
    rec_e = Position.lsp_to_byte(src, mod2_rec_def["range"]["end"], analysis.encoding)
    assert binary_part(src, rec_s, rec_e - rec_s) == "Mod2"

    # Pipe-prefixed Form B children do not swallow the next clause's leading `|`.
    for child <- sym_by_name["CMon"]["children"] do
      cs = Position.lsp_to_byte(src, child["range"]["start"], analysis.encoding)
      ce = Position.lsp_to_byte(src, child["range"]["end"], analysis.encoding)
      refute String.ends_with?(binary_part(src, cs, ce - cs), "|")
    end

    # Hover on `consB` call inside `bagSize-beta` shows constructor signature + inline doc
    {cons_call_off, _} = :binary.match(src, "consB Nat 10")
    cons_pos = Position.byte_to_lsp(src, cons_call_off, analysis.encoding)
    hover = Analyze.hover(analysis, cons_pos)
    assert hover["contents"]["value"] =~ "def consB : evidence"
    assert hover["contents"]["value"] =~ "insert one element"

    def_loc = Analyze.definition(analysis, cons_pos)
    assert def_loc["uri"] == analysis.uri

    # Hover on `swapB` preserves user binder names `x`, `y`, `xs`.
    {swap_call_off, _} = :binary.match(src, "swapB B x y xs")
    swap_pos = Position.byte_to_lsp(src, swap_call_off + 1, analysis.encoding)
    swap_hover = Analyze.hover(analysis, swap_pos)
    assert swap_hover["contents"]["value"] =~ "(x : B)"
    assert swap_hover["contents"]["value"] =~ "(y : B)"
    assert swap_hover["contents"]["value"] =~ "(xs : BagH B)"

    # `muro check --json` report
    {:ok, survey} = Load.survey(path)
    report = Report.document([survey], Mix.Tasks.Muro.version())
    [file_doc] = report["files"]
    assert file_doc["status"] == "proved"
    assert file_doc["diagnostics"] == []

    defs_by_name = Map.new(file_doc["definitions"], &{&1["name"], &1})

    assert defs_by_name["Mod2"]["doc"] ==
             "Natural numbers modulo 2 via Form A set-quotient sugar."

    assert defs_by_name["batchSum-sample"]["equation"] == %{
             "fn" => "batchSum",
             "args" => [3, 4, 5],
             "is" => 12
           }

    assert Map.has_key?(defs_by_name, "Mod2-cls")
    assert Map.has_key?(defs_by_name, "Mod2-rec")
    assert Map.has_key?(defs_by_name, "BagH-rec")
    assert Map.has_key?(defs_by_name, "BagH-elimPath")
    refute Map.has_key?(defs_by_name, "BagH-raw")
    refute Map.has_key?(defs_by_name, "BagH-rel")
    refute Map.has_key?(defs_by_name, "BagH-cls")
    refute Map.has_key?(defs_by_name, "BagH-eq")
    refute Map.has_key?(defs_by_name, "BagH-ind")
    refute Map.has_key?(defs_by_name, "BagH-indPath")
    refute Map.has_key?(defs_by_name, "CMon--eval")

    # Explorer graph omits `quotient_internal` nodes while keeping public quotient nodes and edges.
    {:ok, qa_book} = Load.file(path)
    graph = Muro.Explore.graph(qa_book)
    graph_names = MapSet.new(graph.nodes, & &1.name)
    assert MapSet.member?(graph_names, "Mod2")
    assert MapSet.member?(graph_names, "BagH")
    assert MapSet.member?(graph_names, "CMon")
    assert MapSet.member?(graph_names, "CMon-rec")
    refute Enum.any?(graph_names, &(String.contains?(&1, "--") or String.ends_with?(&1, "-raw")))
  end

  test "every emitted backend and Muro.Run.eval handle higher-kinded cyclic specs, (0, ω) proofs, and deep closed specs without crashes or dropped carriers" do
    two = """
    quotient Two : Type where
      aTwo : Two
      bTwo : Two
      abEq : {aTwo ≡ bTwo : Two}
    """

    plain_two = """
    data Two-raw : Type where
      aTwo-raw : Two-raw
      bTwo-raw : Two-raw
    """

    # 1. Higher-kinded cyclic `spec` families (Review #5 Bug #1: HKDrop1, HKDrop2, HKErased).
    hk_repros = [
      {"hk_drop1",
       """
       def HKDrop1 : spec Nat → (Type → Type) → Type :=
         λ (n : Nat) → λ (F : Type → Type) →
           match n motive (λ _ → Type)
             | 0 => F Two-raw
             | suc k => HKDrop1 k (λ (A : Type) → A)

       def idHK1 : run Π (n : Nat) → HKDrop1 n (λ (_ : Type) → Nat) → Nat :=
         λ (n : Nat) → λ (_ : HKDrop1 n (λ (_ : Type) → Nat)) → 0

       def eq1 : evidence {idHK1 1 aTwo-raw ≡ 0 : Nat} := refl
       """, false},
      {"hk_drop2",
       """
       def HKDrop2 : spec Nat → (Type → Type → Type) → Type :=
         λ (n : Nat) → λ (F : Type → Type → Type) →
           match n motive (λ _ → Type)
             | 0 => F Nat Two-raw
             | suc k => HKDrop2 k (λ (_ : Type) → λ (B : Type) → B)

       def idHK2 : run Π (n : Nat) → HKDrop2 n (λ (A : Type) → λ (_ : Type) → A) → Nat :=
         λ (n : Nat) → λ (_ : HKDrop2 n (λ (A : Type) → λ (_ : Type) → A)) → 0

       def eq1 : evidence {idHK2 1 aTwo-raw ≡ 0 : Nat} := refl
       """, false},
      {"hk_erased",
       """
       def HKErased : spec Nat → (Type → Type) → Type :=
         λ (n : Nat) → λ (F : Type → Type) →
           match n motive (λ _ → Type)
             | 0 => F Two-raw
             | suc k => HKErased k (λ (A : Type) → A)

       def f : run Π (n : Nat) → Π (h : (0, ω) (HKErased n (λ (_ : Type) → {0 ≡ 0 : Nat}))) → Nat :=
         λ (n : Nat) → λ (h : (0, ω) (HKErased n (λ (_ : Type) → {0 ≡ 0 : Nat}))) → 1

       def eq1 : evidence {f 1 aTwo-raw ≡ 1 : Nat} := refl
       """, true}
    ]

    for {label, body, bend_ok?} <- hk_repros do
      with_temp_muro(label, two <> body, fn q_path ->
        with_temp_muro(label <> "_plain", plain_two <> body, fn p_path ->
          q_res = run_all_backends(q_path, label)
          p_res = run_all_backends(p_path, label <> "_plain")

          # Rust, C, Rattle, Zig, JS, Go, V must retain Two-raw and emit it cleanly.
          for bk <- [:c, :rust, :rattle, :zig, :js, :go, :v] do
            assert match?({:ok, _}, q_res[bk]) or match?({:ok, _, _}, q_res[bk]),
                   "expected #{label} #{bk} to succeed, got: #{inspect(q_res[bk])}"

            assert mentions_two_raw?(flatten_output(q_res[bk])),
                   "expected #{label} #{bk} to declare Two-raw"
          end

          # Test-suite backends must match plain `data`: 1 test, 0 skips!
          for bk <- [:exunit, :pytest, :rust_test, :csharp_test, :fsharp_test] do
            assert {:ok, %{tests: 1, skips: []}} = q_res[bk],
                   "expected #{label} #{bk} to emit 1 test with 0 skips, got: #{inspect(q_res[bk])}"

            assert {:ok, %{tests: 1, skips: []}} = p_res[bk]
          end

          # Elixir, Python, Asm, Wgsl, Otp, Node, Mbi succeed cleanly; Bend drops Two-raw
          # on `hk_erased` because Bend erases `(0, ω)` binders.
          for bk <- [:elixir, :python, :asm, :wgsl, :otp, :node, :mbi] do
            assert elem(q_res[bk], 0) == :ok,
                   "expected #{label} #{bk} to succeed, got: #{inspect(q_res[bk])}"
          end

          if bend_ok? do
            assert {:ok, bend_src} = q_res[:bend]
            refute bend_src =~ "Twozdraw"
          end

          # Backends outside the opaque fragment match plain `data` (status parity, zero crashes).
          for bk <- [:lean, :haskell, :haskell_linear, :cobol, :verilog] do
            assert elem(q_res[bk], 0) == elem(p_res[bk], 0),
                   "expected #{label} #{bk} status to match plain data"
          end
        end)
      end)
    end

    # 2. `(0, ω)` proof arguments matching on `Q-raw` (Review #5 Bug #2: all 5 repros).
    #    Elixir and `Muro.Run.eval` MUST succeed (returning "5", zero KeyError), Bend erases
    #    `(0, ω)` and drops `Two-raw`, and every other backend matches plain `data` status.
    g0_repros = [
      {"g0_bare_id_match_raw",
       """
       def f : run Π (h : (0, ω) {0 ≡ 0 : Nat}) → Nat :=
         λ (h : (0, ω) {0 ≡ 0 : Nat}) → 5

       def g : run Nat :=
         f (match aTwo-raw motive (λ _ → {0 ≡ 0 : Nat}) | aTwo-raw => refl | bTwo-raw => refl)
       """},
      {"g0_pi_id_match_raw",
       """
       def f : run Π (h : (0, ω) (Nat → {0 ≡ 0 : Nat})) → Nat :=
         λ (h : (0, ω) (Nat → {0 ≡ 0 : Nat})) → 5

       def g : run Nat :=
         f (λ (_ : Nat) → match aTwo-raw motive (λ _ → {0 ≡ 0 : Nat}) | aTwo-raw => refl | bTwo-raw => refl)
       """},
      {"g0_prod_id_match_raw",
       """
       def f : run Π (h : (0, ω) ({0 ≡ 0 : Nat} × {0 ≡ 0 : Nat})) → Nat :=
         λ (h : (0, ω) ({0 ≡ 0 : Nat} × {0 ≡ 0 : Nat})) → 5

       def g : run Nat :=
         f (match aTwo-raw motive (λ _ → {0 ≡ 0 : Nat}) | aTwo-raw => refl | bTwo-raw => refl, refl)
       """},
      {"g0_mixed_pair_match_raw",
       """
       def f : run Π (h : (0, ω) (Nat × {0 ≡ 0 : Nat})) → Nat :=
         λ (h : (0, ω) (Nat × {0 ≡ 0 : Nat})) → 5

       def g : run Nat :=
         f (0, match aTwo-raw motive (λ _ → {0 ≡ 0 : Nat}) | aTwo-raw => refl | bTwo-raw => refl)
       """},
      {"g0_inline_beta_match_raw",
       """
       def g : run Nat :=
         (λ (h : (0, ω) {0 ≡ 0 : Nat}) → 5)
           (match aTwo-raw motive (λ _ → {0 ≡ 0 : Nat}) | aTwo-raw => refl | bTwo-raw => refl)
       """}
    ]

    for {label, body} <- g0_repros do
      with_temp_muro(label, two <> body, fn q_path ->
        with_temp_muro(label <> "_plain", plain_two <> body, fn p_path ->
          assert {:ok, "5"} = Muro.Run.eval(q_path, "g", [])
          assert {:ok, "5"} = Muro.Run.eval(p_path, "g", [])

          q_res = run_all_backends(q_path, label)
          p_res = run_all_backends(p_path, label <> "_plain")

          assert {:ok, _} = q_res[:elixir]
          assert {:ok, bend_src} = q_res[:bend]
          refute bend_src =~ "Twozdraw"

          # Every single emitted backend must match plain `data`'s status (zero crashes).
          for {bk, res} <- q_res do
            assert elem(res, 0) == elem(p_res[bk], 0),
                   "expected #{label} #{bk} status #{inspect(elem(res, 0))} to match plain data #{inspect(elem(p_res[bk], 0))}"
          end
        end)
      end)
    end

    # 3. Closed deep cyclic spec (`Rec10 10 0`, depth > 8) reduces via `Check.reduce` and
    #    drops `Two-raw`; cyclic proof-only spec with live type param (`AllEqOn n Two-raw`)
    #    under `(0, ω)` drops `Two-raw` in Bend and succeeds safely across all backends.
    with_temp_muro(
      "rec10_closed_depth_drop",
      two <>
        """
        def Rec10 : spec Nat → Nat → Type :=
          λ (n : Nat) → λ (m : Nat) →
            match n motive (λ _ → Type)
              | 0 => Nat
              | suc k =>
                  match m motive (λ _ → Type)
                    | 0 => Rec10 k 0
                    | suc _ => Two-raw

        def f : run Rec10 10 0 → Nat := λ (_ : Rec10 10 0) → 7
        def g : run Nat := f 0
        """,
      fn path ->
        assert {:ok, "7"} = Muro.Run.eval(path, "g", [])
        res = run_all_backends(path, "rec10_closed_depth_drop")

        for bk <- [
              :elixir,
              :c,
              :rust,
              :rattle,
              :zig,
              :js,
              :python,
              :go,
              :v,
              :asm,
              :wgsl,
              :otp,
              :node
            ] do
          assert elem(res[bk], 0) == :ok, "expected #{bk} ok on Rec10, got #{inspect(res[bk])}"

          refute mentions_two_raw?(flatten_output(res[bk])),
                 "unexpected Two-raw in #{bk} on Rec10"
        end
      end
    )

    with_temp_muro(
      "all_eq_on_grade0_bend_drop",
      two <>
        """
        def AllEqOn : spec Nat → Type → Type :=
          λ (n : Nat) → λ (A : Type) →
            match n motive (λ _ → Type)
              | 0 => {0 ≡ 0 : Nat}
              | suc k => AllEqOn k A

        def f : run Π (n : Nat) → Π (h : (0, ω) (AllEqOn n Two-raw)) → Nat :=
          λ (n : Nat) → λ (h : (0, ω) (AllEqOn n Two-raw)) → 1
        """,
      fn path ->
        res = run_all_backends(path, "all_eq_on_grade0_bend_drop")
        assert {:ok, bend_src} = res[:bend]
        refute bend_src =~ "Twozdraw"
        assert {:ok, _} = res[:elixir]
      end
    )
  end

  test "QuotientRaw terminates on wrapped, mutual, and non-shrinking cyclic specs and raises on unhandled protocol/repr AST forms" do
    two = """
    quotient Two : Type where
      aTwo : Two
      bTwo : Two
      abEq : {aTwo ≡ bTwo : Two}
    """

    # Closed mutual cycle drops Two-raw; open mutual / flag-flipping cycles retain Two-raw
    # and terminate quickly.
    with_temp_muro(
      "mutual_closed_and_open",
      two <>
        """
        def EvenTy : spec Nat → Type :=
          λ (n : Nat) →
            match n motive (λ _ → Type)
              | 0 => Nat
              | suc k => (λ (A : Type) → A) (OddTy k)

        def OddTy : spec Nat → Type :=
          λ (n : Nat) →
            match n motive (λ _ → Type)
              | 0 => Two-raw
              | suc k => (λ (A : Type) → A) (EvenTy k)

        def idEven2 : run EvenTy 2 → Nat := λ (_ : EvenTy 2) → 0
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        erased = book |> Prelude.for_emit() |> Muro.Grade.erase_book()
        pruned = prune_with_timeout(erased)
        refute Enum.any?(pruned, &(Map.get(&1, :name) == "Two-raw"))
        assert {:ok, rs} = Muro.Emit.Rust.render(erased, "mutual_closed")
        refute rs =~ "Twozdraw"
      end
    )

    with_temp_muro(
      "mutual_open_keep",
      two <>
        """
        def EvenTy : spec Nat → Type :=
          λ (n : Nat) →
            match n motive (λ _ → Type)
              | 0 => Nat
              | suc k => (λ (A : Type) → A) (OddTy k)

        def OddTy : spec Nat → Type :=
          λ (n : Nat) →
            match n motive (λ _ → Type)
              | 0 => Two-raw
              | suc k => (λ (A : Type) → A) (EvenTy k)

        def idEven : run Π (n : Nat) → EvenTy n → Nat := λ (n : Nat) → λ (_ : EvenTy n) → 0
        def eq1 : evidence {idEven 1 aTwo-raw ≡ 0 : Nat} := refl
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        erased = book |> Prelude.for_emit() |> Muro.Grade.erase_book()
        pruned = prune_with_timeout(erased)
        assert Enum.any?(pruned, &(Map.get(&1, :name) == "Two-raw"))
        assert {:ok, %{tests: 1, skips: []}} = Muro.emit_rust_test(path)
      end
    )

    # Non-shrinking synthetic cyclic specs must still terminate immediately.
    with_temp_muro("nonshrinking_cycles", two <> "def ok : run Nat := 0\n", fn path ->
      assert {:ok, base} = Load.file(path)
      file = hd(base).file

      nonshrinking =
        base ++
          [
            %{
              file: file,
              name: "InfGrow",
              mode: :spec,
              type: {:pi, :affine, :nat, "n", :typ},
              body:
                {:lam, :affine, :nat, "n",
                 {:prod, :nat, {:app, {:var, "InfGrow"}, {:su, {:var, "n"}}}}}
            },
            %{
              file: file,
              name: "MutA",
              mode: :spec,
              type: {:pi, :affine, :nat, "n", :typ},
              body:
                {:lam, :affine, :nat, "n",
                 {:prod, :nat, {:app, {:var, "MutB"}, {:su, {:var, "n"}}}}}
            },
            %{
              file: file,
              name: "MutB",
              mode: :spec,
              type: {:pi, :affine, :nat, "n", :typ},
              body:
                {:lam, :affine, :nat, "n",
                 {:prod, {:var, "Two-raw"}, {:app, {:var, "MutA"}, {:su, {:var, "n"}}}}}
            },
            %{
              file: file,
              name: "useInf",
              mode: :run,
              type: {:pi, :affine, {:app, {:var, "InfGrow"}, :ze}, "_", :nat},
              body: {:lam, :affine, {:app, {:var, "InfGrow"}, :ze}, "_", :ze}
            }
          ]

      pruned_drop = prune_with_timeout(nonshrinking)
      refute Enum.any?(pruned_drop, &(Map.get(&1, :name) == "Two-raw"))

      with_mut =
        nonshrinking ++
          [
            %{
              file: file,
              name: "useMut",
              mode: :run,
              type: {:pi, :affine, {:app, {:var, "MutA"}, :ze}, "_", :nat},
              body: {:lam, :affine, {:app, {:var, "MutA"}, :ze}, "_", :ze}
            }
          ]

      pruned_keep = prune_with_timeout(with_mut)
      assert Enum.any?(pruned_keep, &(Map.get(&1, :name) == "Two-raw"))

      # Exhaustiveness on `QuotientRaw`: unrecognized declaration/protocol/repr forms raise.
      assert_raise ArgumentError, ~r/unhandled declaration kind/, fn ->
        QuotientRaw.prune(base ++ [%{kind: :future_decl, name: "x"}], funs: [])
      end

      assert_raise ArgumentError, ~r/unhandled repr shape/, fn ->
        QuotientRaw.prune(base ++ [%{kind: :repr, name: "Nat", body: {:future_shape}}], funs: [])
      end

      assert_raise ArgumentError, ~r/unhandled session protocol/, fn ->
        QuotientRaw.prune(
          base ++ [%{kind: :session, name: "s", params: [], proto: {:future_proto}}],
          funs: []
        )
      end

      assert_raise ArgumentError, ~r/unhandled choreography node/, fn ->
        QuotientRaw.prune(
          base ++ [%{kind: :choreography, name: "c", body: {:future_choreo}}],
          funs: []
        )
      end

      assert_raise ArgumentError, ~r/unhandled talk node/, fn ->
        QuotientRaw.prune(base ++ [%{kind: :talk, name: "t", body: {:future_talk}}], funs: [])
      end

      assert_raise ArgumentError, ~r/unhandled process node/, fn ->
        QuotientRaw.prune(
          base ++ [%{kind: :conform, name: "p", session: "s", proc: {:future_proc}}],
          funs: []
        )
      end

      assert_raise ArgumentError, ~r/unhandled payload type/, fn ->
        QuotientRaw.prune(
          base ++ [%{kind: :session, name: "s", params: [], proto: {:send, {:future_pay}, :end}}],
          funs: []
        )
      end
    end)
  end

  defp prune_with_timeout(book, timeout_ms \\ 5_000) do
    task = Task.async(fn -> QuotientRaw.prune(book, funs: []) end)

    case Task.yield(task, timeout_ms) || Task.shutdown(task, :brutal_kill) do
      {:ok, result} -> result
      nil -> flunk("Muro.Emit.QuotientRaw.prune/2 timed out after #{timeout_ms}ms")
    end
  end

  test "every emitted backend handles an unused Form B quotient identically to a plain file, both same-file and cross-file" do
    quot_decl = """
    quotient Foo : Type where
      aFoo : Foo
      bFoo : Foo
      abEq : {aFoo ≡ bFoo : Foo}
    """

    app_body = """
    def Foo_raw : run Nat := 0
    def eq_foo_raw : evidence {Foo_raw ≡ 0 : Nat} := refl
    """

    verilog_body = """
    def idByte : run U8 → U8 := λ (x : U8) → x
    """

    with_temp_dir("unused_form_b_all_backends", fn dir ->
      base_q = Path.join(dir, "base_q.muro")
      plain_same = Path.join(dir, "plain_same.muro")
      same_file = Path.join(dir, "same_file.muro")
      cross_file = Path.join(dir, "cross_file.muro")
      v_plain = Path.join(dir, "v_plain.muro")
      v_same = Path.join(dir, "v_same.muro")
      v_cross = Path.join(dir, "v_cross.muro")

      File.write!(base_q, quot_decl)
      File.write!(plain_same, app_body)
      File.write!(same_file, quot_decl <> "\n" <> app_body)
      File.write!(cross_file, ~s(import "base_q.muro"\n\n) <> app_body)
      File.write!(v_plain, verilog_body)
      File.write!(v_same, quot_decl <> "\n" <> verilog_body)
      File.write!(v_cross, ~s(import "base_q.muro"\n\n) <> verilog_body)

      baseline = run_every_emitted_backend(plain_same, "plain_same")
      same_res = run_every_emitted_backend(same_file, "same_file")
      cross_res = run_every_emitted_backend(cross_file, "cross_file")

      assert {:ok, "0"} = Muro.Run.eval(same_file, "Foo_raw", [])
      assert {:ok, "0"} = Muro.Run.eval(cross_file, "Foo_raw", [])

      must_succeed = [
        :elixir,
        :c,
        :rust,
        :rattle,
        :zig,
        :js,
        :python,
        :go,
        :lean,
        :haskell,
        :haskell_linear,
        :v,
        :bend,
        :cobol,
        :asm,
        :asm_skip,
        :wgsl,
        :otp,
        :node,
        :mbi,
        :family_json,
        :mermaid,
        :exunit,
        :pytest,
        :rust_test,
        :csharp_test,
        :fsharp_test
      ]

      for {variant, results} <- [{"same-file", same_res}, {"cross-file", cross_res}] do
        for {bk, res} <- results do
          assert elem(res, 0) == elem(baseline[bk], 0),
                 "#{variant} #{bk} status #{inspect(res)} differed from baseline #{inspect(baseline[bk])}"
        end

        for bk <- must_succeed do
          assert elem(results[bk], 0) == :ok,
                 "expected #{variant} #{bk} to succeed, got #{inspect(results[bk])}"

          out = flatten_output(results[bk])

          refute out =~ "Foo-raw" or out =~ "Foozdraw" or out =~ "aFoo",
                 "unexpected unused quotient carrier in #{variant} #{bk} output"
        end

        for bk <- [:exunit, :pytest, :rust_test, :csharp_test, :fsharp_test] do
          assert {:ok, %{tests: 1, skips: []}} = results[bk]
        end
      end

      # Verilog succeeds on combinational word runs alongside unused Form B quotients.
      for path <- [v_plain, v_same, v_cross] do
        {:ok, book} = Load.file(path)
        erased = book |> Prelude.for_emit() |> Muro.Grade.erase_book()
        assert {:ok, vlog} = Muro.Emit.Verilog.render(erased, "id_byte", entry: path)
        assert vlog =~ "module idByte"
        refute vlog =~ "Foo"
      end
    end)
  end

  test "F32Refuse ignores internal quotient_raw data carriers while preserving genuine carriers and refusals" do
    quot_decl = """
    quotient Two : Type where
      aTwo : Two
      bTwo : Two
      abEq : {aTwo ≡ bTwo : Two}
    """

    f32_only = """
    def badF : run Π (+x : F32) → F32 := λ (+x : F32) → fadd x x
    """

    carried_body = """
    data Box : Type where
      box : Nat → Box

    def badF : run Π (+x : F32) → F32 := λ (+x : F32) → fadd x x
    """

    refusing_backends = [
      {:rattle, "c:machine in badF (fadd)", fn b, _p -> Muro.Emit.Rattle.render(b, "f") end},
      {:zig, "c:machine in badF (fadd)", fn b, _p -> Muro.Emit.Zig.render(b, "f") end},
      {:js, "c:machine in badF (fadd)", fn b, p -> Muro.Emit.JS.render(b, "f", path: p) end},
      {:go, "go: machine in badF (fadd)", fn b, p -> Muro.Emit.Go.render(b, p) end},
      {:lean, "lean: machine in badF (fadd)", fn b, p -> Muro.Emit.Lean.render(b, p) end},
      {:haskell, "haskell: machine in badF (fadd)",
       fn b, p -> Muro.Emit.Haskell.render(b, p) end},
      {:v, "v: machine in badF (fadd)", fn b, p -> Muro.Emit.V.render(b, p) end},
      {:cobol, "cobol: machine in badF (fadd)", fn b, p -> Muro.Emit.Cobol.render(b, p) end}
    ]

    with_temp_dir("f32_refuse_quotient_raw", fn dir ->
      plain_p = Path.join(dir, "plain.muro")
      same_p = Path.join(dir, "same.muro")
      base_p = Path.join(dir, "base.muro")
      cross_p = Path.join(dir, "cross.muro")
      carried_p = Path.join(dir, "carried.muro")

      File.write!(plain_p, f32_only)
      File.write!(same_p, quot_decl <> "\n" <> f32_only)
      File.write!(base_p, quot_decl)
      File.write!(cross_p, ~s(import "base.muro"\n\n) <> f32_only)
      File.write!(carried_p, quot_decl <> "\n" <> carried_body)

      for path <- [plain_p, same_p, cross_p] do
        {:ok, book} = Load.file(path)
        erased = book |> Prelude.for_emit() |> Muro.Grade.erase_book()

        refute Muro.Emit.F32Refuse.carry?(erased)
        refute Muro.Emit.F32Refuse.any_carried?(erased)
        assert {:error, "c:machine in badF (fadd)"} = Muro.Emit.F32Refuse.prepare(erased, :nif)

        for {bk, expected, emit_fn} <- refusing_backends do
          assert {:error, ^expected} = emit_fn.(erased, path),
                 "expected #{bk} on #{Path.basename(path)} to refuse with #{inspect(expected)}"
        end

        # C, Rust, and Cortex-M4F emit scalar badF while still pruning unused Two-raw;
        # Cortex-M0 refuses scalar F32 cleanly (no FPU).
        assert {:ok, {h, _c}} = Muro.Emit.C.render(erased, "f", path: path)
        assert h =~ "float badF(float x);"
        refute h =~ "Twozdraw"
        assert {:ok, rs} = Muro.Emit.Rust.render(erased, "f")
        assert rs =~ "pub fn badF(x: f32) -> f32"
        refute rs =~ "Twozdraw"
        assert {:ok, asm_m4f} = Muro.Emit.Asm.render(erased, "f", cpu: :cortex_m4f)
        assert asm_m4f =~ ".global badF"
        assert {:error, "asm:scope: run badF:" <> _} = Muro.Emit.Asm.render(erased, "f")
      end

      # Genuine user `data` still carries `badF` on refusing backends even when a Form B quotient
      # is also declared, while C and Rust emit `badF` and still prune unused `Two-raw`.
      {:ok, carried_book} = Load.file(carried_p)
      carried_erased = carried_book |> Prelude.for_emit() |> Muro.Grade.erase_book()
      assert Muro.Emit.F32Refuse.carry?(carried_erased)
      assert {:ok, rt} = Muro.Emit.Rattle.render(carried_erased, "carried")
      assert rt =~ "// c:machine in badF (fadd)"
      assert rt =~ "Box"
      refute rt =~ "Twozdraw"
      assert {:ok, rs} = Muro.Emit.Rust.render(carried_erased, "carried")
      assert rs =~ "pub fn badF(x: f32) -> f32"
      assert rs =~ "Box"
      refute rs =~ "Twozdraw"
    end)
  end

  test "JS clash detection runs after QuotientRaw pruning while preserving genuine clashes" do
    quot_decl = """
    quotient Foo : Type where
      aFoo : Foo
      bFoo : Foo
      abEq : {aFoo ≡ bFoo : Foo}
    """

    with_temp_dir("js_clash_quotient_raw", fn dir ->
      base_p = Path.join(dir, "base.muro")
      cross_p = Path.join(dir, "cross.muro")
      same_p = Path.join(dir, "same.muro")
      used_clash_p = Path.join(dir, "used_clash.muro")

      File.write!(base_p, quot_decl)
      File.write!(cross_p, ~s(import "base.muro"\ndef Foo_raw : run Nat := 0\n))
      File.write!(same_p, quot_decl <> "\ndef Foo_raw : run Nat := 0\n")

      File.write!(
        used_clash_p,
        quot_decl <>
          """
          def useFoo : run Foo-raw := aFoo-raw
          def Foo_raw : run Nat := 0
          """
      )

      for path <- [cross_p, same_p] do
        {:ok, book} = Load.file(path)
        erased = book |> Prelude.for_emit() |> Muro.Grade.erase_book()
        assert {:ok, mjs, dts} = Muro.Emit.JS.render(erased, "app", path: path)
        assert mjs =~ "export function Foo_raw"
        assert dts =~ "Foo_raw"
        refute mjs =~ "Foo-raw"
        refute dts =~ "Foo-raw"
        assert {:ok, _outline} = Muro.Emit.JS.outline(erased, "app")
      end

      # When `Foo-raw` is genuinely retained by a live run, JS still reports the identifier clash.
      {:ok, clash_book} = Load.file(used_clash_p)
      clash_erased = clash_book |> Prelude.for_emit() |> Muro.Grade.erase_book()
      assert {:error, msg} = Muro.Emit.JS.render(clash_erased, "used_clash", path: used_clash_p)
      assert msg =~ "Foo-raw and Foo_raw spell one JavaScript identifier"
    end)
  end

  test "regression tests for Rust/Rattle glossaries, C#/F# test glossaries, C Opt hyphenated data, Asm skip, and case scrutinee visibility" do
    # 1. Rattle.glossary/1 applies F32Refuse.prepare/2 so carried F32 runs mentioning `Two-raw`
    #    do not leave `Two-raw` in glossary types or constructors, while Rust emits scalar F32 runs
    #    so Rust.glossary/1 and Rust.render/2 stay aligned and both keep `Two-raw` for `f32UseRaw`.
    with_temp_muro(
      "glossary_carried_f32",
      """
      quotient Two : Type where
        aTwo : Two
        bTwo : Two
        abEq : {aTwo ≡ bTwo : Two}

      data Box : Type where
        box : Nat → Box

      def f32UseRaw : run Π (+x : F32) → Two-raw → F32 :=
        λ (+x : F32) → λ (_ : Two-raw) → fadd x x

      def mkBox : run Nat → Box := λ (n : Nat) → box n
      """,
      fn path ->
        {:ok, book} = Load.file(path)
        emitted = Prelude.for_emit(book)
        erased = Muro.Grade.erase_book(emitted)

        rs_gloss = Muro.Emit.Rust.glossary(erased)
        rt_gloss = Muro.Emit.Rattle.glossary(erased)

        assert Map.has_key?(rs_gloss.types, "Two-raw")
        assert Map.has_key?(rs_gloss.ctor_fns, {"Two-raw", "aTwo-raw"})
        assert Map.has_key?(rs_gloss.types, "Box")

        refute Map.has_key?(rt_gloss.types, "Two-raw")
        refute Map.has_key?(rt_gloss.ctor_fns, {"Two-raw", "aTwo-raw"})
        assert Map.has_key?(rt_gloss.types, "Box")

        assert {:ok, rs} = Muro.Emit.Rust.render(erased, "glossary_carried_f32")
        assert {:ok, rt} = Muro.Emit.Rattle.render(erased, "glossary_carried_f32")
        assert rs =~ "pub fn f32UseRaw("
        assert rs =~ "Twozdraw"
        refute rt =~ "Twozdraw"
      end
    )

    # 2. CSharpTest.glossary/1 and FSharpTest.glossary/1 prune unused quotient_raw carriers so
    #    `aFoo-raw` does not claim `aFoo_raw` and rename user constructors to `aFoo_raw_2`.
    with_temp_muro(
      "dotnet_unused_quot_clash",
      """
      quotient Foo : Type where
        aFoo : Foo
        bFoo : Foo
        abEq : {aFoo ≡ bFoo : Foo}

      data Bar : Type where
        aFoo_raw : Bar

      def mkBar : run Bar := aFoo_raw
      def eqBar : evidence {mkBar ≡ aFoo_raw : Bar} := refl
      """,
      fn path ->
        assert {:ok, %{source: cs, tests: 1, skips: []}} = Muro.emit_csharp_test(path)
        assert cs =~ "aFoo_raw"
        refute cs =~ "aFoo_raw_2"

        assert {:ok, %{source: fs, tests: 1, skips: []}} = Muro.emit_fsharp_test(path)
        assert fs =~ "aFoo_raw"
        refute fs =~ "aFoo_raw_2"
      end
    )

    # 3. C backend handles `Opt` of hyphenated data payloads (both enum and boxed Form B carriers).
    with_temp_muro(
      "c_opt_hyphenated_data",
      """
      quotient Two : Type where
        aTwo : Two
        bTwo : Two
        abEq : {aTwo ≡ bTwo : Two}

      quotient Wrap : Type where
        mkWrap : Nat → Wrap
        wrapEq : Π (x : Nat) → {mkWrap x ≡ mkWrap x : Wrap}

      def mkOptEnum : run Opt Two-raw := wsome aTwo-raw
      def mkOptBox : run Opt Wrap-raw := wsome (mkWrap-raw 3)
      """,
      fn path ->
        {:ok, book} = Load.file(path)
        erased = book |> Prelude.for_emit() |> Muro.Grade.erase_book()
        assert {:ok, {header, source}} = Muro.Emit.C.render(erased, "c_opt_hyphenated_data")
        assert header =~ "typedef struct muro__opt_d_Twozdraw muro__opt_d_Twozdraw;"
        assert header =~ "struct muro__opt_d_Twozdraw { uint8_t tag; Twozdraw val; };"
        refute header =~ "MURO__OPT_D_TWO"
        refute header =~ "muro__opt_d_Two-raw"
        assert header =~ "typedef struct muro__opt_d_Wrapzdraw muro__opt_d_Wrapzdraw;"
        assert header =~ "struct muro__opt_d_Wrapzdraw { uint8_t tag; Wrapzdraw *val; };"
        refute header =~ "MURO__OPT_D_WRAP"
        refute header =~ "muro__opt_d_Wrap-raw"
        assert source =~ "muro__opt_d_Twozdraw mkOptEnum("
        assert source =~ "muro__opt_d_Wrapzdraw mkOptBox("
      end
    )

    # 4. Asm `skip_unsupported: true` propagates pruned book from `decide/3` to `compile_kept`.
    with_temp_muro(
      "asm_skip_unused_quot",
      """
      quotient Two : Type where
        aTwo : Two
        bTwo : Two
        abEq : {aTwo ≡ bTwo : Two}

      def good : run Nat → Nat := λ (n : Nat) → suc n
      def badStr : run String := "hello"
      """,
      fn path ->
        {:ok, book} = Load.file(path)
        erased = book |> Prelude.for_emit() |> Muro.Grade.erase_book()
        assert {:ok, asm_src} = Muro.Emit.Asm.render(erased, "asm_skip", skip_unsupported: true)
        assert asm_src =~ "good"
        refute asm_src =~ "Two"

        assert {:ok, {[], []}} =
                 Muro.Emit.Asm.session_layout(erased, "asm_skip", skip_unsupported: true)
      end
    )

    # 5. `Muro.Ast.Visibility.check_case_scrut` checks unbound scrutinee atoms (`:name`,
    #    1-arg `:run`, multi-arg `:run`) against hidden cross-file quotient internals while
    #    allowing local binder shadowing.
    with_temp_dir("visibility_case_scrut", fn dir ->
      base_p = Path.join(dir, "base.muro")

      File.write!(
        base_p,
        """
        quotient Two : Type where
          aTwo : Two
          bTwo : Two
          abEq : {aTwo ≡ bTwo : Two}
        """
      )

      scrut_probes = [
        {"case_name",
         """
         import "base.muro"
         data Flag : Type where
           f0 : Flag
           f1 : Flag

         session S := send (x : Flag) (case aTwo-raw | f0 => end | f1 => end)
         """},
        {"case_run_one",
         """
         import "base.muro"
         data Flag : Type where
           f0 : Flag
           f1 : Flag

         def idFlag : run Flag → Flag := λ (x : Flag) → x
         session S := send (x : Flag) (case (idFlag aTwo-raw) | f0 => end | f1 => end)
         """},
        {"case_run_multi_extra",
         """
         import "base.muro"
         data Flag : Type where
           f0 : Flag
           f1 : Flag

         def pickFlag : run Flag → Flag → Flag := λ (a : Flag) → λ (_ : Flag) → a
         session S := send (x : Flag) (case (pickFlag aTwo-raw x) | f0 => end | f1 => end)
         """},
        {"case_run_multi_last",
         """
         import "base.muro"
         data Flag : Type where
           f0 : Flag
           f1 : Flag

         def pickFlag : run Flag → Flag → Flag := λ (a : Flag) → λ (_ : Flag) → a
         session S := send (x : Flag) (case (pickFlag x aTwo-raw) | f0 => end | f1 => end)
         """}
      ]

      for {label, src} <- scrut_probes do
        p = Path.join(dir, "#{label}.muro")
        File.write!(p, src)
        assert {:error, msg} = Load.file(p), "expected #{label} to be refused"

        assert msg =~ "aTwo-raw is internal to the file that declares its quotient",
               "expected central visibility error for #{label}, got: #{inspect(msg)}"
      end

      # Local binder shadowing `aTwo-raw` in a session `case` scrutinee remains allowed.
      shadow_p = Path.join(dir, "case_shadow.muro")

      File.write!(
        shadow_p,
        """
        import "base.muro"
        data Flag : Type where
          f0 : Flag
          f1 : Flag

        def idFlag : run Flag → Flag := λ (x : Flag) → x
        session S := send (aTwo-raw : Flag) (case (idFlag aTwo-raw) | f0 => end | f1 => end)
        """
      )

      assert {:ok, _} = Load.file(shadow_p)
    end)
  end

  test "parameterized quotient lookahead preserves preceding def body_span, LSP hover, and Explorer locs" do
    # Both Form A and Form B parameterized quotients trigger `quotient_entry?/1` during
    # lookahead while finishing the preceding `def` body; span tracking must stay intact.
    src_a = """
    def fA : run Nat → Nat :=
      λ (x : Nat) → x

    quotient QA (A : Type) := A / (λ (_ : A) → λ (_ : A) → Unit)
    """

    assert {:ok, decls_a} = Muro.Parser.parse(src_a)
    fa = Enum.find(decls_a, &(Map.get(&1, :name) == "fA"))
    assert fa.body_span != nil

    src_b = """
    def fB : run Nat → Nat :=
      λ (x : Nat) → x

    quotient QB (B : Type) : Type where
      zB : QB B
    """

    assert {:ok, decls_b} = Muro.Parser.parse(src_b)
    fb = Enum.find(decls_b, &(Map.get(&1, :name) == "fB"))
    assert fb.body_span != nil

    # Verify directly on `examples/quotient_algebra.muro`, where `mod2Step-invol`
    # immediately precedes `quotient BagH (B : Type) : Type where`.
    alg_path = Path.expand("examples/quotient_algebra.muro")
    alg_src = File.read!(alg_path)
    {:ok, alg_decls} = Load.file(alg_path)
    invol = Enum.find(alg_decls, &(Map.get(&1, :name) == "mod2Step-invol"))
    assert invol.body_span != nil

    analysis = Muro.Lsp.Analyze.analyze(alg_path, alg_src)
    {n_off, _} = :binary.match(alg_src, "flipBit-invol-bit n")

    pos_n =
      Muro.Lsp.Position.byte_to_lsp(alg_src, n_off + byte_size("flipBit-invol-bit "), :utf16)

    hover_n = Muro.Lsp.Analyze.hover(analysis, pos_n)
    assert is_map(hover_n)
    assert hover_n["contents"]["value"] =~ "Nat"

    graph = Muro.Explore.graph(alg_decls)
    invol_node = Enum.find(graph.nodes, &(&1.name == "mod2Step-invol"))
    invol_edges = Enum.filter(graph.edges, &(&1.from == invol_node.id))
    assert invol_edges != []
    assert Enum.all?(invol_edges, &match?({l, c} when is_integer(l) and is_integer(c), &1.loc))
  end

  test "Form B accepts grade pairs covering generated uses and QuotientRaw walks session case scrutinees" do
    with_temp_muro(
      "unbounded_grade_form_b",
      """
      quotient QG (A : (0, ω) Type) (B : ([0, 1], [0, ω]) Type) : Type where
        zG : QG A B
        mkW : Π (n : (ω, ω) Nat) → QG A B → QG A B
        mkIv : Π (n : ([0, ω], [0, ω]) Nat) → QG A B → QG A B
        eqW : Π (n : (ω, ω) Nat) → Π (x : QG A B) → {mkW n x ≡ x : QG A B}
        eqIv : Π (n : ([0, ω], [0, ω]) Nat) → Π (x : QG A B) → {mkIv n x ≡ x : QG A B}
      """,
      fn path ->
        assert Muro.check_file(path) == :ok
      end
    )

    for {label, src} <- [
          {"rec_ctor_1w_grade",
           """
           quotient Q : Type where
             z : Q
             mk : Π (n : ([1, ω], [0, ω]) Nat) → Q → Q
           """},
          {"non_rec_ctor_01_grade",
           """
           quotient Q : Type where
             mk : Π (n : ([0, 1], [0, ω]) Nat) → Q
           """},
          {"eq_binder_1w_grade",
           """
           quotient Q : Type where
             z : Q
             mk : Nat → Q
             eq : Π (n : ([1, ω], [0, ω]) Nat) → {mk n ≡ z : Q}
           """},
          {"finite_iv_grades_covering_generated_uses",
           """
           quotient Q : Type where
             z : Q
             mkLeaf : Π (n : ([0, 1], [0, 2]) Nat) → Q
             mkRec : Π (n : ([1, 3], [0, 2]) Nat) → Q → Q
             eqLeaf : Π (n : ([1, 2], [0, 1]) Nat) → {mkLeaf n ≡ z : Q}
           """}
        ] do
      with_temp_muro(label, src, fn path ->
        assert {:ok, _} = Load.file(path)
      end)
    end

    for {label, src, expected} <- [
          {"non_rec_ctor_bad_type_upper",
           """
           quotient Q : Type where
             mk : Π (n : ([0, 1], [0, 1]) Nat) → Q
           """,
           "quotient constructor mk: bounded grade ([0, 1], [0, 1]) on binder n is not supported on quotient constructors"},
          {"rec_ctor_bad_comp_upper",
           """
           quotient Q : Type where
             z : Q
             mk : Π (n : ([1, 2], [0, ω]) Nat) → Q → Q
           """,
           "quotient constructor mk: bounded grade ([1, 2], [0, ω]) on binder n is not supported on quotient constructors"},
          {"eq_binder_bad_comp_lower",
           """
           quotient Q : Type where
             z : Q
             mk : Nat → Q
             eq : Π (n : ([2, ω], [0, ω]) Nat) → {mk n ≡ z : Q}
           """,
           "quotient equation eq: bounded grade ([2, ω], [0, ω]) on binder n is not supported on quotient equations"}
        ] do
      with_temp_muro(label, src, fn path ->
        assert {:error, msg} = Load.file(path)
        assert msg =~ expected
      end)
    end

    # Synthetic book verifying `QuotientRaw.walk_session_proto` retains `QCase-raw`
    # solely from session `case` scrutinee/arm references and raises on unhandled shapes.
    raw_decl = %{
      kind: :data,
      name: "QCase-raw",
      params: [],
      indices: [],
      ctors: [%{name: "aC-raw", type: {:var, "QCase-raw"}}],
      quotient_raw: true,
      quotient_internal: true
    }

    sess_arm = %{
      kind: :session,
      name: "SArm",
      params: [],
      proto: {:case, {:name, :x}, [{"aC-raw", :end}]}
    }

    pruned_arm = Muro.Emit.QuotientRaw.prune([raw_decl, sess_arm], funs: [])
    assert Enum.any?(pruned_arm, &(Map.get(&1, :name) == "QCase-raw"))

    sess_scrut = %{
      kind: :session,
      name: "SScrut",
      params: [],
      proto: {:case, {:run, "aC-raw", :x}, [{"other", :end}]}
    }

    pruned_scrut = Muro.Emit.QuotientRaw.prune([raw_decl, sess_scrut], funs: [])
    assert Enum.any?(pruned_scrut, &(Map.get(&1, :name) == "QCase-raw"))

    sess_multi_scrut = %{
      kind: :session,
      name: "SMultiScrut",
      params: [],
      proto: {:case, {:run, "f", :x, [:"aC-raw"]}, [{"other", :end}]}
    }

    pruned_multi_scrut = Muro.Emit.QuotientRaw.prune([raw_decl, sess_multi_scrut], funs: [])
    assert Enum.any?(pruned_multi_scrut, &(Map.get(&1, :name) == "QCase-raw"))

    sess_multi_bound = %{
      kind: :session,
      name: "SMultiBound",
      params: [:"aC-raw"],
      proto: {:case, {:run, "f", :x, [:"aC-raw"]}, [{"other", :end}]}
    }

    pruned_multi_bound = Muro.Emit.QuotientRaw.prune([raw_decl, sess_multi_bound], funs: [])
    refute Enum.any?(pruned_multi_bound, &(Map.get(&1, :name) == "QCase-raw"))

    assert_raise ArgumentError, ~r/unhandled case scrutinee/, fn ->
      Muro.Emit.QuotientRaw.prune(
        [raw_decl, %{kind: :session, name: "SBad", params: [], proto: {:case, :bogus, []}}],
        funs: []
      )
    end
  end

  defp run_every_emitted_backend(path, stem) do
    {:ok, book} = Load.file(path)
    emitted = Prelude.for_emit(book)
    erased = Muro.Grade.erase_book(emitted)

    run_all_backends(path, stem)
    |> Map.merge(%{
      asm_skip: Muro.Emit.Asm.render(erased, stem, skip_unsupported: true),
      family_json: Muro.emit_family_json(path),
      mermaid: Muro.emit_mermaid(path),
      pytest_checker: Muro.emit_pytest_checker(path)
    })
  end

  defp run_all_backends(path, stem) do
    {:ok, book} = Load.file(path)
    emitted = Prelude.for_emit(book)
    erased = Muro.Grade.erase_book(emitted)
    mod = Module.concat([QuotientMatrixMod, Macro.camelize(stem)])
    test_mod = Module.concat([QuotientMatrixMod, Macro.camelize(stem) <> "Test"])

    %{
      elixir: Muro.emit_file(path, mod),
      c: Muro.Emit.C.render(erased, stem, path: path),
      rust: Muro.Emit.Rust.render(erased, stem),
      rattle: Muro.Emit.Rattle.render(erased, stem),
      zig: Muro.Emit.Zig.render(erased, stem),
      js: Muro.Emit.JS.render(erased, stem, path: path),
      python: Muro.Emit.Python.render(erased, stem),
      go: Muro.Emit.Go.render(erased, path),
      lean: Muro.Emit.Lean.render(erased, path),
      haskell: Muro.Emit.Haskell.render(erased, path),
      haskell_linear: Muro.Emit.Haskell.render(emitted, path, linear: true),
      v: Muro.Emit.V.render(erased, path),
      bend: Muro.Emit.Bend.render(emitted, path),
      cobol: Muro.Emit.Cobol.render(erased, path),
      asm: Muro.Emit.Asm.render(erased, stem),
      verilog: Muro.Emit.Verilog.render(erased, stem, entry: path),
      wgsl: Muro.Emit.Wgsl.render(erased, stem),
      otp: Muro.Emit.Otp.render(erased, stem),
      node: Muro.Emit.Node.render(erased, stem, :a),
      mbi: Muro.Emit.Mbi.render(emitted),
      exunit: Muro.emit_exunit(path, test_mod),
      pytest: Muro.emit_pytest(path),
      rust_test: Muro.emit_rust_test(path),
      csharp_test: Muro.emit_csharp_test(path),
      fsharp_test: Muro.emit_fsharp_test(path)
    }
  end

  defp flatten_output({:ok, %{source: s}}) when is_binary(s), do: s
  defp flatten_output({:ok, {a, b}}) when is_binary(a) and is_binary(b), do: a <> "\n" <> b
  defp flatten_output({:ok, a, b}) when is_binary(a) and is_binary(b), do: a <> "\n" <> b
  defp flatten_output({:ok, a}) when is_binary(a), do: a
  defp flatten_output(other), do: inspect(other, printable_limit: :infinity, limit: :infinity)

  defp mentions_two_raw?(text) when is_binary(text) do
    String.contains?(text, "Two-raw") or
      String.contains?(text, "Two_raw") or
      String.contains?(text, "TwoRaw") or
      String.contains?(text, "Twozdraw") or
      String.contains?(text, "aTwo")
  end
end
