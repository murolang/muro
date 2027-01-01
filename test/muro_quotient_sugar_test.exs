Code.require_file("emit_examples.exs", __DIR__)

defmodule Muro.QuotientSugarTest do
  use ExUnit.Case, async: false

  alias Muro.{Agree, Lexer, Load, Prelude, Words}
  alias Muro.Check.Report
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
  end

  test "Prelude.for_emit strips Q-raw when mentioned only in erased run positions and retains it when used live" do
    erased_src = """
    quotient Bag (B : Type) : Type where
      nilB  : Bag B
      consB : B → Bag B → Bag B
      swapB : Π (x : B) → Π (y : B) → Π (xs : Bag B) →
              {consB y (consB x xs) ≡ consB x (consB y xs) : Bag B}

    def fEq : run Π (-h : {Bag-cls Nat nilB-raw ≡ nilB Nat : Bag Nat}) → Nat :=
      λ (-h : {Bag-cls Nat nilB-raw ≡ nilB Nat : Bag Nat}) → 10

    def gEq : run Nat := fEq refl

    def fRaw : run Π (-b : Bag-raw Nat) → Nat :=
      λ (-b : Bag-raw Nat) → 20

    def gRaw : run Nat := fRaw nilB-raw

    def eq-gEq : evidence {gEq ≡ 10 : Nat} := refl
    def eq-gRaw : evidence {gRaw ≡ 20 : Nat} := refl
    """

    with_temp_muro("erased_raw_strip", erased_src, fn path ->
      assert {:ok, loaded} = Load.file(path)
      assert Enum.any?(loaded, &(Map.get(&1, :name) == "Bag-raw"))

      emitted_book = Prelude.for_emit(loaded)
      refute Enum.any?(emitted_book, &(Map.get(&1, :name) == "Bag-raw"))

      assert {:ok, ir_funs} = Muro.IR.elaborate(emitted_book)
      assert :ok = Muro.IR.Check.check(ir_funs)

      pic = Muro.EmitExamples.picture(path)

      for backend <- [:elixir, :c, :rust, :zig, :js, :go, :lean, :haskell, :mbi, :exunit] do
        res = Map.fetch!(pic, backend)

        assert is_tuple(res) and elem(res, 0) == :ok,
               "expected backend #{inspect(backend)} to succeed, got: #{inspect(res)}"

        text = inspect(res)
        refute text =~ "Bag-raw"
        refute text =~ "nilB-raw"
      end

      assert {:ok, cobol_src} = Muro.Emit.Cobol.render(loaded, path)
      refute cobol_src =~ "Bag-raw"
      refute cobol_src =~ "nilB-raw"

      assert {:ok, py_src, pyi_src} = Muro.Emit.Python.render(emitted_book, "erased_raw_strip")
      refute py_src <> "\n" <> pyi_src =~ "Bag-raw"

      assert {:ok, rattle_src} = Muro.Emit.Rattle.render(emitted_book, path)
      refute rattle_src =~ "Bag-raw"

      assert {:ok, v_src} = Muro.Emit.V.render(loaded, path)
      refute v_src =~ "Bag-raw"

      assert {:ok, bend_src} = Muro.Emit.Bend.render(loaded, path)
      refute bend_src =~ "Bag-raw"

      assert {:ok, asm_src} = Muro.Emit.Asm.render(emitted_book, path)
      refute asm_src =~ "Bag-raw"

      assert {:ok, %{source: pytest_src}} = Muro.emit_pytest(path)
      refute pytest_src =~ "Bag-raw"

      assert {:ok, %{source: rust_test_src}} = Muro.emit_rust_test(path)
      refute rust_test_src =~ "Bag-raw"

      assert {:ok, %{source: cs_test_src}} = Muro.emit_csharp_test(path)
      refute cs_test_src =~ "Bag-raw"

      assert {:ok, %{source: fs_test_src}} = Muro.emit_fsharp_test(path)
      refute fs_test_src =~ "Bag-raw"
    end)

    # Monomorphic and parameterized data constructors with erased Q-raw fields also strip Q-raw.
    erased_wrap_src = """
    quotient Bag (B : Type) : Type where
      nilB  : Bag B
      consB : B → Bag B → Bag B

    data Wrap : Type where
      mkWrap : Π (-b : Bag-raw Nat) → Nat → Wrap

    def mkW : run Wrap := mkWrap nilB-raw 42

    def gWrap : run Nat :=
      match mkW motive (λ _ → Nat)
        | mkWrap _ n => n
    """

    with_temp_muro("erased_wrap_raw_strip", erased_wrap_src, fn path ->
      assert {:ok, loaded} = Load.file(path)
      emitted_book = Prelude.for_emit(loaded)
      refute Enum.any?(emitted_book, &(Map.get(&1, :name) == "Bag-raw"))

      assert {:ok, cobol_src} = Muro.Emit.Cobol.render(loaded, path)
      refute cobol_src =~ "Bag-raw"
      assert {:ok, "42"} = Muro.Run.eval(path, "gWrap", [])
    end)

    erased_poly_src = """
    quotient Bag (B : Type) : Type where
      nilB  : Bag B
      consB : B → Bag B → Bag B

    data WrapP (A : Type) : Type where
      mkWrapP : Π (-b : Bag-raw A) → A → WrapP A

    def mkWP : run WrapP Nat := mkWrapP nilB-raw 7

    def gWrapP : run Nat :=
      match mkWP motive (λ _ → Nat)
        | mkWrapP _ n => n
    """

    with_temp_muro("erased_poly_raw_strip", erased_poly_src, fn path ->
      assert {:ok, loaded} = Load.file(path)
      emitted_book = Prelude.for_emit(loaded)
      refute Enum.any?(emitted_book, &(Map.get(&1, :name) == "Bag-raw"))

      for backend <- [:elixir, :c, :rust, :zig, :js, :go, :lean, :haskell] do
        res = Map.fetch!(Muro.EmitExamples.picture(path), backend)
        assert is_tuple(res) and elem(res, 0) == :ok
        refute inspect(res) =~ "Bag-raw"
      end
    end)

    # Positive controls: when a `run` truly uses `Q-raw` at runtime (directly, via a live
    # `spec` alias, or via a live `data` field), `Q-raw` is retained.
    live_src = """
    quotient Bag (B : Type) : Type where
      nilB  : Bag B
      consB : B → Bag B → Bag B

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
    """

    with_temp_muro("live_raw_keep", live_src, fn path ->
      assert {:ok, loaded} = Load.file(path)
      emitted_book = Prelude.for_emit(loaded)
      assert Enum.any?(emitted_book, &(Map.get(&1, :name) == "Bag-raw"))
      assert {:ok, "1"} = Muro.Run.eval(path, "sampleRaw", [])
    end)
  end

  test "Prelude.for_emit strips Form B raw carrier on quotient_algebra.muro with zero quotient residue" do
    path = "examples/quotient_algebra.muro"
    {:ok, loaded} = Load.file(path)

    assert Enum.any?(loaded, &(Map.get(&1, :name) == "BagH-raw"))
    assert Enum.any?(loaded, &(Map.get(&1, :name) == "CMon-raw"))

    emitted_book = Prelude.for_emit(loaded)
    refute Enum.any?(emitted_book, &(Map.get(&1, :name) in ["BagH-raw", "CMon-raw"]))

    assert {:ok, ir_funs} = Muro.IR.elaborate_file(path)
    assert :ok = Muro.IR.Check.check(ir_funs)

    pic = Muro.EmitExamples.picture(path)

    for backend <- [:elixir, :c, :rust, :zig, :js, :go, :lean, :haskell, :mbi, :exunit] do
      res = Map.fetch!(pic, backend)

      assert is_tuple(res) and elem(res, 0) == :ok,
             "expected backend #{inspect(backend)} to succeed, got: #{inspect(res)}"

      text = inspect(res)
      refute text =~ "BagH-raw"
      refute text =~ "CMon-raw"
      refute text =~ "nilB-raw"
      refute text =~ "zeroM-raw"
    end

    assert {:ok, py_src, pyi_src} = Muro.Emit.Python.render(emitted_book, "quotient_algebra")
    py_text = py_src <> "\n" <> pyi_src
    refute py_text =~ "BagH-raw"
    refute py_text =~ "CMon-raw"

    assert {:ok, cobol_src} = Muro.Emit.Cobol.render(loaded, path)
    refute cobol_src =~ "BagH-raw"
    refute cobol_src =~ "CMon-raw"
  end

  test "Prelude.for_emit systematically retains needed Q-raw and drops erased Q-raw across declaration, alias, data, param, quantity, protocol, and import kinds" do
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

    # 1. Data types with erased type parameters (-A : Type), phantom type params,
    #    multi-quantity type params, erased data fields, unboxed data, and value vs Type indices.
    with_temp_muro(
      "erased_tparam_wrap",
      bag <>
        """
        data Box (-A : Type) : Type where
          mkBox : A → Box A

        data Wrap : Type where
          mkW : Box (Bag-raw Nat) → Wrap

        def unWrap : run Wrap → Nat :=
          λ (w : Wrap) → match w motive (λ _ → Nat) | mkW _ => 1
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        emitted = Prelude.for_emit(book)
        assert Enum.any?(emitted, &(Map.get(&1, :name) == "Bag-raw"))
        erased = Muro.Grade.erase_book(emitted)

        assert {:ok, _} = Muro.Emit.Haskell.render(book, path)
        assert {:ok, _} = Muro.Emit.Lean.render(book, path)
        assert {:ok, _} = Muro.Emit.Bend.render(book, path)
        assert {:ok, _} = Muro.Emit.Go.render(erased, path)
        assert {:ok, _} = Muro.Emit.V.render(book, path)
        assert {:ok, _} = Muro.Emit.Rust.render(erased, "erased_tparam_wrap")
      end
    )

    with_temp_muro(
      "erased_tparam_idbox",
      bag <>
        """
        data Box (-A : Type) : Type where
          mkBox : A → Box A

        def idBox : run Box (Bag-raw Nat) → Box (Bag-raw Nat) :=
          λ (b : Box (Bag-raw Nat)) → b
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        emitted = Prelude.for_emit(book)
        assert Enum.any?(emitted, &(Map.get(&1, :name) == "Bag-raw"))
        erased = Muro.Grade.erase_book(emitted)

        assert {:ok, _} = Muro.Emit.Haskell.render(book, path)
        assert {:ok, _} = Muro.Emit.Lean.render(book, path)
        assert {:ok, _} = Muro.Emit.Bend.render(book, path)
        assert {:ok, go_src} = Muro.Emit.Go.render(erased, path)
        assert go_src =~ "func IdBox(b Box[BagRaw[MuroNat]]) (Box[BagRaw[MuroNat]], error)"
        assert {:ok, v_src} = Muro.Emit.V.render(book, path)
        assert v_src =~ "pub fn id_box(b Box[Bagzdraw[u64]]) Box[Bagzdraw[u64]]"
      end
    )

    with_temp_muro(
      "phantom_and_multi_tparam",
      bag <>
        """
        data Phantom (-A : Type) : Type where
          mkP : Nat → Phantom A

        data Multi (-A : Type) (B : Type) (%1 C : Type) (D : (0, ω) Type) : Type where
          mkM : A → B → C → D → Multi A B C D

        def useP : run Phantom (Bag-raw Nat) → Nat :=
          λ (p : Phantom (Bag-raw Nat)) → match p motive (λ _ → Nat) | mkP n => n

        def useM : run Multi (Bag-raw Nat) Nat Nat Nat → Nat :=
          λ (m : Multi (Bag-raw Nat) Nat Nat Nat) → match m motive (λ _ → Nat) | mkM _ n _ _ => n
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        emitted = Prelude.for_emit(book)
        assert Enum.any?(emitted, &(Map.get(&1, :name) == "Bag-raw"))
        assert {:ok, _} = Muro.Emit.Haskell.render(book, path)
        assert {:ok, _} = Muro.Emit.Lean.render(book, path)
        assert {:ok, _} = Muro.Emit.Bend.render(book, path)
      end
    )

    with_temp_muro(
      "erased_field_box_and_unboxed_drop",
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
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        emitted = Prelude.for_emit(book)
        refute Enum.any?(emitted, &(Map.get(&1, :name) == "Bag-raw"))
        erased = Muro.Grade.erase_book(emitted)
        assert {:ok, hs} = Muro.Emit.Haskell.render(book, path)
        refute hs =~ "BagRaw"
        assert {:ok, go} = Muro.Emit.Go.render(erased, path)
        refute go =~ "BagRaw"
        assert {:ok, rust} = Muro.Emit.Rust.render(erased, "erased_field_box")
        refute rust =~ "Bag_raw"
      end
    )

    with_temp_muro(
      "data_value_index_drop",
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
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        emitted = Prelude.for_emit(book)
        refute Enum.any?(emitted, &(Map.get(&1, :name) == "Bag-raw"))
        erased = Muro.Grade.erase_book(emitted)
        assert {:ok, mjs, dts} = Muro.Emit.JS.render(erased, "data_value_index_drop")
        refute mjs <> dts =~ "Bag_raw"
        assert {:ok, hs} = Muro.Emit.Haskell.render(book, path)
        refute hs =~ "BagRaw"
      end
    )

    with_temp_muro(
      "data_type_index_keep",
      bag <>
        """
        data TIdx : Type → Type where
          mkT : TIdx (Bag-raw Nat)

        def f : run TIdx (Bag-raw Nat) → Nat :=
          λ (v : TIdx (Bag-raw Nat)) →
            match v motive (λ (A : Type) → λ (_ : TIdx A) → Nat)
              | mkT => 1
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        emitted = Prelude.for_emit(book)
        assert Enum.any?(emitted, &(Map.get(&1, :name) == "Bag-raw"))
        assert {:ok, _} = Muro.Emit.Lean.render(book, path)
        assert {:ok, _} = Muro.Emit.Haskell.render(book, path)
        assert {:ok, _} = Muro.Emit.Bend.render(book, path)
      end
    )

    # 2. Params (`param ... : run`, `: spec`, `: evidence`), including rust-test emission.
    with_temp_muro(
      "param_run_keep_rust_test",
      two <>
        """
        param extTag : run Two-raw → Nat
        param ax : evidence {extTag aTwo-raw ≡ 0 : Nat}
        def eq1 : evidence {extTag aTwo-raw ≡ 0 : Nat} := ax
        """,
      fn path ->
        assert {:ok, book} = Load.file(path, params: :open)
        emitted = Prelude.for_emit(book)
        assert Enum.any?(emitted, &(Map.get(&1, :name) == "Two-raw"))

        assert {:ok, %{tests: 1, skips: [], source: rs_test}} = Muro.emit_rust_test(path)
        assert rs_test =~ "extTag("
        assert rs_test =~ "aTwozdraw()"
        assert {:ok, %{tests: 1, skips: []}} = Muro.emit_exunit(path, ParamRunKeepTest)
        assert {:ok, %{tests: 1, skips: []}} = Muro.emit_pytest(path)
      end
    )

    with_temp_muro(
      "param_erased_spec_evid_drop",
      two <>
        """
        param extErased : run Π (-x : Two-raw) → Nat
        param SpecP : spec Two-raw → Type
        param EvP : evidence {aTwo-raw ≡ aTwo-raw : Two-raw}
        def g : run Nat := extErased aTwo-raw
        """,
      fn path ->
        assert {:ok, book} = Load.file(path, params: :open)
        emitted = Prelude.for_emit(book)
        refute Enum.any?(emitted, &(Map.get(&1, :name) == "Two-raw"))
      end
    )

    # 3. Aliases: nullary, nested, parameterized, curried codomain, beta-redexes,
    #    live Id vs dropping K, closed vs open/recursive type-level match, higher-order locals.
    for {label, extra} <- [
          {"nullary_erased_pi_alias",
           """
           def ErasedFn : spec Type := Π (-x : Bag-raw Nat) → Nat
           def f : run ErasedFn := λ (-x : Bag-raw Nat) → 5
           def g : run Nat := f nilB-raw
           """},
          {"nested_erased_pi_alias",
           """
           def A1 : spec Type := Π (-x : Bag-raw Nat) → Nat
           def A2 : spec Type := A1
           def f : run A2 := λ (-x : Bag-raw Nat) → 5
           def g : run Nat := f nilB-raw
           """},
          {"param_erased_pi_alias",
           """
           def Ignorer : spec Π (-A : Type) → Type := λ (-A : Type) → Π (-x : A) → Nat
           def f : run Ignorer (Bag-raw Nat) := λ (-x : Bag-raw Nat) → 5
           def g : run Nat := f nilB-raw
           """},
          {"curried_codomain_alias",
           """
           def Inner : spec Type := Π (-x : Bag-raw Nat) → Nat
           def Outer : spec Type := Nat → Inner
           def f : run Outer := λ (n : Nat) → λ (-x : Bag-raw Nat) → n
           def g : run Nat := f 5 nilB-raw
           """},
          {"const_k_alias_drop",
           """
           def K : spec Π (-A : Type) → Π (-B : Type) → Type := λ (-A : Type) → λ (-B : Type) → B
           def f : run K (Bag-raw Nat) Nat := 5
           """},
          {"beta_redex_drop",
           """
           def ViaDrop : spec Type := (λ (-A : Type) → Nat) (Bag-raw Nat)
           def f : run ViaDrop → Nat := λ (x : ViaDrop) → x
           """},
          {"closed_match_alias_drop",
           """
           def Choose : spec Nat → Type :=
             λ (n : Nat) → match n motive (λ _ → Type) | 0 => Bag-raw Nat | suc _ => Nat
           def f : run Choose 1 := 5
           """},
          {"ho_box_and_pair_erased_fn_drop",
           """
           def ErasedFn : spec Type := Π (-x : Bag-raw Nat) → Nat
           data Box (A : Type) : Type where
             mkBox : A → Box A
           def boxF : run Box ErasedFn := mkBox (λ (-x : Bag-raw Nat) → 5)
           def useBox : run Nat := match boxF motive (λ _ → Nat) | mkBox h => h nilB-raw
           def p : run ErasedFn × Nat := (λ (-x : Bag-raw Nat) → 5, 1)
           def useP : run Nat := let (h, n) = p in plus (h nilB-raw) n
           """}
        ] do
      with_temp_muro(label, bag <> extra, fn path ->
        assert {:ok, book} = Load.file(path)
        emitted = Prelude.for_emit(book)

        refute Enum.any?(emitted, &(Map.get(&1, :name) == "Bag-raw")),
               "expected #{label} to drop Bag-raw"

        case Muro.Emit.JS.render(Muro.Grade.erase_book(emitted), label) do
          {:ok, mjs, dts} ->
            refute mjs <> dts =~ "Bag-raw"
            refute mjs <> dts =~ "Bag_raw"
            refute mjs <> dts =~ "nilB-raw"

          {:error, _} ->
            :ok
        end
      end)
    end

    for {label, extra} <- [
          {"id_erased_param_alias_keep",
           """
           def Id : spec Π (-A : Type) → Type := λ (-A : Type) → A
           def mk : run Id (Bag-raw Nat) := nilB-raw
           """},
          {"k_second_param_alias_keep",
           """
           def K : spec Π (-A : Type) → Π (-B : Type) → Type := λ (-A : Type) → λ (-B : Type) → B
           def mk : run K Nat (Bag-raw Nat) := nilB-raw
           """},
          {"beta_redex_keep",
           """
           def Via : spec Type := (λ (-A : Type) → A) (Bag-raw Nat)
           def f : run Via → Via := λ (x : Via) → x
           """},
          {"open_rec_match_alias_keep",
           """
           def RecTy : spec Nat → Type :=
             λ (n : Nat) → match n motive (λ _ → Type) | 0 => Bag-raw Nat | suc k => RecTy k
           param ext : run Π (n : Nat) → RecTy n → Nat
           """}
        ] do
      with_temp_muro(label, bag <> extra, fn path ->
        opts = if String.contains?(extra, "param "), do: [params: :open], else: []
        assert {:ok, book} = Load.file(path, opts)
        emitted = Prelude.for_emit(book)

        assert Enum.any?(emitted, &(Map.get(&1, :name) == "Bag-raw")),
               "expected #{label} to retain Bag-raw"
      end)
    end

    # 4. Quantities (`affine`, `+`, `%1`, `(0, ω)`, `([0, 0], ω)`), polymorphic `-A : Type` args,
    #    `run internal`, and `axiom`/`spec`/`evidence` declarations.
    with_temp_muro(
      "quantities_grade0_live_keep",
      bag <>
        """
        def f0 : run Π (b : (0, ω) Bag-raw Nat) → Nat := λ (b : (0, ω) Bag-raw Nat) → 5
        def f00 : run Π (b : ([0, 0], ω) Bag-raw Nat) → Nat := λ (b : ([0, 0], ω) Bag-raw Nat) → 6
        def flin : run Π (%1 b : Bag-raw Nat) → Nat :=
          λ (%1 b : Bag-raw Nat) → match b motive (λ _ → Nat) | nilB-raw => 0 | consB-raw _ _ => 1
        def freuse : run Π (+b : Bag-raw Nat) → Nat :=
          λ (+b : Bag-raw Nat) → match b motive (λ _ → Nat) | nilB-raw => 0 | consB-raw _ _ => 1
        def g : run Nat := plus (f0 nilB-raw) (f00 nilB-raw)
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        emitted = Prelude.for_emit(book)
        assert Enum.any?(emitted, &(Map.get(&1, :name) == "Bag-raw"))
        erased = Muro.Grade.erase_book(emitted)

        assert {:ok, _} = Muro.Emit.Haskell.render(book, path)
        assert {:ok, _} = Muro.Emit.Haskell.render(book, path, linear: true)
        assert {:ok, _} = Muro.Emit.Lean.render(book, path)
        assert {:ok, _} = Muro.Emit.Bend.render(book, path)
        assert {:ok, _} = Muro.Emit.Go.render(erased, path)
        assert {:ok, _} = Muro.Emit.V.render(book, path)
        assert {:ok, _} = Muro.Emit.Rust.render(erased, "quantities_grade0_live_keep")
        assert {:ok, _, _} = Muro.Emit.JS.render(erased, "quantities_grade0_live_keep")
        assert {:ok, "11"} = Muro.Run.eval(path, "g", [])
      end
    )

    with_temp_muro(
      "quantity_grade0_proof_type_drop",
      bag <>
        """
        def f : run Π (h : (0, ω) {Bag-cls Nat nilB-raw ≡ nilB Nat : Bag Nat}) → Nat :=
          λ (h : (0, ω) {Bag-cls Nat nilB-raw ≡ nilB Nat : Bag Nat}) → 5
        def g : run Nat := f refl
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        emitted = Prelude.for_emit(book)
        refute Enum.any?(emitted, &(Map.get(&1, :name) == "Bag-raw"))
        assert {:ok, "5"} = Muro.Run.eval(path, "g", [])
      end
    )

    with_temp_muro(
      "poly_run_erased_type_arg_raw_vs_quot",
      bag <>
        """
        def tag : run Π (-A : Type) → Nat := λ (-A : Type) → 42
        def useRaw : run Nat := tag (Bag-raw Nat)
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        emitted = Prelude.for_emit(book)
        assert Enum.any?(emitted, &(Map.get(&1, :name) == "Bag-raw"))
        assert {:ok, bend_src} = Muro.Emit.Bend.render(book, path)
        assert bend_src =~ "tag(Bagzdraw<Nat>)"
      end
    )

    with_temp_muro(
      "poly_run_erased_type_arg_quot_drop",
      bag <>
        """
        def tag : run Π (-A : Type) → Nat := λ (-A : Type) → 42
        def useQuot : run Nat := tag (Bag Nat)
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        emitted = Prelude.for_emit(book)
        refute Enum.any?(emitted, &(Map.get(&1, :name) == "Bag-raw"))
      end
    )

    with_temp_muro(
      "run_internal_and_axiom_only",
      two <>
        """
        axiom ax : evidence {aTwo-raw ≡ bTwo-raw : Two-raw}
        def helper : run internal Π (-t : Two-raw) → Nat := λ (-t : Two-raw) → 3
        def top : run Nat := helper aTwo-raw
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        emitted = Prelude.for_emit(book)
        refute Enum.any?(emitted, &(Map.get(&1, :name) == "Two-raw"))
        assert {:ok, _} = Muro.Emit.Haskell.render(book, path)
      end
    )

    with_temp_muro(
      "run_internal_live_keep",
      two <>
        """
        def helper : run internal Two-raw → Nat :=
          λ (t : Two-raw) → match t motive (λ _ → Nat) | aTwo-raw => 0 | bTwo-raw => 1
        def top : run Nat := helper aTwo-raw
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        emitted = Prelude.for_emit(book)
        assert Enum.any?(emitted, &(Map.get(&1, :name) == "Two-raw"))
        assert {:ok, _} = Muro.Emit.Haskell.render(book, path)
        assert {:ok, _} = Muro.Emit.Lean.render(book, path)
        assert {:ok, _} = Muro.Emit.Bend.render(book, path)
      end
    )

    # 5. Quotients of both forms (Form A over Form B, Form B transitive live & erased).
    with_temp_muro(
      "formA_over_formB_drop",
      two <>
        """
        def Same : spec Two-raw → Two-raw → Type := λ (x : Two-raw) → λ (y : Two-raw) → {x ≡ y : Two-raw}
        quotient Q2 := Two-raw / Same
        def f : run Π (-q : Q2) → Nat := λ (-q : Q2) → 9
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        emitted = Prelude.for_emit(book)
        refute Enum.any?(emitted, &(Map.get(&1, :name) == "Two-raw"))
        assert {:ok, _} = Muro.Emit.Haskell.render(book, path)
      end
    )

    with_temp_muro(
      "formB_transitive_live_keep",
      two <>
        """
        quotient Outer : Type where
          mkOut : Two-raw → Outer
        def f : run Outer-raw → Nat :=
          λ (o : Outer-raw) → match o motive (λ _ → Nat) | mkOut-raw _ => 1
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        emitted = Prelude.for_emit(book)
        assert Enum.any?(emitted, &(Map.get(&1, :name) == "Outer-raw"))
        assert Enum.any?(emitted, &(Map.get(&1, :name) == "Two-raw"))
        assert {:ok, _} = Muro.Emit.Haskell.render(book, path)
        assert {:ok, _} = Muro.Emit.Lean.render(book, path)
        assert {:ok, _} = Muro.Emit.Bend.render(book, path)
      end
    )

    with_temp_muro(
      "formB_transitive_erased_inner_drop",
      two <>
        """
        quotient Outer : Type where
          mkOut : Π (-x : Two-raw) → Nat → Outer
        def f : run Outer-raw → Nat :=
          λ (o : Outer-raw) → match o motive (λ _ → Nat) | mkOut-raw _ n => n
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        emitted = Prelude.for_emit(book)
        assert Enum.any?(emitted, &(Map.get(&1, :name) == "Outer-raw"))
        refute Enum.any?(emitted, &(Map.get(&1, :name) == "Two-raw"))
        assert {:ok, hs} = Muro.Emit.Haskell.render(book, path)
        refute hs =~ "TwoRaw"
        assert {:ok, _} = Muro.Emit.Lean.render(book, path)
        assert {:ok, _} = Muro.Emit.Bend.render(book, path)
      end
    )

    # 6. Protocols (`repr`, `session`) referencing vs not referencing `Q-raw`.
    with_temp_muro(
      "repr_keep_and_literal_drop",
      two <>
        """
        repr Two-raw := aTwo-raw => "a"
                      | bTwo-raw => "b"
        def ok : run Nat := 1
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        emitted = Prelude.for_emit(book)
        assert Enum.any?(emitted, &(Map.get(&1, :name) == "Two-raw"))
        erased = Muro.Grade.erase_book(emitted)
        assert Muro.Emit.emit_module(ReprTwoRawTestMod, erased) =~ "def decode_two_raw"
        assert {:ok, _, _} = Muro.Emit.JS.render(erased, "repr_keep")
        assert {:ok, _} = Muro.Emit.Go.render(erased, path)
      end
    )

    with_temp_muro(
      "repr_string_literal_does_not_retain",
      two <>
        """
        data Flag : Type where
          onF : Flag
          offF : Flag

        repr Flag := onF => "Two-raw"
                   | offF => "other"

        def ok : run Nat := 1
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        emitted = Prelude.for_emit(book)
        refute Enum.any?(emitted, &(Map.get(&1, :name) == "Two-raw"))
      end
    )

    with_temp_muro(
      "session_keep",
      two <>
        """
        session Ping := send Two-raw end
        def ok : run Nat := 1
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        emitted = Prelude.for_emit(book)
        assert Enum.any?(emitted, &(Map.get(&1, :name) == "Two-raw"))
        erased = Muro.Grade.erase_book(emitted)
        assert {:ok, _} = Muro.Emit.Go.render(erased, path)
        assert {:ok, _} = Muro.Emit.Rust.render(erased, "session_keep")
        assert {:ok, _} = Muro.Emit.Haskell.render(book, path)
      end
    )

    with_temp_muro(
      "session_drop",
      two <>
        """
        session Ping := send Nat end
        def ok : run Nat := 1
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        emitted = Prelude.for_emit(book)
        refute Enum.any?(emitted, &(Map.get(&1, :name) == "Two-raw"))
        erased = Muro.Grade.erase_book(emitted)
        assert {:ok, go_src} = Muro.Emit.Go.render(erased, path)
        refute go_src =~ "TwoRaw"
        assert {:ok, hs_src} = Muro.Emit.Haskell.render(book, path)
        refute hs_src =~ "TwoRaw"
      end
    )

    with_temp_muro(
      "choreography_keep_and_drop",
      two <>
        """
        choreography send-two
          roles a, b
          a -> b : msg Two-raw
        def ok : run Nat := 1
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        emitted = Prelude.for_emit(book)
        assert Enum.any?(emitted, &(Map.get(&1, :name) == "Two-raw"))
        erased = Muro.Grade.erase_book(emitted)
        assert {:ok, _} = Muro.Emit.Go.render(erased, path)
        assert {:ok, _} = Muro.Emit.Rust.render(erased, "choreo_keep")
      end
    )

    with_temp_muro(
      "choreography_drop",
      two <>
        """
        choreography send-nat
          roles a, b
          a -> b : msg Nat
        def ok : run Nat := 1
        """,
      fn path ->
        assert {:ok, book} = Load.file(path)
        emitted = Prelude.for_emit(book)
        refute Enum.any?(emitted, &(Map.get(&1, :name) == "Two-raw"))
        erased = Muro.Grade.erase_book(emitted)
        assert {:ok, go_src} = Muro.Emit.Go.render(erased, path)
        refute go_src =~ "TwoRaw"
      end
    )

    # 7. Imported declarations (both retention and dropping across files, plus imported param library).
    with_temp_dir("imported_raw_retention", fn dir ->
      lib_path = Path.join(dir, "lib_q.muro")
      drop_path = Path.join(dir, "use_drop.muro")
      keep_path = Path.join(dir, "use_keep.muro")
      param_lib = Path.join(dir, "lib_param.muro")
      supply_path = Path.join(dir, "use_supply.muro")

      File.write!(
        lib_path,
        bag <>
          """
          data Box (-A : Type) : Type where
            mkBox : A → Box A

          def ErasedFn : spec Type := Π (-x : Bag-raw Nat) → Nat
          """
      )

      File.write!(
        drop_path,
        """
        import "lib_q.muro"

        def f : run ErasedFn := λ (-x : Bag-raw Nat) → 5
        def g : run Nat := f nilB-raw
        """
      )

      File.write!(
        keep_path,
        """
        import "lib_q.muro"

        def idBox : run Box (Bag-raw Nat) → Box (Bag-raw Nat) :=
          λ (b : Box (Bag-raw Nat)) → b
        """
      )

      File.write!(
        param_lib,
        two <>
          """
          param extTag : run Two-raw → Nat
          param ax : evidence {extTag aTwo-raw ≡ 0 : Nat}
          def eq1 : evidence {extTag aTwo-raw ≡ 0 : Nat} := ax
          """
      )

      File.write!(
        supply_path,
        """
        import "lib_param.muro"

        def extTag : run Two-raw → Nat :=
          λ (t : Two-raw) → match t motive (λ _ → Nat) | aTwo-raw => 0 | bTwo-raw => 1

        def ax : evidence {extTag aTwo-raw ≡ 0 : Nat} := refl
        """
      )

      assert {:ok, drop_book} = Load.file(drop_path)
      drop_emitted = Prelude.for_emit(drop_book)
      refute Enum.any?(drop_emitted, &(Map.get(&1, :name) == "Bag-raw"))

      assert {:ok, keep_book} = Load.file(keep_path)
      keep_emitted = Prelude.for_emit(keep_book)
      assert Enum.any?(keep_emitted, &(Map.get(&1, :name) == "Bag-raw"))
      assert {:ok, _} = Muro.Emit.Haskell.render(keep_book, keep_path)
      assert {:ok, _} = Muro.Emit.Lean.render(keep_book, keep_path)
      assert {:ok, _} = Muro.Emit.Bend.render(keep_book, keep_path)
      assert {:ok, go_src} = Muro.Emit.Go.render(Muro.Grade.erase_book(keep_emitted), keep_path)
      assert go_src =~ "func IdBox(b Box[BagRaw[MuroNat]]) (Box[BagRaw[MuroNat]], error)"

      assert {:ok, %{tests: 1, skips: []}} = Muro.emit_rust_test(param_lib)
      assert {:ok, supply_book} = Load.file(supply_path)
      supply_emitted = Prelude.for_emit(supply_book)
      assert Enum.any?(supply_emitted, &(Map.get(&1, :name) == "Two-raw"))
      assert {:ok, _} = Muro.Emit.Haskell.render(supply_book, supply_path)
      assert {:ok, _} = Muro.Emit.Rust.render(Muro.Grade.erase_book(supply_emitted), "supply")
    end)
  end

  test "Words, Lexer, LSP Analyze, and Check Report integrate cleanly with quotient declarations" do
    by_word = Map.new(Words.entries(), &{&1["word"], &1})

    assert by_word["quotient"] == %{
             "word" => "quotient",
             "kind" => "declaration",
             "lexer" => true,
             "contexts" => ["book-entry", "declaration"]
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

    refute Map.has_key?(defs_by_name, "BagH-raw")
    refute Map.has_key?(defs_by_name, "CMon--eval")
  end
end
