Code.require_file("emit_examples.exs", __DIR__)

defmodule Muro.QuotientSugarTest do
  use ExUnit.Case, async: false

  alias Muro.{Agree, Lexer, Load, Prelude, Words}
  alias Muro.Check.Report
  alias Muro.Lsp.{Analyze, Position}

  defp with_temp_muro(stem, src, fun) do
    rel =
      Path.join([
        "test",
        "fixtures",
        "_tmp_#{stem}_#{System.unique_integer([:positive])}.muro"
      ])

    File.write!(rel, src)

    try do
      fun.(rel)
    after
      File.rm(rel)
    end
  end

  test "examples/quotient_algebra.muro checks with zero axioms, agrees with Agda, and runs batchSum" do
    path = "examples/quotient_algebra.muro"
    assert {:ok, _book} = Load.file(path)
    assert {:ok, survey} = Load.survey(path)
    assert survey.outcome == :accepted
    assert survey.axioms == []

    assert {:ok, out} = Agree.run(paths: [path], jobs: 1)
    assert out =~ "accept examples/quotient_algebra.muro"
    assert out =~ "0 mismatch, 0 bad"

    assert {:ok, "12"} = Muro.Run.eval(path, "batchSum", ["3", "4", "5"])
  end

  test "Form A works standalone without std:path.muro, including parameterized quotients and hygiene" do
    # Intentionally uses parameter names C, D to exercise binder hygiene against internal binders.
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
    """

    with_temp_muro("form_a_standalone", src, fn rel ->
      assert {:ok, _} = Load.file(rel)
      assert {:ok, out} = Agree.run(paths: [rel], jobs: 1)
      assert out =~ "accept #{rel}"
      assert out =~ "0 mismatch, 0 bad"
    end)
  end

  test "Form B handles nullary equations, ternary recursive constructors, idempotence, and explicit path targets" do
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
    """

    with_temp_muro("form_b_ternary_idem", src, fn rel ->
      assert {:ok, _} = Load.file(rel)
      assert {:ok, out} = Agree.run(paths: [rel], jobs: 1)
      assert out =~ "accept #{rel}"
      assert out =~ "0 mismatch, 0 bad"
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

    with_temp_muro("form_b_dep_and_finset", src, fn rel ->
      assert {:ok, loaded} = Load.file(rel)
      assert {:ok, out} = Agree.run(paths: [rel], jobs: 1)
      assert out =~ "accept #{rel}"
      assert out =~ "0 mismatch, 0 bad"

      idem_decl = Enum.find(loaded, &(Map.get(&1, :name) == "idem"))
      assert Muro.Print.term(idem_decl.type) =~ "(n : Nat)"
      assert Muro.Print.term(idem_decl.type) =~ "(b : "
    end)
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
      with_temp_muro("wall_#{label}", src, fn rel ->
        assert {:error, _msg} = Load.file(rel)
        assert {:ok, out} = Agree.run(paths: [rel], jobs: 1)
        assert out =~ "refuse #{rel}"
        assert out =~ "0 mismatch, 0 bad"
      end)
    end
  end

  test "parser and expander report clear diagnostics on malformed quotient declarations" do
    bad_cases = [
      {"missing_slash",
       """
       def R : spec Nat → Nat → Type := λ (a : Nat) → λ (b : Nat) → {a ≡ b : Nat}
       quotient Q := Nat R
       """, "expected / after quotient carrier"},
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
      {"internal_prefix_ctor",
       """
       quotient Q : Type where
         zQ : Q
         Q--eval : Q
       """, "collides with generated definition Q--eval"},
      {"raw_ctor_collision",
       """
       quotient Q : Type where
         foo : Q
         foo-raw : Q
       """, "collides with generated raw constructor foo-raw"},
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
      {"dup_inline_and_clause_doc",
       """
       quotient Q : Type where
         zQ : Q doc "inline"
       doc zQ "clause"
       """, "doc zQ: this name already has a doc"},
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
        with_temp_muro("ok_#{label}", src, fn rel ->
          assert {:ok, _} = Load.file(rel)
        end)
      else
        with_temp_muro("bad_#{label}", src, fn rel ->
          assert {:error, msg} = Load.file(rel)
          assert msg =~ expected
        end)
      end
    end
  end

  test "Prelude.for_emit strips Form B raw carrier and multi-backend emission leaves zero quotient residue" do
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

    # Erased `Q-raw` parameter/argument in `run` is still stripped by `Prelude.for_emit/1`.
    erased_raw_src = """
    quotient EraQ : Type where
      zEra : EraQ
      sEra : EraQ → EraQ
      eqEra : Π (x : EraQ) → {sEra x ≡ x : EraQ}

    def ignoreRaw : run Π (-r : EraQ-raw) → Nat :=
      λ (-r : EraQ-raw) → 0

    def runIgnoreRaw : run Nat := ignoreRaw zEra-raw
    """

    with_temp_muro("erased_raw_strip", erased_raw_src, fn rel ->
      assert {:ok, book} = Load.file(rel)
      emitted = Prelude.for_emit(book)
      refute Enum.any?(emitted, &(Map.get(&1, :name) == "EraQ-raw"))
    end)

    # Transitive `Q-raw` dependency via a live `data` wrapper is retained so emitters stay well-typed.
    wrapped_raw_src = """
    quotient WrapQ : Type where
      zW : WrapQ
      sW : WrapQ → WrapQ
      eqW : Π (x : WrapQ) → {sW x ≡ x : WrapQ}

    data BoxRaw : Type where
      boxRaw : WrapQ-raw → BoxRaw

    def unboxTag : run Π (b : BoxRaw) → Nat :=
      λ (b : BoxRaw) →
        match b motive (λ (_ : BoxRaw) → Nat)
          | boxRaw _ => 1
    """

    with_temp_muro("wrapped_raw_keep", wrapped_raw_src, fn rel ->
      assert {:ok, book} = Load.file(rel)
      emitted = Prelude.for_emit(book)
      assert Enum.any?(emitted, &(Map.get(&1, :name) == "WrapQ-raw"))
      assert {:ok, _} = Muro.Emit.Haskell.render(book, "WrapRaw")
      assert {:ok, _} = Muro.Emit.Rust.render(book, "wrap_raw")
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

    cmon_children = Enum.map(sym_by_name["CMon"]["children"], & &1["name"])
    assert cmon_children == ["zeroM", "ofNat", "addM", "addM-zeroL", "addM-comm", "addM-assoc"]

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

    # Go-to-definition on Form A `Mod2-rec` resolves to `Mod2` (not the `quotient` keyword).
    {rec_call_off, _} = :binary.match(src, "Mod2-rec Nat")
    rec_pos = Position.byte_to_lsp(src, rec_call_off + 1, analysis.encoding)
    rec_def = Analyze.definition(analysis, rec_pos)
    rec_s = Position.lsp_to_byte(src, rec_def["range"]["start"], analysis.encoding)
    rec_e = Position.lsp_to_byte(src, rec_def["range"]["end"], analysis.encoding)
    assert binary_part(src, rec_s, rec_e - rec_s) == "Mod2"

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
