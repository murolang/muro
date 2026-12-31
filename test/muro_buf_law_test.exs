defmodule Muro.BufLawTest do
  use ExUnit.Case, async: true

  defp check_with_le(src) do
    dir = Path.join(System.tmp_dir!(), "muro_blaw_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, "book.muro")
    File.write!(path, src)
    Muro.check_file(path)
  end

  test "all 10 blaw buffer laws check with zero axioms and zero holes" do
    src = """
    import "std:le.muro"

    def len-pair-u64 : evidence Π (-b : Buf U64) → {bufLen b ≡ (fst (bufLen b), b) : U64 × Buf U64} :=
      λ (-b : Buf U64) → blaw

    def get-pair-u64 : evidence Π (-b : Buf U64) → Π (-i : U64) → {bufGet b i ≡ (fst (bufGet b i), b) : Opt U64 × Buf U64} :=
      λ (-b : Buf U64) → λ (-i : U64) → blaw

    def get-pair-u8 : evidence Π (-b : Buf U8) → Π (-i : U64) → {bufGet b i ≡ (fst (bufGet b i), b) : Opt U8 × Buf U8} :=
      λ (-b : Buf U8) → λ (-i : U64) → blaw

    def swap-eq-u64 : evidence Π (-b : Buf U64) → Π (-i : U64) → Π (-v : U64) →
        {bufSwap b i v ≡ (fst (bufGet b i), bufSet b i v) : Opt U64 × Buf U64} :=
      λ (-b : Buf U64) → λ (-i : U64) → λ (-v : U64) → blaw

    def len-set-u64 : evidence Π (-b : Buf U64) → Π (-i : U64) → Π (-v : U64) →
        {fst (bufLen (bufSet b i v)) ≡ fst (bufLen b) : U64} :=
      λ (-b : Buf U64) → λ (-i : U64) → λ (-v : U64) → blaw

    def get-set-same-u64 : evidence Π (-b : Buf U64) → Π (-i : U64) → Π (-v : U64) →
        Π (_ : Le (suc (toNat i)) (toNat (fst (bufLen b)))) →
        {fst (bufGet (bufSet b i v) i) ≡ wsome v : Opt U64} :=
      λ (-b : Buf U64) → λ (-i : U64) → λ (-v : U64) → blaw

    def get-set-other-u64 : evidence Π (-b : Buf U64) → Π (-i : U64) → Π (-j : U64) → Π (-v : U64) →
        Π (_ : {toNat i ≡ toNat j : Nat} → Empty) →
        {fst (bufGet (bufSet b i v) j) ≡ fst (bufGet b j) : Opt U64} :=
      λ (-b : Buf U64) → λ (-i : U64) → λ (-j : U64) → λ (-v : U64) → blaw

    def get-idx-cong-u64 : evidence Π (-b : Buf U64) → Π (-i : U64) → Π (-j : U64) →
        Π (_ : {toNat i ≡ toNat j : Nat}) →
        {fst (bufGet b i) ≡ fst (bufGet b j) : Opt U64} :=
      λ (-b : Buf U64) → λ (-i : U64) → λ (-j : U64) → blaw

    def get-oob-u64 : evidence Π (-b : Buf U64) → Π (-i : U64) →
        Π (_ : Le (toNat (fst (bufLen b))) (toNat i)) →
        {fst (bufGet b i) ≡ wnone : Opt U64} :=
      λ (-b : Buf U64) → λ (-i : U64) → blaw

    def set-oob-u64 : evidence Π (-b : Buf U64) → Π (-i : U64) → Π (-v : U64) →
        Π (_ : Le (toNat (fst (bufLen b))) (toNat i)) →
        {bufSet b i v ≡ b : Buf U64} :=
      λ (-b : Buf U64) → λ (-i : U64) → λ (-v : U64) → blaw

    def withBuf-elim-u64 : evidence
        Π (-n : U64) → Π (-init : U64) →
        Π (-f : Π (b : Buf U64) → U64) →
        Π (-P : U64 → Type) →
        Π (_ : Π (-b : Buf U64) →
               Π (_ : {fst (bufLen b) ≡ n : U64}) →
               Π (_ : Π (+i : U64) → Π (_ : Le (suc (toNat i)) (toNat n)) →
                      {fst (bufGet b i) ≡ wsome init : Opt U64}) →
               P (f b)) →
        P (withBuf U64 n init U64 f) :=
      λ (-n : U64) → λ (-init : U64) → λ (-f : Π (b : Buf U64) → U64) → blaw

    def read-init : run Π (+n : U64) → Π (+v : U64) → U64 :=
      λ (+n : U64) → λ (+v : U64) →
        withBuf U64 n v U64 (λ (b : Buf U64) →
          let (opt, _b1) = bufGet b (toU64 0) in
          match opt motive (λ _ → U64)
            | wsome x => x
            | wnone => toU64 0)

    def read-init-pos : evidence
        Π (+n : U64) → Π (+v : U64) →
        Π (_ : Le (suc 0) (toNat n)) →
        {read-init n v ≡ v : U64} :=
      λ (+n : U64) → λ (+v : U64) → λ (hn : Le (suc 0) (toNat n)) →
        withBuf-elim-u64 n v
          (λ (b : Buf U64) →
            let (opt, _b1) = bufGet b (toU64 0) in
            match opt motive (λ _ → U64)
              | wsome x => x
              | wnone => toU64 0)
          (λ (res : U64) → {res ≡ v : U64})
          (λ (-b : Buf U64) →
           λ (_hLen : {fst (bufLen b) ≡ n : U64}) →
           λ (hGet : Π (+i : U64) → Π (_ : Le (suc (toNat i)) (toNat n)) → {fst (bufGet b i) ≡ wsome v : Opt U64}) →
             rewrite (get-pair-u64 b (toU64 0))
               motive (λ p →
                 {(let (opt, _b1) = p in
                   match opt motive (λ _ → U64)
                     | wsome x => x
                     | wnone => toU64 0) ≡ v : U64}) in
             rewrite (hGet (toU64 0) hn)
               motive (λ o →
                 {(match o motive (λ _ → U64)
                     | wsome x => x
                     | wnone => toU64 0) ≡ v : U64}) in
             refl)
    """

    assert :ok = check_with_le(src)
    assert Muro.Check.axiom_lines() == []
  end

  test "blaw refuses run mode, inference, bogus equations, and non-standard Le" do
    assert {:error, msg} =
             check_with_le("""
             def bad : run U64 := blaw
             """)

    assert msg =~ "no promotion: blaw in run mode"

    assert {:error, msg} =
             check_with_le("""
             def bad : evidence Nat := blaw 0
             """)

    assert msg =~ "blaw requires an expected type"

    assert {:error, msg} =
             check_with_le("""
             import "std:le.muro"
             def bad : evidence Π (-b : Buf U64) → Π (-i : U64) → Π (-v : U64) →
                 {fst (bufGet (bufSet b i v) i) ≡ wsome v : Opt U64} :=
               λ (-b : Buf U64) → λ (-i : U64) → λ (-v : U64) → blaw
             """)

    assert msg =~ "blaw accepts"

    assert {:error, msg} =
             check_with_le("""
             def Le : spec Π (a : Nat) → Π (b : Nat) → Type :=
               λ (_ : Nat) → λ (_ : Nat) → Unit

             def bad : evidence Π (-b : Buf U64) → Π (-i : U64) → Π (-v : U64) →
                 Π (_ : Le (suc (toNat i)) (toNat (fst (bufLen b)))) →
                 {fst (bufGet (bufSet b i v) i) ≡ wsome v : Opt U64} :=
               λ (-b : Buf U64) → λ (-i : U64) → λ (-v : U64) → blaw
             """)

    assert msg =~ "blaw expected the standard definition of Le"
  end

  test "withBuf-elim refuses unsound binder-shift attempts through nested hcom and coe" do
    # Exact reproduction of the 4-nested hcom soundness exploit: every occurrence
    # of u in f2 sits under 4 hcom binders (de Bruijn index 6 while naive unshift
    # kept cutoff 4), so broken unshift shifted u down to w and proved
    # {toU64 0 ≡ toU64 1 : U64} and Empty.
    nest_hcom = fn var ->
      Enum.reduce(1..4, var, fn _, acc ->
        "(hcom i0 i0 (λ (_ : I) → U64) i0 (λ (_ : I) → #{acc}) (λ (_ : I) → #{acc}) (λ (_ : I) → #{acc}))"
      end)
    end

    assert {:error, msg} =
             check_with_le("""
             import "std:le.muro"

             def bad-hcom-local : evidence
                 Π (-P : U64 → Type) →
                 Π (_ : Π (-b : Buf U64) →
                        Π (_ : {fst (bufLen b) ≡ toU64 1 : U64}) →
                        Π (_ : Π (+i : U64) → Π (_ : Le (suc (toNat i)) (toNat (toU64 1))) →
                               {fst (bufGet b i) ≡ wsome (toU64 0) : Opt U64}) →
                        P ((λ (_ : Buf U64) →
                             (λ (+u : U64) → λ (+v : U64) → λ (+w : U64) → #{nest_hcom.("w")})
                               (toU64 0) (toU64 1) (toU64 1)) b)) →
                 P (withBuf U64 (toU64 1) (toU64 0) U64
                      (λ (_ : Buf U64) →
                        (λ (+u : U64) → λ (+v : U64) → λ (+w : U64) → #{nest_hcom.("u")})
                          (toU64 0) (toU64 1) (toU64 1))) :=
               blaw
             """)

    assert msg =~ "blaw accepts"

    # 4 nested coe type-family binders inside f2 must not shift local variable u down to w.
    assert {:error, msg} =
             check_with_le("""
             import "std:le.muro"

             def bad-coe : evidence
                 Π (-P : Nat → Type) →
                 Π (_ : Π (-b : Buf U64) →
                        Π (_ : {fst (bufLen b) ≡ toU64 1 : U64}) →
                        Π (_ : Π (+i : U64) → Π (_ : Le (suc (toNat i)) (toNat (toU64 1))) →
                               {fst (bufGet b i) ≡ wsome (toU64 0) : Opt U64}) →
                        P ((λ (_ : Buf U64) →
                             (λ (+u : Nat) → λ (+v : Nat) → λ (+w : Nat) →
                               coe i0 i0 (λ (_ : I) →
                                 {coe i0 i0 (λ (_ : I) →
                                   {coe i0 i0 (λ (_ : I) →
                                     {coe i0 i0 (λ (_ : I) → {w ≡ w : (_ : I) → Nat}) (λ (_ : I) → w) @ i0 ≡ w : (_ : I) → Nat})
                                     (λ (_ : I) → w) @ i0 ≡ w : (_ : I) → Nat})
                                   (λ (_ : I) → w) @ i0 ≡ w : (_ : I) → Nat})
                                 (λ (_ : I) → w) @ i0)
                               0 1 1) b)) →
                 P (withBuf U64 (toU64 1) (toU64 0) Nat
                      (λ (_ : Buf U64) →
                        (λ (+u : Nat) → λ (+v : Nat) → λ (+w : Nat) →
                          coe i0 i0 (λ (_ : I) →
                            {coe i0 i0 (λ (_ : I) →
                              {coe i0 i0 (λ (_ : I) →
                                {coe i0 i0 (λ (_ : I) → {u ≡ u : (_ : I) → Nat}) (λ (_ : I) → u) @ i0 ≡ u : (_ : I) → Nat})
                                (λ (_ : I) → u) @ i0 ≡ u : (_ : I) → Nat})
                              (λ (_ : I) → u) @ i0 ≡ u : (_ : I) → Nat})
                            (λ (_ : I) → u) @ i0)
                          0 1 1)) :=
               blaw
             """)

    assert msg =~ "blaw accepts"

    # Also verify directly at the AST level that a 4-nested coe type family with
    # shifted local binder u vs w is refused by Muro.BufLaw.accept/2.
    {:ok, le_src} = Muro.Std.source("le.muro")
    {:ok, le_book} = Muro.Parser.parse(le_src)
    {:ok, db_le} = Muro.Ast.book_to_db(le_book)

    nest_coe_ast = fn var_idx ->
      Enum.reduce(1..4, {:var, var_idx}, fn _, acc ->
        {:coe, :i0, :i0, "_", acc, :ze}
      end)
    end

    wrap_lam = fn body ->
      {:lam, :affine, {:bufty, {:word, {:ty, :u64}, []}}, "_",
       {:lam, :reuse, :nat, "u", {:lam, :reuse, :nat, "v", {:lam, :reuse, :nat, "w", body}}}}
    end

    u64 = {:word, {:ty, :u64}, []}
    opt_u64 = {:word, {:optk, :u64}, []}
    one = {:word, {:lit, :u64, 1}, []}
    zero = {:word, {:lit, :u64, 0}, []}

    bad_coe_goal =
      {:pi, :erased, {:pi, :affine, :nat, "_", :typ}, "P",
       {:pi, :affine,
        {:pi, :erased, {:bufty, u64}, "b",
         {:pi, :affine, {:idt, u64, {:letp, {:buflen, {:var, 0}}, {:var, 1}}, one}, "_",
          {:pi, :affine,
           {:pi, :reuse, u64, "i",
            {:pi, :affine,
             {:app, {:app, {:def, "Le"}, {:su, {:word, :ton, [{:var, 0}]}}},
              {:word, :ton, [one]}}, "_",
             {:idt, opt_u64, {:letp, {:bufget, {:var, 3}, {:var, 1}}, {:var, 1}},
              {:word, :some, [zero]}}}}, "_",
           {:app, {:var, 3}, {:app, wrap_lam.(nest_coe_ast.(4)), {:var, 2}}}}}}, "_",
        {:app, {:var, 1}, {:withbuf, u64, one, zero, :nat, wrap_lam.(nest_coe_ast.(6))}}}}

    assert {:error, _} = Muro.BufLaw.accept(db_le, bad_coe_goal)

    # Identical coe AST on both sides must be accepted.
    good_coe_goal =
      {:pi, :erased, {:pi, :affine, :nat, "_", :typ}, "P",
       {:pi, :affine,
        {:pi, :erased, {:bufty, u64}, "b",
         {:pi, :affine, {:idt, u64, {:letp, {:buflen, {:var, 0}}, {:var, 1}}, one}, "_",
          {:pi, :affine,
           {:pi, :reuse, u64, "i",
            {:pi, :affine,
             {:app, {:app, {:def, "Le"}, {:su, {:word, :ton, [{:var, 0}]}}},
              {:word, :ton, [one]}}, "_",
             {:idt, opt_u64, {:letp, {:bufget, {:var, 3}, {:var, 1}}, {:var, 1}},
              {:word, :some, [zero]}}}}, "_",
           {:app, {:var, 3}, {:app, wrap_lam.(nest_coe_ast.(6)), {:var, 2}}}}}}, "_",
        {:app, {:var, 1}, {:withbuf, u64, one, zero, :nat, wrap_lam.(nest_coe_ast.(6))}}}}

    assert :ok = Muro.BufLaw.accept(db_le, good_coe_goal)
  end

  test "withBuf-elim handles WBool match, coe, and hcom without crashing and rejects mismatches" do
    # Valid withBuf-elim whose callback uses WBool match (previously crashed with FunctionClauseError),
    # coe, and hcom.
    assert :ok =
             check_with_le("""
             import "std:le.muro"

             def elim-mwbool : evidence
                 Π (-P : U64 → Type) →
                 Π (_ : Π (-b : Buf U64) →
                        Π (_ : {fst (bufLen b) ≡ toU64 1 : U64}) →
                        Π (_ : Π (+i : U64) → Π (_ : Le (suc (toNat i)) (toNat (toU64 1))) →
                               {fst (bufGet b i) ≡ wsome (toU64 0) : Opt U64}) →
                        P ((λ (_ : Buf U64) →
                             match wtrue motive (λ _ → U64)
                               | wtrue => toU64 0
                               | wfalse => toU64 1) b)) →
                 P (withBuf U64 (toU64 1) (toU64 0) U64
                      (λ (_ : Buf U64) →
                        match wtrue motive (λ _ → U64)
                          | wtrue => toU64 0
                          | wfalse => toU64 1)) :=
               blaw

             def elim-coe-hcom : evidence
                 Π (+x : Nat) →
                 Π (-P : Nat → Type) →
                 Π (_ : Π (-b : Buf U64) →
                        Π (_ : {fst (bufLen b) ≡ toU64 1 : U64}) →
                        Π (_ : Π (+i : U64) → Π (_ : Le (suc (toNat i)) (toNat (toU64 1))) →
                               {fst (bufGet b i) ≡ wsome (toU64 0) : Opt U64}) →
                        P ((λ (_ : Buf U64) →
                             coe i0 i0 (λ (_ : I) → Nat)
                               (hcom i0 i0 (λ (_ : I) → Nat) i0
                                 (λ (_ : I) → x) (λ (_ : I) → x) (λ (_ : I) → x))) b)) →
                 P (withBuf U64 (toU64 1) (toU64 0) Nat
                      (λ (_ : Buf U64) →
                        coe i0 i0 (λ (_ : I) → Nat)
                          (hcom i0 i0 (λ (_ : I) → Nat) i0
                            (λ (_ : I) → x) (λ (_ : I) → x) (λ (_ : I) → x)))) :=
               λ (+x : Nat) → blaw
             """)

    assert Muro.Check.axiom_lines() == []

    # Mismatched WBool branch must be refused cleanly, not crash.
    assert {:error, msg} =
             check_with_le("""
             import "std:le.muro"

             def bad-mwbool : evidence
                 Π (-P : U64 → Type) →
                 Π (_ : Π (-b : Buf U64) →
                        Π (_ : {fst (bufLen b) ≡ toU64 1 : U64}) →
                        Π (_ : Π (+i : U64) → Π (_ : Le (suc (toNat i)) (toNat (toU64 1))) →
                               {fst (bufGet b i) ≡ wsome (toU64 0) : Opt U64}) →
                        P ((λ (_ : Buf U64) →
                             match wtrue motive (λ _ → U64)
                               | wtrue => toU64 1
                               | wfalse => toU64 0) b)) →
                 P (withBuf U64 (toU64 1) (toU64 0) U64
                      (λ (_ : Buf U64) →
                        match wtrue motive (λ _ → U64)
                          | wtrue => toU64 0
                          | wfalse => toU64 1)) :=
               blaw
             """)

    assert msg =~ "blaw accepts"
  end
end
