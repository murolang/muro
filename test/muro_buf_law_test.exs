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
end
