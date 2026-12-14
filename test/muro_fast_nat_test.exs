defmodule Muro.FastNatTest do
  use ExUnit.Case, async: false

  # 33096^8. The enclosure of powE (litE (rq posS 33096 0)) 8 is this
  # integer over denominator 1, which the rational stores as 0.
  @pow8 1_439_474_789_212_538_429_291_115_400_277_262_336
  @sq 1_095_345_216

  @tag timeout: 180_000
  test "a closed power, quotient, remainder, and comparison check at the default fuel" do
    path =
      write!("""
      import "std:ord.muro"
      import "std:word.muro"
      def prod : evidence {times 33096 (times 33096 (times 33096 (times 33096 (times 33096 (times 33096 (times 33096 33096)))))) ≡ #{@pow8} : Nat} := refl
      def q : evidence {quot (times 33096 33096) 13 ≡ 84257324 : Nat} := refl
      def r : evidence {rem (times 33096 33096) 7 ≡ 0 : Nat} := refl
      def z : evidence {quot #{@pow8} 0 ≡ 0 : Nat} := refl
      def c : evidence {compare #{@pow8} #{@pow8} ≡ eq : Ordering} := refl
      """)

    {us, res} = :timer.tc(fn -> Muro.check_file(path) end)
    assert res == :ok
    assert us < 5_000_000, "check took #{us} µs"
  end

  @tag timeout: 180_000
  test "times of 10^8 by 10^8 is the integer product" do
    mod =
      compile!("""
      def times : run Π (+n : Nat) → Π (m : Nat) → Nat :=
        λ (+n : Nat) → λ (m : Nat) →
          match m motive (λ _ → Nat)
            | 0 => 0
            | suc mp => plus n (times n mp)
      """)

    {us, v} = :timer.tc(fn -> mod.times(100_000_000, 100_000_000) end)
    assert v == 10_000_000_000_000_000
    assert us < 2_000_000, "times took #{us} µs"
    assert mod.times(@sq, 0) == 0
    assert mod.quot(@sq, 13) == 84_257_324
    assert mod.rem(@sq, 7) == 0
    assert mod.quot(@pow8, 0) == 0
    assert mod.rem(5, 0) == 0
  end

  @tag timeout: 180_000
  test "enclose of 33096 to the eighth is that point, in well under a second" do
    path = Path.expand("../examples/exact_reals.muro", __DIR__)
    assert Muro.check_file(path) == :ok
    mod = Module.concat(Muro, "FastNatExact#{System.unique_integer([:positive])}")
    assert {:ok, src} = Muro.emit_file(path, mod)
    [{^mod, _}] = Code.compile_string(src)

    arg = {:powE, {:litE, {:rq, :posS, 33096, 0}}, 8}
    {us, v} = :timer.tc(fn -> mod.enclose(arg) end)
    assert v == {:pt, {:rq, :posS, @pow8, 0}}
    assert us < 5_000_000, "enclose took #{us} µs"
  end

  defp compile!(text) do
    dir = Path.join(System.tmp_dir!(), "muro-fast-nat-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    path = Path.join(dir, "probe.muro")
    File.write!(path, text <> "\n" <> quot_rem())
    assert Muro.check_file(path) == :ok
    mod = Module.concat(Muro, "FastNat#{System.unique_integer([:positive])}")
    assert {:ok, src} = Muro.emit_file(path, mod)
    [{^mod, _}] = Code.compile_string(src)
    mod
  end

  defp quot_rem do
    """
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
    """
  end

  defp write!(text) do
    dir = Path.join(System.tmp_dir!(), "muro-fast-nat-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    path = Path.join(dir, "eq.muro")
    File.write!(path, text)
    path
  end
end
