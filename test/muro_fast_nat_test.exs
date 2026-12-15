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
    {us, v} = :timer.tc(fn -> mod.enclose(arg, 0) end)
    assert v == {:pt, {:rq, :posS, @pow8, 0}}
    assert us < 5_000_000, "enclose took #{us} µs"
  end

  # `times` calls `plus`. A book that keeps the standard `times` body and
  # redefines `plus` is not the pinned product: the clauses of that
  # `plus` decide the result.
  test "times reduces by its clauses when plus is not the pinned plus" do
    body = times_body() <> "\n" <> bad_plus()

    assert check(body <> "def ok : evidence {times 3 4 ≡ 0 : Nat} := refl\n") == :ok

    assert {:error, _} =
             check(body <> "def bad : evidence {times 3 4 ≡ 12 : Nat} := refl\n")
  end

  test "quot reduces by its clauses when quotGo is not the pinned helper" do
    body = bad_quot()

    assert check(body <> "def ok : evidence {quot 10 3 ≡ 7 : Nat} := refl\n") == :ok

    assert {:error, _} =
             check(body <> "def bad : evidence {quot 10 3 ≡ 3 : Nat} := refl\n")
  end

  test "rem reduces by its clauses when remGo is not the pinned helper" do
    body = bad_rem()

    assert check(body <> "def ok : evidence {rem 10 3 ≡ 7 : Nat} := refl\n") == :ok

    assert {:error, _} =
             check(body <> "def bad : evidence {rem 10 3 ≡ 1 : Nat} := refl\n")
  end

  test "an imported plus is the plus times calls" do
    dir = tmp!()
    File.write!(Path.join(dir, "plus0.muro"), bad_plus())

    use = """
    import "plus0.muro"
    #{times_body()}
    def ok : evidence {times 3 4 ≡ 0 : Nat} := refl
    """

    assert check_at(dir, "use.muro", use) == :ok

    assert {:error, _} =
             check_at(dir, "bad.muro", """
             import "plus0.muro"
             #{times_body()}
             def bad : evidence {times 3 4 ≡ 12 : Nat} := refl
             """)
  end

  test "an imported times calls the plus of the importing book" do
    dir = tmp!()
    File.write!(Path.join(dir, "times0.muro"), times_body())

    assert check_at(dir, "use.muro", """
           #{bad_plus()}
           import "times0.muro"
           def ok : evidence {times 3 4 ≡ 0 : Nat} := refl
           """) == :ok

    assert check_at(dir, "std.muro", """
           import "times0.muro"
           def ok : evidence {times 3 4 ≡ 12 : Nat} := refl
           """) == :ok
  end

  test "an evidence or spec copy of plus stays stuck under normalize" do
    assert {:ok, {:nat, 5}} = normalize_plus("run")
    assert {:ok, {:app, _, _}} = normalize_plus("evidence")
    assert {:ok, {:app, _, _}} = normalize_plus("spec")
  end

  test "the standard quot and rem are the host quotient and remainder" do
    assert check("""
           #{standard_div()}
           def q : evidence {quot 10 3 ≡ 3 : Nat} := refl
           def r : evidence {rem 10 3 ≡ 1 : Nat} := refl
           """) == :ok
  end

  defp normalize_plus(mode) do
    assert {:ok, named} =
             Muro.Parser.parse("""
             def plus : #{mode} Π (n : Nat) → Π (m : Nat) → Nat :=
               λ (n : Nat) → λ (m : Nat) →
                 match n motive (λ _ → Nat)
                   | 0 => m
                   | suc np => suc(plus np m)
             def five : #{mode} Nat := plus 2 3
             """)

    book = Muro.Prelude.for_check(named)
    assert {:ok, db} = Muro.Ast.book_to_db(book)
    five = Enum.find(db, &(Map.get(&1, :name) == "five"))
    Muro.Check.normalize(db, five.body)
  end

  defp check(text), do: check_at(tmp!(), "eq.muro", text)

  defp check_at(dir, name, text) do
    path = Path.join(dir, name)
    File.write!(path, text)
    Muro.check_file(path)
  end

  defp tmp! do
    dir = Path.join(System.tmp_dir!(), "muro-fast-nat-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    dir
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

  defp standard_div, do: quot_rem()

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
