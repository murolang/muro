defmodule Muro.LeFastTest do
  use ExUnit.Case, async: true

  test "Le on large closed numerals and unix timestamps checks at default fuel" do
    src = """
    import "std:le.muro"

    data Span : Type where
      span : Π (start : Nat) → Π (stop : Nat) → Π (ord : Le (suc start) stop) → Span

    def row1000 : run Span := span 1000 2000 tt
    def rowTs : run Span := span 1700000000 1700003600 tt
    def rowEq : evidence Le 1700000000 1700000000 := tt
    def rowPlus : evidence Le (plus 1700000000 1) 1700003600 := tt
    def rowLen : evidence Le 1 (strLen "hello") := tt
    """

    assert :ok = check_src(src)
  end

  test "false Le on unix timestamps fails immediately at default fuel" do
    src = """
    import "std:le.muro"

    data Span : Type where
      span : Π (start : Nat) → Π (stop : Nat) → Π (ord : Le (suc start) stop) → Span

    def badTs : run Span := span 1700003600 1700000000 tt
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "Empty"
    refute msg =~ "out of fuel"
  end

  test "compare and CompareAt on unix timestamps check at default fuel" do
    src = """
    import "std:ord.muro"

    def cmpTs : evidence {compare 1700000000 1700003600 ≡ lt : Ordering} := refl
    def cmpAt : evidence CompareAt 1700000000 1700003600 (compare 1700000000 1700003600) := tt
    """

    assert :ok = check_src(src)
  end

  # Closing `sum n` builds a successor spine and leaves the recursive
  # call at its tail. The old `Le` walk missed that call and retried the
  # spine on every peel, so the fuel depth was `3n + 6`. `n = 200` needed
  # 606. One less still closes once the tail call is reduced on the first step.
  test "Le over a user-defined recursive run closes inside the old fuel bound" do
    n = 200
    fuel = 3 * n + 5

    src = """
    import "std:le.muro"

    def sum : run Π (a : Nat) → Π (b : Nat) → Nat :=
      λ (a : Nat) → λ (b : Nat) →
        match a motive (λ _ → Nat)
          | 0 => b
          | suc p => sum p (suc b)

    def thousand-times : run Π (k : Nat) → Nat :=
      λ (k : Nat) →
        match k motive (λ _ → Nat)
          | 0 => 0
          | suc j => sum #{n} (thousand-times j)

    def direct : evidence Le (sum 40 2) 42 := tt
    def slow : evidence Le (thousand-times 1) (max #{n} #{n}) := tt
    """

    assert :ok = check_src(src, fuel: fuel)

    false_src = """
    import "std:le.muro"

    def sum : run Π (a : Nat) → Π (b : Nat) → Nat :=
      λ (a : Nat) → λ (b : Nat) →
        match a motive (λ _ → Nat)
          | 0 => b
          | suc p => sum p (suc b)

    def thousand-times : run Π (k : Nat) → Nat :=
      λ (k : Nat) →
        match k motive (λ _ → Nat)
          | 0 => 0
          | suc j => sum #{n} (thousand-times j)

    def over : evidence Le (suc (thousand-times 1)) (max #{n} #{n}) := tt
    """

    assert {:error, msg} = check_src(false_src, fuel: fuel)
    assert msg =~ "Empty"
    refute msg =~ "out of fuel"
  end

  test "an open user run on the left of Le is not decided by the fast path" do
    src = """
    import "std:le.muro"

    def sum : run Π (a : Nat) → Π (b : Nat) → Nat :=
      λ (a : Nat) → λ (b : Nat) →
        match a motive (λ _ → Nat)
          | 0 => b
          | suc p => sum p (suc b)

    def leSum : evidence Π (n : Nat) → Le (sum 0 n) (suc n) :=
      λ (n : Nat) → tt
    """

    assert {:error, msg} = check_src(src)
    refute msg =~ "out of fuel"
  end

  # `plus` of a numeral and an open term is one successor whose tail is
  # `plus` again. Stepping that miss walks the whole chain, misses, and
  # repeats the walk on every peel. At 640 that stepped walk took more
  # than a second. A pinned miss returns at once, so this check stays
  # under a second. `max`, `min`, and `minus` keep that immediate miss too.
  test "an open pinned Nat run on Le misses without walking the numeral" do
    n = 640

    src = """
    import "std:le.muro"

    def openPlus : evidence Π (x : Nat) → Le (plus #{n} x) (plus #{n} x) :=
      λ (x : Nat) → tt
    def openMax : evidence Π (x : Nat) → Le (max #{n} x) (max #{n} x) :=
      λ (x : Nat) → tt
    def openMin : evidence Π (x : Nat) → Le (min #{n} x) (min #{n} x) :=
      λ (x : Nat) → tt
    def openMinus : evidence Π (x : Nat) → Le (minus #{n} x) (minus #{n} x) :=
      λ (x : Nat) → tt
    """

    {us, {:error, msg}} = :timer.tc(fn -> check_src(src) end)
    assert msg =~ "cannot convert Unit"
    assert msg =~ "match plus 0 x"
    assert msg =~ "match max #{n} x"
    assert msg =~ "match min #{n} x"
    assert msg =~ "match minus #{n} x"
    refute msg =~ "out of fuel"
    assert us < 1_000_000, "open pinned Le took #{us} us"
  end

  # `sum 80 0` is 80, so the inequality is true. Fuel 15 is below the
  # one-walk floor: the same term checks at the default fuel.
  test "a true user run Le below the fuel floor stays out of fuel" do
    src = """
    import "std:le.muro"

    #{sum_def()}
    def closed : evidence Le (sum 80 0) 80 := tt
    """

    assert {:error, msg} = check_src(src, fuel: 15)
    assert msg =~ "out of fuel"
    assert :ok = check_src(src)
  end

  # Fuel 800 cannot build `burn 400`. `times`, `quot`, and `rem` of a
  # closed zero still close, because that zero is not forced.
  test "times, quot, and rem of a closed zero skip a large other argument" do
    head = """
    import "std:le.muro"
    import "std:word.muro"

    def burn : run Π (n : Nat) → Π (acc : Nat) → Nat :=
      λ (n : Nat) → λ (acc : Nat) →
        match n motive (λ _ → Nat)
          | 0 => acc
          | suc p => burn p (suc acc)
    """

    assert {:error, msg} =
             check_src(head <> "def forced : evidence Le (burn 400 0) 400 := tt\n", fuel: 800)

    assert msg =~ "out of fuel"

    zeros =
      head <>
        """
        def timesZero : evidence Le (times (burn 400 0) 0) 0 := tt
        def quotZero : evidence Le (quot (burn 400 0) 0) 0 := tt
        def remZero : evidence Le (rem (burn 400 0) 0) 0 := tt
        """

    assert :ok = check_src(zeros, fuel: 800)
  end

  test "a user run on the right of Le closes" do
    accept = """
    import "std:le.muro"

    #{sum_def()}
    def ok : evidence Le 42 (sum 40 2) := tt
    """

    assert :ok = check_src(accept)

    reject = """
    import "std:le.muro"

    #{sum_def()}
    def bad : evidence Le 43 (sum 40 2) := tt
    """

    assert {:error, msg} = check_src(reject)
    assert msg =~ "Empty"
    refute msg =~ "out of fuel"
  end

  test "user runs on both sides of Le close" do
    accept = """
    import "std:le.muro"

    #{sum_def()}
    def ok : evidence Le (sum 10 1) (sum 4 8) := tt
    """

    assert :ok = check_src(accept)

    reject = """
    import "std:le.muro"

    #{sum_def()}
    def bad : evidence Le (sum 10 5) (sum 4 8) := tt
    """

    assert {:error, msg} = check_src(reject)
    assert msg =~ "Empty"
    refute msg =~ "out of fuel"
  end

  test "open Le falls back to ordinary reduction and shadowed Le is not fast-pathed" do
    open_src = """
    import "std:le.muro"

    def zeroLe : evidence Π (n : Nat) → Le 0 n := λ (n : Nat) → tt
    def notSucZero : evidence Π (n : Nat) → Le (suc n) 0 → Empty :=
      λ (n : Nat) → λ (h : Le (suc n) 0) → h
    """

    assert :ok = check_src(open_src)

    shadowed_src = """
    def Le : spec Π (m : Nat) → Π (n : Nat) → Type :=
      λ (m : Nat) → λ (n : Nat) → Empty

    def nope : evidence Le 0 1 := tt
    """

    assert {:error, msg} = check_src(shadowed_src)
    assert msg =~ "Empty"
  end

  defp sum_def do
    """
    def sum : run Π (a : Nat) → Π (b : Nat) → Nat :=
      λ (a : Nat) → λ (b : Nat) →
        match a motive (λ _ → Nat)
          | 0 => b
          | suc p => sum p (suc b)
    """
  end

  defp check_src(src, opts \\ []) do
    dir = Path.join(System.tmp_dir!(), "muro_le_fast_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    path = Path.join(dir, "book.muro")
    File.write!(path, src)

    try do
      Muro.check_file(path, opts)
    after
      File.rm_rf!(dir)
    end
  end
end
