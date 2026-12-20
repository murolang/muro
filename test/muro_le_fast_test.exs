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

  defp check_src(src) do
    dir = Path.join(System.tmp_dir!(), "muro_le_fast_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    path = Path.join(dir, "book.muro")
    File.write!(path, src)

    try do
      Muro.check_file(path)
    after
      File.rm_rf!(dir)
    end
  end
end
