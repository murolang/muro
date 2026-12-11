defmodule Muro.CtorInferTest do
  use ExUnit.Case, async: true

  # A bare constructor is inferred only when its data type has no
  # parameters and no indices and the closed constructor type converts
  # to that data type. Bool's true and false are that case. A parameter
  # or a field leaves the constructor type a Π or an application, and
  # inference still reports the same message.

  test "a match on true checks, including a constructor substituted into a parameter" do
    assert check(positive()) == :ok
  end

  test "an ambiguous constructor in inference position is refused" do
    assert {:error, msg} = check(ambiguous_left())
    assert msg =~ "constructor requires an expected data type"

    assert {:error, msg} = check(ambiguous_tag())
    assert msg =~ "constructor requires an expected data type"

    assert {:error, msg} = check(fieldful_bare())
    assert msg =~ "constructor requires an expected data type"

    assert {:error, msg} = check(fieldful_scrutinee())
    assert msg =~ "constructor requires an expected data type"
  end

  test "the same constructor checks when the data type is expected" do
    assert check(checked_left()) == :ok
  end

  defp check(src) do
    dir = Path.join(System.tmp_dir!(), "muro_ctor_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    path = Path.join(dir, "book.muro")
    File.write!(path, src)

    try do
      Muro.check_file(path)
    after
      File.rm_rf!(dir)
    end
  end

  defp positive do
    """
    import "std:bool.muro"
    import "std:classical.muro"

    def E2 : spec Π (r : Bool) → Type :=
      λ (r : Bool) → Either Empty (match r motive (λ _ → Type) | true => Empty | false => Unit)

    def b1 : evidence Π (u : E2 true) → Empty :=
      λ (u : E2 true) →
        match u motive (λ _ → Empty)
          | left z => z
          | right e => e

    def c : evidence Unit :=
      match true motive (λ _ → Unit)
        | true => tt
        | false => tt

    def along : evidence Π (r : Bool) → Π (u : E2 r) → E2 r :=
      λ (r : Bool) → λ (u : E2 r) →
        match u motive (λ _ → E2 r)
          | left z => left z
          | right e => right e

    def E3 : spec Π (r : Bool) → Type :=
      λ (r : Bool) →
        match r motive (λ _ → Type)
          | true => Either Empty Empty
          | false => Unit

    def e3 : evidence Π (u : E3 true) → Empty :=
      λ (u : E3 true) →
        match u motive (λ _ → Empty)
          | left z => z
          | right e => e

    def P : spec Π (r : Bool) → Type :=
      λ (r : Bool) → match r motive (λ _ → Type) | true => Empty | false => Unit

    def E2p : spec Π (r : Bool) → Type :=
      λ (r : Bool) → Either Empty (P r)

    def named : evidence Π (u : E2p true) → Empty :=
      λ (u : E2p true) →
        match u motive (λ _ → Empty)
          | left z => z
          | right e => e

    def rtrue : run Bool :=
      match true motive (λ _ → Bool)
        | true => false
        | false => true
    """
  end

  defp ambiguous_left do
    """
    import "std:classical.muro"

    def bad : spec Type := left
    """
  end

  defp ambiguous_tag do
    """
    data Tag (A : Type) : Type where
      tg : Tag A

    def bad : spec Type := tg
    """
  end

  defp fieldful_bare do
    """
    data Cell : Type where
      mk : Π (n : Nat) → Cell

    def bad : spec Type := mk
    """
  end

  defp fieldful_scrutinee do
    """
    data Cell : Type where
      mk : Π (n : Nat) → Cell

    def bad : evidence Nat :=
      match (mk 0) motive (λ _ → Nat)
        | mk n => n
    """
  end

  defp checked_left do
    """
    import "std:classical.muro"

    def kept : evidence Either Unit Empty := left tt
    """
  end
end
