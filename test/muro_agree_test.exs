defmodule Muro.AgreeTest do
  use ExUnit.Case, async: true

  alias Muro.{Agree, Parser, Prelude}

  test "a session is outside the compared language" do
    assert {:not_covered, "session"} = Agree.coverage([%{kind: :session, name: "S"}])
  end

  test "a closed numeral above 4096 is outside the comparison" do
    assert :ok = Agree.coverage([nat_def(4096)])
    assert {:not_covered, "numeral above 4096"} = Agree.coverage([nat_def(4097)])
    assert {:not_covered, "numeral above 4096"} = Agree.signature([nat_def(4097)])
  end

  test "zero is ze" do
    assert {:ok, text} = Agree.signature([nat_def(0)])
    assert text =~ "nat ze)"
    refute text =~ "(su "
  end

  test "bisim and a linear mark are outside the compared language" do
    bisim = %{name: "b", mode: :spec, type: :typ, body: {:bisim, :ze, :ze}}
    assert {:not_covered, "bisim"} = Agree.coverage([bisim])

    linear = %{
      name: "f",
      mode: :run,
      type: {:pi, :linear, :nat, "x", :nat},
      body: {:lam, :linear, :nat, "x", {:var, "x"}}
    }

    assert {:not_covered, "linear mark"} = Agree.coverage([linear])
  end

  test "a run identity serializes as a signature" do
    {:ok, book} =
      Parser.parse("""
      def id : run Π (x : Nat) → Nat := λ (x : Nat) → x
      """)

    assert {:ok, text} = Agree.signature(book)
    assert String.starts_with?(text, "2000\n")
    assert text =~ "(sig "
    assert text =~ ~s|(def "id" run |
    assert text =~ "(var 0)"
  end

  test "word booleans keep the constructor names" do
    book = [
      %{name: "t", mode: :run, type: {:word, :bool, []}, body: {:word, true, []}}
    ]

    assert {:ok, text} = Agree.signature(book)
    assert text =~ "(word wbool)"
    assert text =~ "(word wtrue)"
    refute text =~ "(word true)"
  end

  test "a match in an erased argument is dressed in spec" do
    {:ok, book} =
      Parser.parse("""
      data Bool : Type where
        tt : Bool
        ff : Bool

      def erasedNat : evidence Π (-n : Nat) → Nat := λ (-n : Nat) → 0

      def use : evidence Π (-b : Bool) → Nat :=
        λ (-b : Bool) →
          erasedNat (match b motive (λ (_ : Bool) → Nat)
            | tt => 0
            | ff => 0)
      """)

    assert {:ok, text} = Agree.signature(book)
    assert text =~ "(mdata (var 0) nat (ars 0 0) (bs ze ze))"
  end

  test "a projection in an erased argument is dressed in spec" do
    {:ok, book} =
      Parser.parse("""
      def erasedNat : evidence Π (-n : Nat) → Nat := λ (-n : Nat) → 0

      def use : evidence Π (-p : Nat × Nat) → Nat :=
        λ (-p : Nat × Nat) → erasedNat (fst p)
      """)

    assert {:ok, text} = Agree.signature(book)
    assert text =~ "(letp (var 0) (var 1))"
  end

  test "a dressed match arm is a constructor telescope" do
    {:ok, book} =
      Parser.parse("""
      data Pair (A : Type) (B : Type) : Type where
        mk : A → B → Pair A B

      def fst : run Π (A : Type) → Π (B : Type) → Π (p : Pair A B) → A :=
        λ (A : Type) → λ (B : Type) → λ (p : Pair A B) →
          match p motive (λ (_ : Pair A B) → A)
            | mk a b => a

      def pair00 : run Pair Nat Nat := mk 0 0
      """)

    assert {:ok, text} = Agree.signature(book)
    assert text =~ "(mdata "
    assert text =~ "(bs (lam "
    assert text =~ "(ctor 0 0)"
    assert text =~ "(dty 0)"
  end

  test "half_ok keeps plus and the prelude pred" do
    {:ok, book} = File.read!("examples/half_ok.muro") |> Parser.parse()
    assert {:ok, text} = book |> Prelude.for_check() |> Agree.signature()
    assert text =~ ~s|(def "plus"|
    assert text =~ ~s|(def "pred"|
  end

  test "bad_positive is a signature the two checkers can both refuse" do
    {:ok, book} = File.read!("examples/bad_positive.muro") |> Parser.parse()
    assert {:ok, text} = Agree.signature(book)
    assert text =~ ~s|(data "D"|
  end

  test "accept must be the whole output of the compiled checker" do
    dir = Path.join(System.tmp_dir!(), "muro-agree-test-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)

    try do
      exact = fake_checker(dir, "exact", "accept")
      garbage = fake_checker(dir, "garbage", "accept\nextra")
      opts = [paths: ["examples/half_ok.muro"], allow: "scripts/agda-agree/allow.txt"]

      assert {:ok, text} = Agree.run(Keyword.put(opts, :checker, exact))
      assert text =~ "accept examples/half_ok.muro\n"
      assert text =~ "1 books: 1 accept, 0 refuse, 0 not-covered, 0 mismatch, 0 bad\n"

      assert {:error, text} = Agree.run(Keyword.put(opts, :checker, garbage))
      assert text =~ "bad examples/half_ok.muro accept extra\n"
      assert text =~ "1 books: 0 accept, 0 refuse, 0 not-covered, 0 mismatch, 1 bad\n"
    after
      File.rm_rf!(dir)
    end
  end

  defp fake_checker(dir, name, output) do
    path = Path.join(dir, name)
    File.write!(path, "#!/bin/sh\nprintf '%s\\n' '#{output}'\n")
    File.chmod!(path, 0o755)
    path
  end

  test "the allow list and the gate" do
    assert {:ok, []} = Agree.parse_allow("# comment\n\n")
    assert {:ok, [{"a.muro", "reason"}]} = Agree.parse_allow("a.muro\treason\n")
    assert {:error, "allow list line 2"} = Agree.parse_allow("a.muro\tone\na.muro\ttwo\n")
    assert {:error, "allow list line 1"} = Agree.parse_allow("no tab\n")

    mismatch = [{:mismatch, "examples/a.muro", "accept", "refuse"}]

    assert {:error, text} = Agree.gate(mismatch, [])
    assert text =~ "mismatch examples/a.muro elixir=accept agda=refuse"
    assert text =~ "1 books: 0 accept, 0 refuse, 0 not-covered, 1 mismatch, 0 bad\n"

    assert {:ok, listed} = Agree.gate(mismatch, [{"examples/a.muro", "known"}])
    assert listed =~ "mismatch examples/a.muro elixir=accept agda=refuse"

    assert {:error, stale} =
             Agree.gate([{:accept, "examples/a.muro"}], [{"examples/a.muro", "known"}])

    assert stale =~ "stale examples/a.muro known"

    assert {:error, bad} = Agree.gate([{:bad, "a.muro", "expected one s-expression"}], [])
    assert bad =~ "bad a.muro expected one s-expression"
    assert bad =~ "0 mismatch, 1 bad\n"
  end

  defp nat_def(n), do: %{name: "n", mode: :run, type: :nat, body: {:nat, n}}
end
