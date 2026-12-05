defmodule Muro.EmitHaskellTest do
  use ExUnit.Case, async: true

  test "a closed book is one Safe module with strict data and a lazy stream" do
    half = render!("examples/half_ok.muro")
    assert half =~ "module HalfOk"

    assert half =~
             "LANGUAGE Safe, NoImplicitPrelude, BangPatterns, StrictData, NoGeneralizedNewtypeDeriving"

    assert half =~ "affine grade means at most once"
    assert half =~ "This module does not use\n-- LinearTypes:"
    refute half =~ "LANGUAGE LinearTypes"
    refute half =~ "unsafePerformIO"
    refute half =~ "unsafeCoerce"
    refute half =~ "unsafeInterleaveIO"
    refute half =~ "Debug.Trace"
    refute half =~ "IsEven"

    assert half =~
             "plus !muro__p1 !muro__p2 = (let !n = muro__force muro__p1 in (let !m = muro__force muro__p2 in (n MuroP.+ m)))"

    assert half =~ "half !muro__p1 ="
    assert half =~ "class Muro__Force a where"
    assert render!("examples/half_ok.muro") == half

    tree = render!("examples/tree.muro")
    assert tree =~ "data Tree\n  = Tree_Leaf'\n  | Tree_Node' !Tree !Tree"
    assert tree =~ "deriving (MuroP.Eq, MuroP.Show)"
    assert tree =~ "sizze :: Tree -> MuroNat.Natural"
    assert tree =~ "t2 :: Tree"

    nats = render!("examples/nats.muro")
    assert nats =~ "data Muro__Pair a b = Muro__Pair ~a ~b"
    assert nats =~ "data Muro__Stream a = Muro__Stream ~a ~(Muro__Stream a)\n"
    refute nats =~ "data Muro__Stream a = Muro__Stream ~a ~(Muro__Stream a)\n  deriving"

    assert nats =~
             "natsFrom !muro__p1 = (let !n = muro__force muro__p1 in muro__stream murozustep0 n)"

    vec = render!("examples/vec.muro")
    assert vec =~ "data Fin\n  = Fin_Fzzero' !MuroNat.Natural"
    assert vec =~ "vhead :: (Vec a_c) -> a_c"
    assert vec =~ "Vec_Vnil' -> muro__abort"
    refute vec =~ "GADT"

    bytes = render!("examples/bytes.muro")
    assert bytes =~ "Muro__BytesCons !MuroWord.Word8 !Muro__Bytes"
  end

  test "names avoid keywords, the Prelude, primes, and reserved qualifiers" do
    src = render_text!("mangle.muro", mangle_src())
    assert src =~ "module Mangle"
    assert src =~ "case_k :: MuroNat.Natural"
    assert src =~ "of_k :: MuroNat.Natural"
    assert src =~ "let_k :: MuroNat.Natural"
    assert src =~ "in_k :: MuroNat.Natural"
    assert src =~ "module_k :: MuroNat.Natural"
    assert src =~ "type_k :: MuroNat.Natural"
    assert src =~ "class_k :: MuroNat.Natural"
    assert src =~ "map :: MuroNat.Natural"
    assert src =~ "foozq :: MuroNat.Natural"
    assert src =~ "id :: MuroNat.Natural"
    assert src =~ "true_c :: MuroNat.Natural"
    assert src =~ "sizze :: MuroNat.Natural"
    assert src =~ "murozuzuabort :: MuroNat.Natural"
    assert src =~ "data Tree\n  = Tree_Leaf'"
    assert src =~ "data Bush\n  = Bush_Twig'"
    assert src =~ "data MuroP_2\n  = MuroP_2_C'"

    assert src =~
             "plus !muro__p1 !muro__p2 = (let !n = muro__force muro__p1 in (let !m_2 = muro__force muro__p2 in (n MuroP.+ m_2)))"

    refute src =~ "\nmuro__abort ::"
  end

  test "truncated subtraction is the Natural guard" do
    src = render_text!("minus.muro", minus_src())
    assert src =~ "if m MuroP.>= n then (m MuroP.- n) else 0"
  end

  test "sessions, choreographies, and may-fail are refused" do
    assert {:error, ping} = render("examples/ping.muro")
    assert ping =~ "examples/ping.muro:5:1: haskell: session ping is not emitted"

    assert {:error, indexed} = render("examples/indexed.muro")
    assert indexed =~ "haskell: session route is not emitted"

    assert {:error, plan} = render("examples/two-phase-commit.muro")
    assert plan =~ "haskell: choreography two-phase-commit is not emitted"

    assert {:error, marked} = render("examples/may-fail-send.muro")
    assert marked == "c:mayfail\nmay fail is checked and not emitted"

    for kind <- [:family, :temporal, :conform, :meet] do
      decl = %{kind: kind, name: "demo", file: "demo.muro", loc: {2, 1}}
      assert {:error, msg} = Muro.Emit.Haskell.render([decl], "demo.muro", [])
      assert msg == "demo.muro:2:1: haskell: #{kind} demo is not emitted"
    end
  end

  test "a type parameter after a value parameter stays in the Haskell type" do
    src = render_parsed!("foo.muro", foo_src())
    assert src =~ "val :: Foo MuroNat.Natural"
    assert src =~ "get :: (Foo MuroNat.Natural) -> MuroNat.Natural"
    refute src =~ "val :: Foo\n"
  end

  test "abort and opaque components are forced for pairs, options, and lists" do
    src = render_text!("abort.muro", abort_src())
    assert src =~ "class Muro__Force a where"
    assert src =~ "data Muro__Empty = Muro__Empty"
    assert src =~ "muro__abort"
    assert src =~ "in Muro__Pair"
    assert src =~ "in Muro__Some"
    assert src =~ "List (Muro__Pair MuroP.String MuroNat.Natural)"
    assert src =~ "let !_ = muro__force"
  end

  test "a book with no run and no data is refused" do
    assert {:error, msg} =
             render_text(
               "ghost.muro",
               "def ghost : spec Π (n : Nat) → Type :=\n  λ (n : Nat) → Nat\n"
             )

    assert msg =~ "ghost.muro has no run to emit"
  end

  test "the accumulator loop bangs its arguments" do
    src = render_text!("strict.muro", strict_src())

    assert src =~
             "loop !muro__p1 !muro__p2 = (let !n = muro__force muro__p1 in (let !acc = muro__force muro__p2 in"

    assert src =~ "sumTo !muro__p1 ="
    assert src =~ "MuroP.+"
  end

  test "emit_haskell and the CLI write stem.hs" do
    dir = fresh!()
    path = Path.join(dir, "half_ok.muro")
    File.cp!("examples/half_ok.muro", path)

    assert {:ok, [file]} = Muro.emit_haskell(path)
    assert file == Path.join(dir, "half_ok.hs")
    assert File.read!(file) =~ "module HalfOk"

    assert {:ok, out, ""} = Muro.CLI.Emit.run([path, "--backend", "haskell"])
    assert String.trim(out) == file

    help = Muro.CLI.Emit.help()
    assert help =~ "muro emit book.muro --backend haskell"
    assert help =~ "https://muro-lang.dev/docs/emit"
    assert help =~ "https://muro-lang.dev/docs/haskell"
    assert Mix.Task.moduledoc(Mix.Tasks.Muro.Emit) =~ "--backend haskell"

    for {flag, needle} <- [
          {"--node", "a"},
          {"--namespace", "T"},
          {"--package", "p"},
          {"--prefix", "admit_"},
          {"--impl", "host"},
          {"--runtime-module", "crate::rt"}
        ] do
      assert {:raise, _, msg} = Muro.CLI.Emit.run([path, "--backend", "haskell", flag, needle])
      assert msg =~ flag, msg
    end
  end

  defp render(path) do
    {:ok, book} = Muro.Load.file(path)
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    Muro.Emit.Haskell.render(book, path, [])
  end

  defp render!(path) do
    {:ok, src} = render(path)
    src
  end

  defp render_parsed!(name, text) do
    dir = fresh!()
    path = Path.join(dir, name)
    File.write!(path, text)
    assert {:ok, book} = Muro.Parser.parse(text)
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    case Muro.Emit.Haskell.render(book, path, []) do
      {:ok, src} -> src
      {:error, msg} -> flunk(msg)
    end
  end

  defp render_text(name, text) do
    dir = fresh!()
    path = Path.join(dir, name)
    File.write!(path, text)
    render(path)
  end

  defp render_text!(name, text) do
    {:ok, src} = render_text(name, text)
    src
  end

  defp fresh! do
    dir = Path.join(System.tmp_dir!(), "muro-hs-unit-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    dir
  end

  defp mangle_src do
    """
    data Tree : Type where
      leaf : Tree
      node : Tree → Tree → Tree

    data Bush : Type where
      twig : Bush

    data MuroP : Type where
      c : MuroP

    def plus : run Π (n : Nat) → Π (m : Nat) → Nat :=
      λ (n : Nat) → λ (m : Nat) →
        match n motive (λ _ → Nat)
          | 0 => m
          | suc n1 => suc (plus n1 m)

    def case : run Nat := 0

    def of : run Nat := 0

    def let : run Nat := 0

    def in : run Nat := 0

    def module : run Nat := 0

    def type : run Nat := 0

    def class : run Nat := 0

    def map : run Nat := suc 0

    def foo' : run Nat := suc (suc 0)

    def id : run Nat := 0

    def True : run Nat := suc 0

    def size : run Nat := 0

    def t : run Tree := leaf

    def b : run Bush := twig

    def muro__abort : run Nat := 0

    def m : run MuroP := c
    """
  end

  defp minus_src do
    """
    def minus : run Π (m : Nat) → Π (n : Nat) → Nat :=
      λ (m : Nat) → λ (n : Nat) →
        match n motive (λ _ → Nat)
          | 0 => m
          | suc q =>
              (match m motive (λ _ → Nat)
                | 0 => 0
                | suc p => minus p q)
    """
  end

  defp foo_src do
    """
    data Foo (n : Nat) (A : Type) : Type where
      mk : A → Foo n A

    def val : run Foo 0 Nat := mk (suc (suc 0))

    def get : run Π (a : Foo 0 Nat) → Nat :=
      λ (a : Foo 0 Nat) → match a motive (λ _ → Nat) | mk x => x
    """
  end

  defp abort_src do
    """
    def boom : run Π (v : Empty) → Π (n : Nat) → Nat :=
      λ (v : Empty) → λ (n : Nat) →
        let (x, y) = (matchEmpty v motive (λ _ → Nat), n) in y

    def pack : run Π (v : Empty) → Opt String :=
      λ (v : Empty) → wsome (matchEmpty v motive (λ _ → String))

    data List (A : Type) : Type where
      nil : List A
      cons : A → List A → List A

    def build : run Π (v : Empty) → List (String × Nat) :=
      λ (v : Empty) → cons ("hi", matchEmpty v motive (λ _ → Nat)) nil

    def listBoom : run Π (v : Empty) → Nat :=
      λ (v : Empty) →
        match (build v) motive (λ _ → Nat)
          | nil => 0
          | cons _ _ => 0
    """
  end

  defp strict_src do
    """
    def plus : run Π (n : Nat) → Π (m : Nat) → Nat :=
      λ (n : Nat) → λ (m : Nat) →
        match n motive (λ _ → Nat)
          | 0 => m
          | suc n1 => suc (plus n1 m)

    def loop : run Π (+ n : Nat) → Π (acc : Nat) → Nat :=
      λ (+ n : Nat) → λ (acc : Nat) →
        match n motive (λ _ → Nat)
          | 0 => acc
          | suc p => loop p (plus acc n)

    def sumTo : run Π (n : Nat) → Nat :=
      λ (n : Nat) → loop n 0
    """
  end
end
