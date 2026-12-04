defmodule Muro.EmitGoPureTest do
  use ExUnit.Case, async: false

  alias Muro.Emit.Go

  test "layouts are sealed data, math/big nat, words, strings, and slices" do
    half = render!("examples/half_ok.muro")
    assert half =~ "type MuroNat = *big.Int"
    assert half =~ "func Half(n MuroNat) (MuroNat, error)"
    assert half =~ "func Plus(n MuroNat, m MuroNat) (MuroNat, error)"
    assert half =~ "math/big"
    assert half =~ "var ErrRun = errors.New(\"muro: run\")"
    assert half =~ "type RunError struct"
    assert half =~ "if n == nil || n.Sign() < 0 {"
    assert half =~ "n = new(big.Int).Set(n)"
    refute half =~ "func muroNat"
    refute half =~ "panic("
    refute half =~ "fmt."
    refute half =~ "func init("

    tree = render!("examples/tree.muro")
    assert tree =~ "type Tree interface {"
    assert tree =~ "isTree()"
    assert tree =~ "type TreeLeaf struct{}"
    assert tree =~ "type TreeNode struct {"
    assert tree =~ "F0 Tree"
    assert tree =~ "F1 Tree"
    assert tree =~ "func Leaf() Tree"
    assert tree =~ "func Node(p0 Tree, p1 Tree) Tree"
    assert tree =~ "func Size(t Tree) (MuroNat, error)"
    refute tree =~ "func muroNat"
    refute tree =~ "panic("

    either = render!("examples/either_run.muro")
    assert either =~ "type Either[A any, B any] interface"
    assert either =~ "func Left[A any, B any](p0 A) Either[A, B]"
    assert either =~ "func Right[A any, B any](p0 B) Either[A, B]"
    assert either =~ "func FromLeft(e Either[MuroNat, MuroUnit]) (MuroNat, error)"
    assert either =~ "func muroNatEitherMuroNatMuroUnit("
    assert either =~ "if !muroNatEitherMuroNatMuroUnit(e) {"
    assert either =~ "case EitherLeft[MuroNat, MuroUnit]:"
    assert either =~ "if x.F0 == nil || x.F0.Sign() < 0 {"
    assert either =~ "type MuroUnit struct{}"

    pair = render!("examples/pair.muro")
    assert pair =~ "type MuroPair[A any, B any] struct"
    assert pair =~ "Fst A"
    assert pair =~ "Snd B"
    assert pair =~ "func AddPair(p MuroPair[MuroNat, MuroNat]) (MuroNat, error)"
    assert pair =~ "if p.Fst == nil || p.Fst.Sign() < 0 {"
    assert pair =~ "if p.Snd == nil || p.Snd.Sign() < 0 {"
    assert pair =~ "func Swap(p MuroPair[MuroNat, MuroNat]) (MuroPair[MuroNat, MuroNat], error)"
    assert pair =~ "func Three() (MuroNat, error)"

    internal = render!("examples/internal_ok.muro")
    assert internal =~ "func muroStep(n MuroNat) (MuroNat, error)"
    assert internal =~ "func Inc(n MuroNat) (MuroNat, error)"
    refute internal =~ "func Step("

    words = render!("examples/word_match.muro")
    assert words =~ "func Pick(b bool) (MuroNat, error)"
    assert words =~ "func Unwrap(o MuroOpt[uint64]) (uint64, error)"
    assert words =~ "func EqByte(x uint8, y uint8) (uint64, error)"
    assert words =~ "func HeadByte(s []byte) (uint8, error)"
    assert words =~ "func Ignore(blank MuroNat) (MuroNat, error)"
    assert words =~ "type Status interface"
    assert words =~ "func Ok() Status"
    assert words =~ "func UnusedCtor() Status"
    assert words =~ "type RecRec struct"
    assert words =~ "func Rec_2(p0 MuroNat, p1 MuroNat) Rec"
    assert words =~ "func muroNatRec("
    assert words =~ "if !muroNatRec(r) {"
    refute words =~ "panic("

    unboxed = render!("examples/unboxed.muro")
    assert unboxed =~ "a sealed interface (unboxed value)"
    assert unboxed =~ "type Acc interface"
    assert unboxed =~ "func Acc_2(p0 uint64, p1 uint64, p2 []byte) Acc"
    assert unboxed =~ "func Scan(s []byte) (Acc, error)"
    assert unboxed =~ "func muroStep0("
    refute unboxed =~ "func Step0("

    string = render!("examples/string.muro")
    assert string =~ "unicode/utf8"
    assert string =~ "func Hello() (string, error)"
    assert string =~ "func N() (MuroNat, error)"
    assert string =~ "type Atom interface"
    assert string =~ "type AtomHello struct{}"
    assert string =~ "func Hello_2() Atom"
    assert string =~ "func Tag() (Atom, error)"

    bytes = render!("examples/bytes.muro")
    assert bytes =~ "func Hello() ([]byte, error)"
    assert bytes =~ "func Mid() ([]byte, error)"
    assert bytes =~ "func At0() (MuroOpt[uint8], error)"
    assert bytes =~ "func Sum2() (uint64, error)"
    assert bytes =~ "func muroBSub("
    assert bytes =~ "func muroBCat("
    refute bytes =~ "panic("

    uncons = render!("examples/bytes-uncons.muro")
    assert uncons =~ "import \"errors\"\n"
    refute uncons =~ "import ("
    assert uncons =~ "func One() (Maybe[MuroPair[uint8, []byte]], error)"
    assert uncons =~ "func Nothing[A any]() Maybe[A]"
    assert uncons =~ "func Just[A any](p0 A) Maybe[A]"

    kind = render!("examples/word_kind.muro")
    assert kind =~ "func Nested(s []byte, rest []byte) (uint64, error)"
    assert kind =~ "func Masked(n uint64) (uint64, error)"
    assert kind =~ "func Mask() (uint64, error)"

    for src <- [half, tree, either, pair, internal, words, unboxed, string, bytes, uncons, kind] do
      refute src =~ "panic("
      assert src =~ "package "
    end
  end

  test "a nat past int64, I64, and an open shift are stdlib helpers" do
    src =
      render_text!("wide.muro", """
      def big : run Nat := 9223372036854775808

      def add : run Π (x : I64) → Π (y : I64) → I64 :=
        λ (x : I64) → λ (y : I64) → addi x y

      def quot : run Π (x : I64) → Π (y : I64) → Opt I64 :=
        λ (x : I64) → λ (y : I64) → divi x y

      def sh : run Π (x : U32) → Π (k : Nat) → U32 :=
        λ (x : U32) → λ (k : Nat) → shli x k

      def sat : run U8 := shli (toU8 1) 8

      def fit : run Π (x : U8) → Π (y : U8) → Opt U8 :=
        λ (x : U8) → λ (y : U8) → mulc x y
      """)

    assert src =~ "muroNatLit(\"9223372036854775808\")"
    assert src =~ "func muroNatLit(dec string) *big.Int"
    assert src =~ "int64(uint64("
    assert src =~ "func muroDivI64("
    assert src =~ "int64(-1)<<63"
    assert src =~ "func muroShlU32("
    assert src =~ "func Sh(x uint32, k MuroNat) (uint32, error)"
    assert src =~ "func muroCmulU8("
    assert src =~ "uint16(x)*uint16(y)"
    refute src =~ "panic("
  end

  test "FNV shifts and a polymorphic carrier are emitted" do
    fnv = render!("examples/fnv.muro")
    assert fnv =~ "func Bit(k MuroNat) (uint32, error)"
    assert fnv =~ "func muroShlU32("
    assert fnv =~ "func HashEmpty() (uint32, error)"
    refute fnv =~ "panic("

    slice = render!("examples/fnv_slice.muro")
    assert slice =~ "func Hash(s []byte) (uint32, error)"
    assert slice =~ "func Mix(h uint32, b uint8) (uint32, error)"
    refute slice =~ "panic("

    id =
      render_text!("id.muro", """
      def id : run Π (A : Type) → Π (x : A) → A :=
        λ (A : Type) → λ (x : A) → x
      """)

    assert id =~ "func Id(A any, x any) (any, error)"
    refute id =~ "panic("
  end

  test "a session and a run are one file, and a session alone keeps its header" do
    mixed =
      render_text!("both.muro", """
      session ping := recv Nat end

      def z : run Nat := 0
      """)

    assert mixed =~ "keyed-family, and run image"
    assert mixed =~ "func NewPing() Ping"
    assert mixed =~ "func Nat(n int) Value"
    assert mixed =~ "type MuroNat = *big.Int"
    assert mixed =~ "func Z() (MuroNat, error)"
    assert mixed =~ "math/big"
    refute mixed =~ "panic("

    ping = render!("examples/ping.muro")
    assert ping =~ "session, choreography, and keyed-family image."
    refute ping =~ "run image"
    refute ping =~ "math/big"
    refute ping =~ "MuroNat"
  end

  test "a pure name does not take a session identifier" do
    src =
      render_text!("names.muro", """
      session ping := recv Nat end

      def error : run Nat := 0
      def string : run Nat := 1
      def unit : run Unit := tt
      """)

    assert src =~ "func Error_2() (MuroNat, error)"
    assert src =~ "func String_2() (MuroNat, error)"
    assert src =~ "func Unit_2() (MuroUnit, error)"
    assert src =~ "func Unit() Value"
    refute src =~ "func Error() ("
  end

  test "refusals name the definition" do
    assert {:error, "go: lambda in map"} = render("examples/higher_order.muro")
    assert {:error, "go: lambda in tabulate"} = render("examples/cshrl/std/stream.muro")
    assert {:error, "go: machine in addT"} = render("examples/nx_add.muro")
    assert {:error, "go: lambda in lookup"} = render("examples/vec.muro")

    assert {:error, "go: lambda in bad"} =
             render_book("bad.muro", [
               %{
                 name: "bad",
                 mode: :run,
                 type: :nat,
                 body: {:lam, :affine, :nat, "n", :ze}
               }
             ])

    assert {:error, "go: erased in use"} =
             render_book("use.muro", [
               %{
                 name: "use",
                 mode: :run,
                 type: {:pi, :erased, :nat, "n", :nat},
                 body: {:lam, :erased, :nat, "n", {:var, "n"}}
               }
             ])

    assert {:error, "go: stream in bad"} =
             render_book("stream.muro", [
               %{
                 name: "bad",
                 mode: :run,
                 type: :nat,
                 body: {:nu, "X", :nat}
               }
             ])

    assert {:error, "go: unsupported in bad"} =
             render_book("miss.muro", [
               %{
                 name: "bad",
                 mode: :run,
                 type: :nat,
                 body: {:var, "missing"}
               }
             ])

    assert {:error, "go: unsupported in Atom"} =
             render_book("atom.muro", [
               %{kind: :data, name: "Atom", params: [], ctors: [%{name: "a", type: :unit}]},
               %{name: "t", mode: :run, type: :atom, body: {:atom, "hello"}}
             ])

    assert {:error, "go: lambda in bad"} =
             render_text("lam.muro", """
             session ping := recv Nat end

             def bad : run Π (f : Π (x : Nat) → Nat) → Nat :=
               λ (f : Π (x : Nat) → Nat) → f 0
             """)
  end

  test "a stream is a lazy MuroStream and uncons is one step" do
    zeros = render!("examples/zeros.muro")
    assert zeros =~ "type MuroStream[T any] struct"
    assert zeros =~ "func (s MuroStream[T]) Uncons() (MuroPair[T, MuroStream[T]], error)"
    assert zeros =~ "func Zeros() (MuroStream[MuroNat], error)"
    assert zeros =~ "func muroStep0(blank MuroNat) (MuroPair[MuroNat, MuroNat], error)"
    assert zeros =~ "s.step == nil"
    refute zeros =~ "panic("

    nats = render!("examples/nats.muro")
    assert nats =~ "func NatsFrom(n MuroNat) (MuroStream[MuroNat], error)"
    assert nats =~ "if n == nil || n.Sign() < 0 {"
    assert nats =~ "n = new(big.Int).Set(n)"
    assert nats =~ "seed.(MuroNat)"
    refute nats =~ "panic("

    for path <- ~w(examples/always.muro examples/bisim.muro examples/dominance.muro) do
      src = render!(path)
      assert src =~ "type MuroStream[T any] struct"
      refute src =~ "panic("
    end

    third = render_text!("third.muro", third_book())
    assert third =~ ".Uncons()"
    assert third =~ "func Third(n MuroNat) (MuroNat, error)"
    refute third =~ "panic("
  end

  test "a stream cap is bound to a fresh local before the closure" do
    src =
      render_text!("caps.muro", """
      nu Stream (A : Type) : Type where
        uncons : Stream A → A × Stream A

      def bump : run Π (n : Nat) → Stream Nat :=
        λ (n : Nat) → unfold 0 (λ (+ k : Nat) → (plus n k, suc k))
      """)

    # The cap `n` is snapshotted into a claimed local (`c`, or `c_2`
    # if `c` is taken). The closure calls the step with that local,
    # not the binder, so a later write of `n` does not change it.
    assert [_, name] = Regex.run(~r/^\t([A-Za-z_][A-Za-z0-9_]*) := n$/m, src)
    assert name != "n"
    assert src =~ "func Bump(n MuroNat)"
    assert src =~ ~r/#{name} := n/
    assert src =~ ~r/muroStep\d+\(#{name}, /
    refute src =~ ~r/muroStep\d+\(n,/
    refute src =~ "panic("
  end

  # `go: opaque` is the emitter's refusal when a data match scrutinee
  # layout is `:opaque`. The closure elaborator refuses a match on an
  # abstract carrier before that, so this book is `go: unsupported`.
  test "an abstract match is refused by name and a data match on it is not emitted" do
    assert {:error, msg} =
             render_book("abs.muro", [
               %{
                 name: "bad",
                 mode: :run,
                 type: {:pi, :affine, {:var, "A"}, "x", :nat},
                 body:
                   {:lam, :affine, {:var, "A"}, "x",
                    {:mdata, {:var, "x"}, "x", {:lam, :affine, {:var, "A"}, "_", :ze}, []}}
               }
             ])

    assert msg == "go: unsupported in bad"
  end

  test "a nested nat is checked on entry and suc stays an allocation" do
    src = render_text!("nested.muro", nested_book())
    assert src =~ "func Hold(p0 MuroNat) Wrap"
    assert src =~ "func End() Chain"
    assert src =~ "func Link(p0 MuroNat, p1 Chain) Chain"
    assert src =~ "func Bump(b Wrap) (MuroNat, error)"
    assert src =~ "func SumPair(p MuroPair[MuroNat, MuroNat]) (MuroNat, error)"
    assert src =~ "func FromSome(o MuroOpt[MuroNat]) (MuroNat, error)"
    assert src =~ "func Second(xs Chain) (MuroNat, error)"
    assert src =~ "func muroNatWrap(v Wrap) bool"
    assert src =~ "func muroNatChain(v Chain) bool"
    assert src =~ "if !muroNatWrap(b) {"
    assert src =~ "if !muroNatChain(xs) {"
    assert src =~ "Def: \"Bump\""
    assert src =~ "Reason: \"nat\""
    refute src =~ "Def: \"muroNat"
    assert src =~ "if x.F0 == nil || x.F0.Sign() < 0 {"
    assert src =~ "if !muroNatChain(x.F1) {"
    assert src =~ "if p.Fst == nil || p.Fst.Sign() < 0 {"
    assert src =~ "if p.Snd == nil || p.Snd.Sign() < 0 {"
    assert src =~ "if o.Ok {"
    assert src =~ "if o.Val == nil || o.Val.Sign() < 0 {"
    assert src =~ "new(big.Int).Add("
    refute src =~ "panic("
    assert src =~ "A Nat nested in data, a pair, or an Opt is checked on entry."

    {ok_at, _} = :binary.match(src, "if o.Ok {")
    {val_at, _} = :binary.match(src, "o.Val == nil")
    assert ok_at < val_at
  end

  defp nested_book do
    """
    data Wrap : Type where
      hold : Nat → Wrap

    data Chain : Type where
      end : Chain
      link : Nat → Chain → Chain

    def bump : run Π (b : Wrap) → Nat :=
      λ (b : Wrap) →
        match b motive (λ _ → Nat)
          | hold n => suc n

    def sumPair : run Π (p : Nat × Nat) → Nat :=
      λ (p : Nat × Nat) → let (a, b) = p in suc a

    def fromSome : run Π (o : Opt Nat) → Nat :=
      λ (o : Opt Nat) →
        match o motive (λ _ → Nat)
          | wsome n => suc n
          | wnone => 0

    def second : run Π (xs : Chain) → Nat :=
      λ (xs : Chain) →
        match xs motive (λ _ → Nat)
          | end => 0
          | link _ ys =>
              (match ys motive (λ _ → Nat)
                | end => 0
                | link n _ => suc n)
    """
  end

  defp third_book do
    """
    nu Stream (A : Type) : Type where
      uncons : Stream A → A × Stream A

    def natsFrom : run Π (n : Nat) → Stream Nat :=
      λ (n : Nat) →
        unfold n (λ (+ k : Nat) → (k, suc k))

    def third : run Π (n : Nat) → Nat :=
      λ (n : Nat) → head (tail (tail (natsFrom n)))
    """
  end

  defp render!(path), do: render_text_ok(path)

  defp render_text_ok(path) do
    assert {:ok, src} = render(path)
    src
  end

  defp render(path) do
    case Muro.Load.file(path) do
      {:ok, book} ->
        book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
        Go.render(book, path, [])

      {:error, msg} ->
        {:error, msg}
    end
  end

  defp render_text(name, text) do
    dir = tmp()
    path = Path.join(dir, name)
    File.write!(path, text)
    render(path)
  end

  defp render_text!(name, text) do
    assert {:ok, src} = render_text(name, text)
    src
  end

  defp render_book(name, book) do
    dir = tmp()
    Go.render(book, Path.join(dir, name), [])
  end

  defp tmp do
    dir = Path.join(System.tmp_dir!(), "muro-go-pure-unit-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    dir
  end
end
