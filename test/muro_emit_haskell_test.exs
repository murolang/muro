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
             "plus !muro__g0 !muro__g1 = (let !n = muro__deep muro__g0 in (let !m = muro__deep muro__g1 in (n MuroP.+ m)))"

    assert half =~ "half !muro__g0 ="
    assert half =~ "class Muro__Rnf a where"
    assert half =~ "muro__deep muro__g0 = muro__rnf muro__g0 `MuroP.seq` muro__g0"
    refute half =~ "Muro__Force"
    refute half =~ "muro__force"
    assert render!("examples/half_ok.muro") == half

    tree = render!("examples/tree.muro")
    assert tree =~ "data Tree\n  = Tree_Leaf'\n  | Tree_Node' !Tree !Tree"

    assert tree =~
             "muro__rnf (Tree_Node' muro__g0 muro__g1) = muro__rnf muro__g0 `MuroP.seq` muro__rnf muro__g1"

    assert tree =~ "deriving (MuroP.Eq, MuroP.Show)"
    assert tree =~ "sizze :: Tree -> MuroNat.Natural"
    assert tree =~ "t2 :: Tree"

    nats = render!("examples/nats.muro")
    assert nats =~ "data Muro__Pair a b = Muro__Pair ~a ~b"
    assert nats =~ "data Muro__Stream a = Muro__Stream ~a ~(Muro__Stream a)\n"
    refute nats =~ "data Muro__Stream a = Muro__Stream ~a ~(Muro__Stream a)\n  deriving"

    assert nats =~
             "natsFrom !muro__g0 = (let !n = muro__deep muro__g0 in (let !muro__g1 = n in let !muro__g2 = muro__deep muro__g1 in muro__stream murozustep0 muro__g2))"

    assert nats =~ "muro__stream muro__g0 !muro__g1 = Muro__Stream muro__g2 muro__g3"
    refute nats =~ "go seed"
    refute nats =~ "muro__streamL"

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
             "plus !muro__g0 !muro__g1 = (let !n = muro__deep muro__g0 in (let !m_2 = muro__deep muro__g1 in (n MuroP.+ m_2)))"

    refute src =~ "\nmuro__abort ::"
  end

  test "truncated subtraction is the Natural guard" do
    src = render_text!("minus.muro", minus_src())
    assert src =~ "if m MuroP.>= n then (m MuroP.- n) else 0"
  end

  # GHC -Wunused-top-binds rejects a binding that is neither exported nor
  # used. A pinned quot is the host operator, so quotGo is not a use.
  test "an unreached internal run is omitted, and a pinned quotient does not keep its helper" do
    reached = render_text!("reached.muro", reached_src())
    assert reached =~ "\ngo ::"
    assert reached =~ "\nstep ::"
    assert reached =~ "\ndeeper ::"
    assert reached =~ "\nspare ::"
    refute reached =~ "\nidle ::"
    refute reached =~ "idle "

    pinned = render_text!("pinned.muro", pinned_src())
    assert pinned =~ "\nuseQ ::"
    assert pinned =~ "\nquot ::"
    assert pinned =~ "MuroP.quot"
    refute pinned =~ "\nquotGo ::"
    refute pinned =~ "\nremGo ::"
    refute pinned =~ "\nrem ::"
    refute pinned =~ "\ntimes ::"

    assert {:error, msg} = render_text("dead_f32.muro", dead_f32_src())
    assert msg =~ "haskell: machine in bad"
  end

  test "sessions, choreographies, and may-fail are refused" do
    assert {:error, ping} = render("examples/ping.muro")
    assert ping =~ "examples/ping.muro:7:1: haskell: conform pong is not emitted"

    assert {:error, indexed} = render("examples/indexed.muro")
    assert indexed =~ "indexed.muro:8:1: haskell: conform server is not emitted"

    assert {:error, plan} = render("examples/two-phase-commit.muro")
    assert plan =~ "haskell: choreography two-phase-commit is not emitted"

    assert {:error, marked} = render("examples/may-fail-send.muro")
    assert marked == "c:mayfail\nmay fail is checked and not emitted"

    for kind <- [:family, :temporal, :conform, :meet] do
      decl = %{kind: kind, name: "demo", file: "demo.muro", loc: {2, 1}}
      assert {:error, msg} = Muro.Emit.Haskell.render([decl], "demo.muro", [])
      assert msg == "demo.muro:2:1: haskell: #{kind} demo is not emitted"
    end

    assert refuse_kind!("examples/keyed-publish.muro", :family) =~
             "haskell: family rollout is not emitted"

    assert refuse_kind!("examples/temporal.muro", :temporal) =~
             "haskell: temporal echo-returns-zero is not emitted"

    assert refuse_kind!("examples/meet.muro", :conform) =~
             "haskell: conform pong is not emitted"

    assert refuse_kind!("examples/meet.muro", :meet) =~ "haskell: meet wire is not emitted"

    assert {:error, machine} = render("examples/nx_add.muro")
    assert machine =~ "haskell: machine in "
  end

  test "a supported session is a phantom channel, and a dual is the dual index" do
    src =
      render_text!("ping.muro", """
      session ping := recv Nat (send Nat end)
      session back := dual ping
      """)

    assert src =~ "{-# LANGUAGE Safe,"
    assert src =~ "DataKinds, TypeFamilies"
    refute src =~ "UndecidableInstances"
    refute src =~ "GADT"
    refute src =~ "Muro__DualStep"
    assert src =~ "data Muro__Chan (s :: Muro__S) = Muro__Chan"

    assert src =~
             "muro__send :: Muro__Pay a => Muro__Chan ('Muro__Send a k) -> a -> MuroP.IO (Muro__Chan k)"

    assert src =~
             "muro__recv :: Muro__Pay a => Muro__Chan ('Muro__Recv a k) -> MuroP.IO (a, Muro__Chan k)"

    assert src =~
             "type Muro__P_Ping' = 'Muro__Recv MuroNat.Natural ('Muro__Send MuroNat.Natural 'Muro__End)"

    assert src =~ "type Muro__P_Back' = Muro__Dual Muro__P_Ping'"

    assert src =~
             "muro__open_ping :: MuroP.IO (Muro__Chan Muro__P_Ping', Muro__Chan (Muro__Dual Muro__P_Ping'))"

    assert src =~ "muro__ends :: MuroP.IO (Muro__Chan s, Muro__Chan (Muro__Dual s))"
  end

  test "choice and offer are labelled branches, and recursion unfolds one step" do
    pick =
      render_text!("pick.muro", """
      session pick := choose end (send Nat end)
      session back := dual pick
      """)

    assert pick =~
             "type Muro__P_Pick' = 'Muro__Choose \"pick0\" 'Muro__End \"pick1\" ('Muro__Send MuroNat.Natural 'Muro__End)"

    assert pick =~ "type Muro__P_Back' = Muro__Dual Muro__P_Pick'"
    assert pick =~ "muro__lab0 :: MuroPx.Proxy \"pick0\""
    assert pick =~ "muro__lab1 :: MuroPx.Proxy \"pick1\""
    assert pick =~ "muro__offer :: Muro__Chan ('Muro__Offer l a r b)"
    refute pick =~ "UndecidableInstances"

    echo =
      render_text!("echo.muro", """
      session echo := rec X. recv Nat (send Nat X)
      session back := dual echo
      """)

    assert echo =~ "UndecidableInstances"
    assert echo =~ "type Muro__P_Echo' = 'Muro__Fix \"muro__r0\""
    assert echo =~ "type Muro__P_Back' = Muro__Dual Muro__P_Echo'"

    assert echo =~
             "Muro__Unfold \"muro__r0\" = 'Muro__Recv MuroNat.Natural ('Muro__Send MuroNat.Natural ('Muro__Fix \"muro__r0\"))"

    assert echo =~ "Muro__DualStep (Muro__Unfold \"muro__r0\")"
    assert echo =~ "muro__unfold :: Muro__Chan ('Muro__Fix n) -> Muro__Chan (Muro__Unfold n)"
    refute echo =~ "Muro__Fix Muro__Fix"
  end

  test "a session outside the fragment is refused with a reason" do
    assert {:error, param} =
             render_text("nums.muro", "session nums (k : Nat) := send Nat end\n")

    assert param =~ "haskell: session nums is not emitted: parameter"

    assert {:error, dep} =
             render_text("sized.muro", "session sized := recv (n : Nat) (send Nat end)\n")

    assert dep =~ "haskell: session sized is not emitted: dependent"

    assert {:error, bare} =
             render_text(
               "ghost.muro",
               "def ghost : spec Π (n : Nat) → Type :=\n  λ (n : Nat) → Nat\n"
             )

    assert bare =~ "ghost.muro has no run to emit"
  end

  test "linear mode uses %1 only for an exact linear binder" do
    grades = render_linear!("examples/grades.muro")
    assert grades =~ ", LinearTypes #-}"
    assert grades =~ "once :: MuroNat.Natural %1 -> MuroNat.Natural"
    assert grades =~ "once muro__g0 = (case muro__deepL muro__g0 of n -> n)"
    assert grades =~ "many :: MuroNat.Natural -> MuroNat.Natural"
    refute grades =~ "many :: MuroNat.Natural %1 ->"

    arrow = render_linear!("examples/arrow.muro")
    assert arrow =~ "keep :: MuroNat.Natural %1 -> MuroNat.Natural"
    assert arrow =~ "loose :: MuroNat.Natural -> MuroNat.Natural"
    assert arrow =~ "plain :: MuroNat.Natural -> MuroNat.Natural"
    refute arrow =~ "muro__linear_fallback"

    plain = render!("examples/grades.muro")
    refute plain =~ "%1 ->"
    refute plain =~ ", LinearTypes"

    dropped =
      render_raw_linear!("drop.muro", """
      def drop : run Π (n : (1, 0) Nat) → Nat :=
        λ (n : (1, 0) Nat) → 0
      """)

    assert dropped =~
             "-- muro__linear_fallback: n is Many because an unused linear binder is not a GHC use"

    assert dropped =~ "drop :: MuroNat.Natural -> MuroNat.Natural"
    refute dropped =~ "drop :: MuroNat.Natural %1 ->"

    unit_lin =
      render_raw_linear!("unit_lin.muro", """
      def consumeUnit : run Π (%1 u : Unit) → Nat :=
        λ (%1 u : Unit) → match u motive (λ _ → Nat) | tt => 7
      """)

    assert unit_lin =~ "consumeUnit :: () %1 -> MuroNat.Natural"
    assert unit_lin =~ "(case u of () -> 7)"
    refute unit_lin =~ "muro__linear_fallback"
  end

  test "a type parameter after a value parameter stays in the Haskell type" do
    src = render_parsed!("foo.muro", foo_src())
    assert src =~ "val :: Foo MuroNat.Natural"
    assert src =~ "get :: (Foo MuroNat.Natural) -> MuroNat.Natural"
    refute src =~ "val :: Foo\n"
  end

  test "abort and opaque components are forced for pairs, options, and lists" do
    src = render_text!("abort.muro", abort_src())
    assert src =~ "class Muro__Rnf a where"
    assert src =~ "data Muro__Empty = Muro__Empty"
    assert src =~ "muro__abort"
    assert src =~ "in Muro__Pair"
    assert src =~ "in Muro__Some"
    assert src =~ "List (Muro__Pair MuroP.String MuroNat.Natural)"
    assert src =~ "let !_ = muro__deep"
    refute src =~ "muro__force"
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
             "loop !muro__g0 !muro__g1 = (let !n = muro__deep muro__g0 in (let !acc = muro__deep muro__g1 in"

    assert src =~ "sumTo !muro__g0 ="
    assert src =~ "MuroP.+"
  end

  test "bitwise word ops in match arms preserve their word layout instead of aborting" do
    src =
      render_text!("bit_arm.muro", """
      data Pair8 : Type where
        p8 : Π (+ a : U8) → Π (+ b : U8) → Pair8

      data Pair32 : Type where
        p32 : Π (+ a : U32) → Π (+ b : U32) → Pair32

      data Pair64 : Type where
        p64 : Π (+ a : U64) → Π (+ b : U64) → Pair64

      data PairI64 : Type where
        pi64 : Π (+ a : I64) → Π (+ b : I64) → PairI64

      def combine8 : run Π (p : Pair8) → U8 :=
        λ (p : Pair8) →
          match p motive (λ _ → U8)
            | p8 a b => ori (andi a (noti b)) (xori a b)

      def combine32 : run Π (p : Pair32) → U32 :=
        λ (p : Pair32) →
          match p motive (λ _ → U32)
            | p32 a b => ori (andi a (noti b)) (xori a b)

      def combine64 : run Π (p : Pair64) → U64 :=
        λ (p : Pair64) →
          match p motive (λ _ → U64)
            | p64 a b => ori (andi a (noti b)) (xori a b)

      def combineI64 : run Π (p : PairI64) → I64 :=
        λ (p : PairI64) →
          match p motive (λ _ → I64)
            | pi64 a b => ori (andi a (noti b)) (xori a b)
      """)

    refute src =~ "muro__abort"
    assert src =~ "combine8 :: Pair8 -> MuroWord.Word8"
    assert src =~ "combine32 :: Pair32 -> MuroWord.Word32"
    assert src =~ "combine64 :: Pair64 -> MuroWord.Word64"
    assert src =~ "combineI64 :: PairI64 -> MuroInt.Int64"
    assert src =~ "MuroBits..|."
    assert src =~ "MuroBits..&."
    assert src =~ "MuroBits.xor"
    assert src =~ "MuroBits.complement"
  end

  test "generated binders sit outside every mangled source name" do
    # `encode/1` writes no underscore. A value spelling then adds `_k`
    # (keyword), `_c` (uppercase), or nothing. A claim adds `_` and a
    # decimal. None of those steps writes `__`. `muro__gN` always does.
    samples = [
      "",
      "h",
      "t",
      "b",
      "x0",
      "x",
      "n",
      "m",
      "case",
      "class",
      "True",
      "map",
      "id",
      "_",
      "foo'",
      "len-one",
      "muro__b0",
      "muro__g0",
      "muro__g12",
      "go",
      "seed"
    ]

    for name <- samples do
      enc = Muro.Emit.Name.encode(name)
      refute String.contains?(enc, "_"), name
      spell = value_spell(enc)
      refute String.contains?(spell, "__"), spell
      claim = spell <> "_2"
      refute String.contains?(claim, "__"), claim
      refute claim == "muro__g0"
      refute spell == "muro__g0"
    end

    assert String.contains?("muro__g0", "__")
  end

  test "each stream helper is emitted only when that step shape is used" do
    live = render_text!("stream_live.muro", stream_live_src())
    assert live =~ "muro__stream ::"
    refute live =~ "muro__streamL"
    refute live =~ "muro__streamE"
    refute live =~ "muro__streamEL"

    lazy = render_text!("stream_l.muro", stream_l_src())
    assert lazy =~ "muro__streamL ::"
    refute lazy =~ "muro__stream ::"
    refute lazy =~ "muro__streamE"
    refute lazy =~ "muro__streamEL"

    erased = render_text!("stream_e.muro", stream_e_src())
    assert erased =~ "muro__streamE ::"
    assert erased =~ "muro__streamE muro__g0 = Muro__Stream muro__g1 muro__g2"
    refute erased =~ "muro__streamE !"
    refute erased =~ "muro__stream ::"
    refute erased =~ "muro__streamL"
    refute erased =~ "muro__streamEL"

    both = render_text!("stream_el.muro", stream_el_src())
    assert both =~ "muro__streamEL ::"
    refute both =~ "muro__stream ::"
    refute both =~ "muro__streamL ::"
    refute both =~ "muro__streamE ::"
  end

  test "a string literal does not pull in a qualifier import" do
    src = render_text!("marks.muro", marks_src())
    assert src =~ "see MuroNat.Natural"
    assert src =~ "import qualified Prelude as MuroP"
    refute src =~ "import qualified Numeric.Natural"
    refute src =~ "import qualified Data.Word"
    refute src =~ "import qualified Data.Int"
    refute src =~ "import qualified Data.Bits"
  end

  test "a dropped instance does not pull in a Prelude import" do
    for {name, text} <- no_derive_cases() do
      src = render_text!(name, text)
      refute src =~ "import qualified Prelude as MuroP", src
      refute src =~ "muro__deep ::", src
      refute src =~ "instance Muro__Rnf ", src
    end
  end

  test "a long list is reduced in place, with the spine in tail position" do
    src = render_text!("spine.muro", spine_src())

    assert src =~
             "muro__rnf (List_Cons' muro__g0 muro__g1) = muro__rnf muro__g0 `MuroP.seq` muro__rnf muro__g1"

    assert src =~ "touch !muro__g0 = (let !_ = muro__deep muro__g0 in 0)"
    refute src =~ "muro__force"
    refute src =~ " x0"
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
    assert help =~ "--haskell-linear"
    assert help =~ "https://muro-lang.dev/docs/emit"
    assert help =~ "https://muro-lang.dev/docs/haskell"
    assert Muro.CLI.usage_text() =~ "--haskell-linear"
    assert Mix.Task.moduledoc(Mix.Tasks.Muro.Emit) =~ "--backend haskell"
    assert Mix.Task.moduledoc(Mix.Tasks.Muro.Emit) =~ "--haskell-linear"

    assert {:raise, _, refused} =
             Muro.CLI.Emit.run([path, "--backend", "rust", "--haskell-linear"])

    assert refused =~ "--haskell-linear is only valid with --backend haskell"

    graded = Path.join(dir, "grades.muro")
    File.cp!("examples/grades.muro", graded)

    assert {:ok, out, ""} =
             Muro.CLI.Emit.run([graded, "--backend", "haskell", "--haskell-linear"])

    assert String.trim(out) == Path.join(dir, "grades.hs")
    assert File.read!(Path.join(dir, "grades.hs")) =~ "%1 ->"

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

  defp refuse_kind!(path, kind) do
    {:ok, book} = Muro.Load.file(path)
    decl = Enum.find(book, &(Map.get(&1, :kind) == kind))
    assert decl, "no #{kind} decl in #{path}"
    assert {:error, msg} = Muro.Emit.Haskell.render([decl], path, [])
    msg
  end

  defp value_spell(enc) do
    cond do
      enc == "" ->
        "v_c"

      enc in ["case", "class", "if", "then", "else", "do", "let", "in", "of", "module"] ->
        enc <> "_k"

      enc =~ ~r/^[a-z]/ ->
        enc

      enc =~ ~r/^[A-Z]/ ->
        String.downcase(String.first(enc)) <> String.slice(enc, 1..-1//1) <> "_c"

      true ->
        "v" <> enc <> "_c"
    end
  end

  defp stream_nu do
    """
    ν Stream (A : Type) : Type where
      uncons : Stream A → A × Stream A
    """
  end

  defp stream_live_src do
    stream_nu() <>
      """
      def natsFrom : run Π (n : Nat) → Stream Nat :=
        λ (n : Nat) → unfold n (λ (+ k : Nat) → (k, suc k))
      """
  end

  defp stream_l_src do
    stream_nu() <>
      """
      def loop : run Π (+ mk : Nat → Stream Nat) → Π (n : Nat) → Stream (Stream Nat) :=
        λ (+ mk : Nat → Stream Nat) → λ (n : Nat) →
          unfold n (λ (+ k : Nat) → (mk k, suc k))
      """
  end

  defp stream_e_src do
    stream_nu() <>
      """
      def zerosE : run Stream Nat :=
        unfold 0 (λ (- _ : Nat) → (0, 0))
      """
  end

  defp stream_el_src do
    stream_nu() <>
      """
      def hold : run Π (+ mk : Nat → Stream Nat) → Stream (Stream Nat) :=
        λ (+ mk : Nat → Stream Nat) →
          unfold 0 (λ (- _ : Nat) → (mk 0, 0))
      """
  end

  defp no_derive_cases do
    [
      {"fn_one.muro",
       """
       data FnOne : Type where
         mk : (Nat → Nat) → FnOne

       def go : run Nat := 0
       """},
      {"fn_two.muro",
       """
       data FnTwo : Type where
         mk : (Nat → Nat) → (Nat → Nat) → FnTwo

       def go : run Nat := 0
       """},
      {"str_one.muro",
       """
       data StrOne : Type where
         mk : Stream Nat → StrOne

       def go : run Nat := 0
       """},
      {"str_nat.muro",
       """
       data StrNat : Type where
         mk : Nat → Stream Nat → StrNat

       def go : run Nat := 0
       """},
      {"str_two.muro",
       """
       data StrTwo : Type where
         mk : Nat → Nat → Stream Nat → StrTwo

       def go : run Nat := 0
       """}
    ]
  end

  defp marks_src do
    """
    def go : run WBool :=
      strEq
        "see MuroNat.Natural MuroWord.Word8 MuroInt.Int64 MuroBits.shiftL MuroP.Eq MuroP.Show"
        "x"
    """
  end

  defp spine_src do
    """
    data List (A : Type) : Type where
      nil : List A
      cons : A → List A → List A

    def touch : run Π (xs : List Nat) → Nat :=
      λ (xs : List Nat) → 0
    """
  end

  defp reached_src do
    """
    def idle : run internal Π (n : Nat) → Nat :=
      λ (n : Nat) → n

    def deeper : run internal Π (n : Nat) → Nat :=
      λ (n : Nat) → suc n

    def step : run internal Π (n : Nat) → Nat :=
      λ (n : Nat) → deeper n

    def go : run Π (n : Nat) → Nat :=
      λ (n : Nat) → step n

    def spare : run Π (n : Nat) → Nat :=
      λ (n : Nat) → n
    """
  end

  defp pinned_src do
    """
    import "std:word.muro"

    def useQ : run Π (n : Nat) → Nat :=
      λ (n : Nat) → quot n (suc (suc 0))
    """
  end

  defp dead_f32_src do
    """
    def bad : run internal Π (x : F32) → Nat :=
      λ (x : F32) → 0

    def ok : run Nat := 0
    """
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

  defp render_linear!(path) do
    {:ok, book} = Muro.Load.file(path)
    book = Muro.Prelude.for_emit(book)

    case Muro.Emit.Haskell.render(book, path, linear: true) do
      {:ok, src} -> src
      {:error, msg} -> flunk(msg)
    end
  end

  defp render_raw_linear!(name, text) do
    dir = fresh!()
    path = Path.join(dir, name)
    File.write!(path, text)
    assert {:ok, book} = Muro.Parser.parse(text)

    case Muro.Emit.Haskell.render(book, path, linear: true) do
      {:ok, src} -> src
      {:error, msg} -> flunk(msg)
    end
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
