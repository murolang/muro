defmodule Muro.Emit.CobolLiveTest do
  use ExUnit.Case, async: false

  # Resolved when this file is compiled. The live tests are skipped when
  # `cobc` is not on PATH, unless MURO_REQUIRE_COBC=1 (set in CI, which
  # installs GnuCOBOL), and then a missing `cobc` fails the suite.
  @cobc System.find_executable("cobc")
  @require_cobc System.get_env("MURO_REQUIRE_COBC") == "1"
  @cobc_mode (case {@cobc, @require_cobc} do
                {nil, true} -> :fail
                {nil, false} -> :skip
                {_bin, _} -> :run
              end)
  @cobc_skip if(@cobc_mode == :skip, do: "cobc is not on PATH", else: false)

  if @cobc_mode == :fail do
    setup_all do
      flunk("MURO_REQUIRE_COBC=1 but cobc was not found on PATH")
    end
  end

  @tag skip: @cobc_skip
  test "arithmetic, words, data, and recursion match Muro.Run" do
    src = """
    data Color : Type where
      red : Color
      blue : Color

    def colorCode : run Nat :=
      match blue motive (λ _ → Nat)
        | red => 0
        | blue => suc 0

    data Point : Type where
      pt : Nat → Nat → Point

    def mkPoint : run Point := pt (suc 0) (suc (suc 0))

    def pointSum : run Nat :=
      match mkPoint motive (λ _ → Nat)
        | pt a b => plus a b

    def pairSum : run Nat :=
      let (a, b) = (suc 0, suc (suc 0)) in plus a b

    def someV : run U64 :=
      match (wsome (toU64 9)) motive (λ _ → U64)
        | wsome n => n
        | wnone => toU64 0

    def noneOpt : run Opt U64 := wnone

    def noneV : run U64 :=
      match noneOpt motive (λ _ → U64)
        | wsome n => n
        | wnone => toU64 4

    def timesN : run Π (a : Nat) → Π (+b : Nat) → Nat :=
      λ (a : Nat) → λ (+b : Nat) →
        match a motive (λ _ → Nat)
          | 0 => 0
          | suc m => plus b (timesN m b)

    def fact : run Π (+n : Nat) → Nat :=
      λ (+n : Nat) →
        match n motive (λ _ → Nat)
          | 0 => suc 0
          | suc m => timesN (suc m) (fact m)

    def loopAdd : run Π (n : Nat) → Π (acc : Nat) → Nat :=
      λ (n : Nat) → λ (acc : Nat) →
        match n motive (λ _ → Nat)
          | 0 => acc
          | suc m => loopAdd m (suc acc)

    def add8 : run Π (a : U8) → Π (b : U8) → U8 :=
      λ (a : U8) → λ (b : U8) → addi a b

    def add32 : run Π (a : U32) → Π (b : U32) → U32 :=
      λ (a : U32) → λ (b : U32) → addi a b

    def add64 : run Π (a : U64) → Π (b : U64) → U64 :=
      λ (a : U64) → λ (b : U64) → addi a b

    def band : run Π (a : U8) → Π (b : U8) → U8 :=
      λ (a : U8) → λ (b : U8) → andi a b

    def idivp : run Π (a : I64) → Π (b : I64) → I64 :=
      λ (a : I64) → λ (b : I64) →
        match (divi a b) motive (λ _ → I64)
          | wsome n => n
          | wnone => subi (toI64 0) (toI64 9)

    def iaddp : run Π (a : I64) → Π (b : I64) → I64 :=
      λ (a : I64) → λ (b : I64) → addi a b

    def caddp : run Π (a : U8) → Π (b : U8) → U8 :=
      λ (a : U8) → λ (b : U8) →
        match (addc a b) motive (λ _ → U8)
          | wsome n => n
          | wnone => toU8 255

    def lt8 : run Π (a : U8) → Π (b : U8) → U8 :=
      λ (a : U8) → λ (b : U8) →
        match (lti a b) motive (λ _ → U8)
          | wtrue => toU8 1
          | wfalse => toU8 0
    """

    calls = [
      {"colorCode", [], :nat},
      {"pointSum", [], :nat},
      {"pairSum", [], :nat},
      {"someV", [], :u64},
      {"noneV", [], :u64},
      {"fact", [{:nat, "0"}], :nat},
      {"fact", [{:nat, "5"}], :nat},
      {"fact", [{:nat, "6"}], :nat},
      {"loopAdd", [{:nat, "4"}, {:nat, "10"}], :nat},
      {"add8", [{:u8, "250"}, {:u8, "10"}], :u8},
      {"add32", [{:u32, "4000000000"}, {:u32, "3000000000"}], :u32},
      {"add64", [{:u64, "18446744073709551615"}, {:u64, "1"}], :u64},
      {"band", [{:u8, "240"}, {:u8, "60"}], :u8},
      {"idivp", [{:i64, "-7"}, {:i64, "2"}], :i64},
      {"iaddp", [{:i64, "9223372036854775807"}, {:i64, "1"}], :i64},
      {"caddp", [{:u8, "200"}, {:u8, "100"}], :u8},
      {"caddp", [{:u8, "10"}, {:u8, "20"}], :u8},
      {"lt8", [{:u8, "3"}, {:u8, "9"}], :u8},
      {"lt8", [{:u8, "9"}, {:u8, "3"}], :u8}
    ]

    {dir, cob} = emit!(src)
    assert_matches(dir, cob, calls)

    assert compile_status(cobc!(), ["-c", "-free", "-O2", "-o", Path.join(dir, "book.o"), cob]) ==
             0

    assert compile_status(cobc!(), ["-m", "-free", "-O2", "-o", Path.join(dir, "book.so"), cob]) ==
             0
  end

  @tag skip: @cobc_skip
  test "bytes and strings match Muro.Run" do
    src = """
    import "std:maybe.muro"

    def til : run U64 := sliceLen (sliceUntil b"ab cd" (toU8 32))
    def aft : run U64 := sliceLen (sliceAfter b"ab cd" (toU8 32))
    def subn : run U64 := sliceLen (slice b"hello" (toU64 1) (toU64 3))

    def got : run U8 :=
      match (sliceGet b"ab" (toU64 0)) motive (λ _ → U8)
        | wsome n => n
        | wnone => toU8 0

    def miss : run U8 :=
      match (sliceGet b"ab" (toU64 9)) motive (λ _ → U8)
        | wsome n => n
        | wnone => toU8 5

    def eqb : run U8 :=
      match (bytesEq b"ab" b"ab") motive (λ _ → U8)
        | wtrue => toU8 1
        | wfalse => toU8 0

    def neqb : run U8 :=
      match (bytesEq b"ab" b"a") motive (λ _ → U8)
        | wtrue => toU8 1
        | wfalse => toU8 0

    def scat : run Nat := strLen (strCat "hel" "lo")

    def seqt : run U8 :=
      match (strEq "ab" "ab") motive (λ _ → U8)
        | wtrue => toU8 1
        | wfalse => toU8 0

    def sbytesn : run U64 := bytesLen (strBytes "hi")

    def headB : run U8 :=
      match (sliceUncons b"ab") motive (λ _ → U8)
        | nothing => toU8 0
        | just p => let (b, _) = p in b

    def headEmpty : run U8 :=
      match (sliceUncons b"") motive (λ _ → U8)
        | nothing => toU8 6
        | just p => let (b, _) = p in b
    """

    calls = [
      {"til", [], :u64},
      {"aft", [], :u64},
      {"subn", [], :u64},
      {"got", [], :u8},
      {"miss", [], :u8},
      {"eqb", [], :u8},
      {"neqb", [], :u8},
      {"scat", [], :nat},
      {"seqt", [], :u8},
      {"sbytesn", [], :u64},
      {"headB", [], :u8},
      {"headEmpty", [], :u8}
    ]

    {dir, cob} = emit!(src)
    assert_matches(dir, cob, calls)
  end

  @tag skip: @cobc_skip
  test "an HTCPCP request classifier matches Muro.Run" do
    src = """
    def teaHeader : run Π (+h : Slice) → WBool :=
      λ (+h : Slice) →
        match (sliceEq h b"Accept: tea") motive (λ _ → WBool)
          | wtrue => wtrue
          | wfalse => sliceEq h b"Accept: teapot"

    def coffeeAccept : run Π (+h : Slice) → WBool :=
      λ (+h : Slice) →
        match (sliceEq h b"") motive (λ _ → WBool)
          | wtrue => wtrue
          | wfalse =>
              (match (sliceEq h b"Accept: */*") motive (λ _ → WBool)
                | wtrue => wtrue
                | wfalse => sliceEq h b"Accept: coffee")

    def brewOk : run Π (method : Slice) → Π (path : Slice) → Π (+h : Slice) → WBool :=
      λ (method : Slice) → λ (path : Slice) → λ (+h : Slice) →
        match (sliceEq method b"BREW") motive (λ _ → WBool)
          | wtrue =>
              (match (sliceEq path b"/coffee") motive (λ _ → WBool)
                | wtrue => coffeeAccept h
                | wfalse => wfalse)
          | wfalse => wfalse

    def whenOk : run Π (method : Slice) → Π (path : Slice) → WBool :=
      λ (method : Slice) → λ (path : Slice) →
        match (sliceEq method b"WHEN") motive (λ _ → WBool)
          | wtrue => sliceEq path b"/coffee"
          | wfalse => wfalse

    def decide : run Π (+method : Slice) → Π (+path : Slice) → Π (+header : Slice) → U32 :=
      λ (+method : Slice) → λ (+path : Slice) → λ (+header : Slice) →
        match (sliceEq path b"/tea") motive (λ _ → U32)
          | wtrue => toU32 418
          | wfalse =>
              (match (teaHeader header) motive (λ _ → U32)
                | wtrue => toU32 406
                | wfalse =>
                    (match (brewOk method path header) motive (λ _ → U32)
                      | wtrue => toU32 200
                      | wfalse =>
                          (match (whenOk method path) motive (λ _ → U32)
                            | wtrue => toU32 200
                            | wfalse => toU32 405)))

    def routeAt : run Π (method : Slice) → Π (+rest : Slice) → U32 :=
      λ (method : Slice) → λ (+rest : Slice) →
        decide method (sliceUntil rest (toU8 10)) (sliceAfter rest (toU8 10))

    def route : run Π (+req : Slice) → U32 :=
      λ (+req : Slice) →
        routeAt (sliceUntil req (toU8 32)) (sliceAfter req (toU8 32))
    """

    requests = [
      "BREW /coffee\n",
      "BREW /coffee\nAccept: */*",
      "BREW /coffee\nAccept: coffee",
      "BREW /coffee\nAccept: tea",
      "BREW /coffee\nAccept: teapot",
      "GET /tea\n",
      "BREW /tea\nAccept: coffee",
      "WHEN /coffee\n",
      "WHEN /coffee\nAccept: tea",
      "GET /coffee\n",
      "PROPFIND /coffee\n",
      "BREW /milk\n",
      "GET /coffee\nAccept: tea"
    ]

    calls = Enum.map(requests, fn req -> {"route", [{:slice, req}], :u32} end)
    {dir, cob} = emit!(src)
    assert_matches(dir, cob, calls)
  end

  @tag skip: @cobc_skip
  test "word subtraction, multiplication, checked ops, shifts, bitwise, casts, Opt wnone, and Atom fields match Muro.Run" do
    src = """
    data Tagged : Type where
      mkTag : Atom → U64 → Tagged

    def sub8 : run Π (a : U8) → Π (b : U8) → U8 :=
      λ (a : U8) → λ (b : U8) → subi a b

    def sub32 : run Π (a : U32) → Π (b : U32) → U32 :=
      λ (a : U32) → λ (b : U32) → subi a b

    def sub64 : run Π (a : U64) → Π (b : U64) → U64 :=
      λ (a : U64) → λ (b : U64) → subi a b

    def isub64 : run Π (a : I64) → Π (b : I64) → I64 :=
      λ (a : I64) → λ (b : I64) → subi a b

    def mul8 : run Π (a : U8) → Π (b : U8) → U8 :=
      λ (a : U8) → λ (b : U8) → muli a b

    def mul32 : run Π (a : U32) → Π (b : U32) → U32 :=
      λ (a : U32) → λ (b : U32) → muli a b

    def mul64 : run Π (a : U64) → Π (b : U64) → U64 :=
      λ (a : U64) → λ (b : U64) → muli a b

    def imul64 : run Π (a : I64) → Π (b : I64) → I64 :=
      λ (a : I64) → λ (b : I64) → muli a b

    def cmul64 : run Π (a : U64) → Π (b : U64) → U64 :=
      λ (a : U64) → λ (b : U64) →
        match (mulc a b) motive (λ _ → U64)
          | wsome n => n
          | wnone => toU64 777

    def csub64 : run Π (a : U64) → Π (b : U64) → U64 :=
      λ (a : U64) → λ (b : U64) →
        match (subc a b) motive (λ _ → U64)
          | wsome n => n
          | wnone => toU64 888

    def icmul64 : run Π (a : I64) → Π (b : I64) → I64 :=
      λ (a : I64) → λ (b : I64) →
        match (mulc a b) motive (λ _ → I64)
          | wsome n => n
          | wnone => subi (toI64 0) (toI64 99)

    def idivEdge : run Π (a : I64) → Π (b : I64) → I64 :=
      λ (a : I64) → λ (b : I64) →
        match (divi a b) motive (λ _ → I64)
          | wsome n => n
          | wnone => subi (toI64 0) (toI64 55)

    def iremEdge : run Π (a : I64) → Π (b : I64) → I64 :=
      λ (a : I64) → λ (b : I64) →
        match (remi a b) motive (λ _ → I64)
          | wsome n => n
          | wnone => subi (toI64 0) (toI64 66)

    def bor64 : run Π (a : U64) → Π (b : U64) → U64 :=
      λ (a : U64) → λ (b : U64) → ori a b

    def bxor64 : run Π (a : U64) → Π (b : U64) → U64 :=
      λ (a : U64) → λ (b : U64) → xori a b

    def bnot8 : run Π (a : U8) → U8 := λ (a : U8) → noti a
    def bnotI : run Π (a : I64) → I64 := λ (a : I64) → noti a

    def shl8 : run Π (a : U8) → Π (n : Nat) → U8 := λ (a : U8) → λ (n : Nat) → shli a n
    def shrU64 : run Π (a : U64) → Π (n : Nat) → U64 := λ (a : U64) → λ (n : Nat) → shri a n
    def shlI64 : run Π (a : I64) → Π (n : Nat) → I64 := λ (a : I64) → λ (n : Nat) → shli a n
    def shrI64 : run Π (a : I64) → Π (n : Nat) → I64 := λ (a : I64) → λ (n : Nat) → shri a n

    def widenAdd8 : run Π (a : U8) → Π (b : U8) → U64 :=
      λ (a : U8) → λ (b : U8) → asU64 (addi a b)

    def widenSub8 : run Π (a : U8) → Π (b : U8) → U64 :=
      λ (a : U8) → λ (b : U8) → asU64 (subi a b)

    def widenMul8 : run Π (a : U8) → Π (b : U8) → U64 :=
      λ (a : U8) → λ (b : U8) → asU64 (muli a b)

    def widenShl8 : run Π (a : U8) → Π (n : Nat) → U64 :=
      λ (a : U8) → λ (n : Nat) → asU64 (shli a n)

    def u64ToI64 : run Π (a : U64) → I64 := λ (a : U64) → asI64 a
    def i64ToU8 : run Π (a : I64) → U8 := λ (a : I64) → asU8 a
    def i64ToU32 : run Π (a : I64) → U32 := λ (a : I64) → asU32 a
    def i64ToNat : run Π (a : I64) → Nat := λ (a : I64) → toNat a
    def natToI64 : run Π (n : Nat) → I64 := λ (n : Nat) → toI64 n

    def optFirstNone : run Π (flag : U8) → U64 :=
      λ (flag : U8) →
        match (match (eqi flag (toU8 0)) motive (λ _ → Opt U64)
                 | wtrue => wnone
                 | wfalse => wsome (toU64 1000000)) motive (λ _ → U64)
          | wsome n => n
          | wnone => toU64 0

    def mkTagged : run Π (flag : U8) → Tagged :=
      λ (flag : U8) →
        match (eqi flag (toU8 0)) motive (λ _ → Tagged)
          | wtrue => mkTag :ok (toU64 100)
          | wfalse => mkTag :err (toU64 200)

    def atomFieldVal : run Π (flag : U8) → U64 :=
      λ (flag : U8) →
        match (mkTagged flag) motive (λ _ → U64)
          | mkTag a v =>
              match a motive (λ _ → U64)
                | :ok => addi v (toU64 1)
                | :err => addi v (toU64 2)
    """

    calls = [
      {"sub8", [{:u8, "5"}, {:u8, "10"}], :u8},
      {"sub32", [{:u32, "5"}, {:u32, "10"}], :u32},
      {"sub64", [{:u64, "5"}, {:u64, "10"}], :u64},
      {"sub64", [{:u64, "0"}, {:u64, "1"}], :u64},
      {"isub64", [{:i64, "-9223372036854775808"}, {:i64, "1"}], :i64},
      {"mul8", [{:u8, "200"}, {:u8, "200"}], :u8},
      {"mul32", [{:u32, "100000"}, {:u32, "100000"}], :u32},
      {"mul64", [{:u64, "10000000000"}, {:u64, "10000000000"}], :u64},
      {"mul64", [{:u64, "18446744073709551615"}, {:u64, "18446744073709551615"}], :u64},
      {"imul64", [{:i64, "9223372036854775807"}, {:i64, "2"}], :i64},
      {"imul64", [{:i64, "-9223372036854775808"}, {:i64, "-1"}], :i64},
      {"cmul64", [{:u64, "1"}, {:u64, "9223372036854775807"}], :u64},
      {"cmul64", [{:u64, "9223372036854775808"}, {:u64, "1"}], :u64},
      {"cmul64", [{:u64, "1"}, {:u64, "18446744073709551615"}], :u64},
      {"cmul64", [{:u64, "9223372036854775808"}, {:u64, "2"}], :u64},
      {"cmul64", [{:u64, "0"}, {:u64, "18446744073709551615"}], :u64},
      {"csub64", [{:u64, "5"}, {:u64, "10"}], :u64},
      {"csub64", [{:u64, "10"}, {:u64, "5"}], :u64},
      {"icmul64", [{:i64, "-9223372036854775808"}, {:i64, "-9223372036854775808"}], :i64},
      {"icmul64", [{:i64, "-3"}, {:i64, "4"}], :i64},
      {"idivEdge", [{:i64, "7"}, {:i64, "0"}], :i64},
      {"idivEdge", [{:i64, "-9223372036854775808"}, {:i64, "-1"}], :i64},
      {"iremEdge", [{:i64, "-7"}, {:i64, "2"}], :i64},
      {"iremEdge", [{:i64, "7"}, {:i64, "-2"}], :i64},
      {"iremEdge", [{:i64, "-9223372036854775808"}, {:i64, "-1"}], :i64},
      {"bor64", [{:u64, "9223372036854775808"}, {:u64, "1"}], :u64},
      {"bxor64", [{:u64, "18446744073709551615"}, {:u64, "9223372036854775808"}], :u64},
      {"bnot8", [{:u8, "15"}], :u8},
      {"bnotI", [{:i64, "-9223372036854775808"}], :i64},
      {"shl8", [{:u8, "128"}, {:nat, "1"}], :u8},
      {"shl8", [{:u8, "1"}, {:nat, "8"}], :u8},
      {"shrU64", [{:u64, "9223372036854775808"}, {:nat, "63"}], :u64},
      {"shlI64", [{:i64, "1"}, {:nat, "63"}], :i64},
      {"shlI64", [{:i64, "1"}, {:nat, "64"}], :i64},
      {"shrI64", [{:i64, "-2"}, {:nat, "1"}], :i64},
      {"shrI64", [{:i64, "-3"}, {:nat, "1"}], :i64},
      {"shrI64", [{:i64, "-9223372036854775808"}, {:nat, "1"}], :i64},
      {"shrI64", [{:i64, "-9223372036854775808"}, {:nat, "64"}], :i64},
      {"widenAdd8", [{:u8, "250"}, {:u8, "10"}], :u64},
      {"widenSub8", [{:u8, "5"}, {:u8, "10"}], :u64},
      {"widenMul8", [{:u8, "200"}, {:u8, "200"}], :u64},
      {"widenShl8", [{:u8, "128"}, {:nat, "1"}], :u64},
      {"u64ToI64", [{:u64, "18446744073709551615"}], :i64},
      {"u64ToI64", [{:u64, "9223372036854775808"}], :i64},
      {"i64ToU8", [{:i64, "-1"}], :u8},
      {"i64ToU32", [{:i64, "-1"}], :u32},
      {"i64ToNat", [{:i64, "-1"}], :nat},
      {"natToI64", [{:nat, "18446744073709551615"}], :i64},
      {"optFirstNone", [{:u8, "0"}], :u64},
      {"optFirstNone", [{:u8, "1"}], :u64},
      {"atomFieldVal", [{:u8, "0"}], :u64},
      {"atomFieldVal", [{:u8, "1"}], :u64}
    ]

    {dir, cob} = emit!(src)
    assert_matches(dir, cob, calls)
  end

  @tag skip: @cobc_skip
  test "Nat suc traps on 64-bit overflow instead of wrapping" do
    src = """
    def inc : run Π (n : Nat) → Nat := λ (n : Nat) → suc n
    """

    {dir, cob} = emit!(src)
    drv = Path.join(dir, "drv.cob")
    bin = Path.join(dir, "drv")

    File.write!(drv, """
    >>SOURCE FORMAT FREE
    IDENTIFICATION DIVISION.
    PROGRAM-ID. DRV.
    DATA DIVISION.
    WORKING-STORAGE SECTION.
    01 N USAGE BINARY-DOUBLE UNSIGNED VALUE 18446744073709551615.
    01 R USAGE BINARY-DOUBLE UNSIGNED.
    PROCEDURE DIVISION.
        CALL "INC" USING BY REFERENCE N R
        STOP RUN.
    END PROGRAM DRV.
    """)

    {out, status} =
      System.cmd(cobc!(), ["-x", "-free", "-O2", "-o", bin, drv, cob], stderr_to_stdout: true)

    assert status == 0, out
    {run_out, run_status} = System.cmd(bin, [], stderr_to_stdout: true)
    assert run_status == 1
    assert run_out =~ "cobol: nat overflow"
  end

  @tag skip: @cobc_skip
  test "aliasing, mutual TCO, nested internal calls, large record updates, and native arithmetic boundaries match Muro.Run" do
    src = """
    data BigRec : Type where
      big : Π (+ a : U64) → Π (+ b : U64) → Π (+ c : U64) → Π (+ d : U64) →
            Π (+ e : U64) → Π (+ f : U64) → Π (+ g : U64) → Π (+ h : U64) → BigRec

    def mkBig : run Π (+ x : U64) → BigRec :=
      λ (+ x : U64) →
        big x (addi x (toU64 1)) (addi x (toU64 2)) (addi x (toU64 3))
            (addi x (toU64 4)) (addi x (toU64 5)) (addi x (toU64 6)) (addi x (toU64 7))

    def sumBig : run Π (+ r : BigRec) → U64 :=
      λ (+ r : BigRec) →
        match r motive (λ _ → U64)
          | big a b c d e f g h =>
              addi (addi (addi a b) (addi c d)) (addi (addi e f) (addi g h))

    def bumpSlot : run Π (+ r : BigRec) → Π (+ idx : U64) → Π (+ v : U64) → BigRec :=
      λ (+ r : BigRec) → λ (+ idx : U64) → λ (+ v : U64) →
        match r motive (λ _ → BigRec)
          | big a b c d e f g h =>
              (match (eqi idx (toU64 0)) motive (λ _ → BigRec)
                | wtrue => big v b c d e f g h
                | wfalse =>
                    (match (eqi idx (toU64 1)) motive (λ _ → BigRec)
                      | wtrue => big a v c d e f g h
                      | wfalse => big a b c d e f g v))

    def combineBig : run Π (+ r1 : BigRec) → Π (+ r2 : BigRec) → BigRec :=
      λ (+ r1 : BigRec) → λ (+ r2 : BigRec) →
        bumpSlot r1 (toU64 0) (sumBig r2)

    def nestedCalls : run Π (+ x : U64) → U64 :=
      λ (+ x : U64) →
        sumBig (combineBig (mkBig x) (combineBig (mkBig (addi x (toU64 10))) (mkBig (addi x (toU64 20)))))

    def swapLoop : run Π (n : Nat) → Π (+ a : U64) → Π (+ b : U64) → U64 :=
      λ (n : Nat) → λ (+ a : U64) → λ (+ b : U64) →
        match n motive (λ _ → U64)
          | 0 => a
          | suc k => swapLoop k b a

    def swapPair : run Π (n : Nat) → U64 :=
      λ (n : Nat) → swapLoop n (toU64 11) (toU64 22)

    def evenM : run Π (n : Nat) → U8 :=
      λ (n : Nat) →
        match n motive (λ _ → U8)
          | 0 => toU8 1
          | suc k => oddM k

    def oddM : run Π (n : Nat) → U8 :=
      λ (n : Nat) →
        match n motive (λ _ → U8)
          | 0 => toU8 0
          | suc k => evenM k

    def icadd : run Π (a : I64) → Π (b : I64) → I64 :=
      λ (a : I64) → λ (b : I64) →
        match (addc a b) motive (λ _ → I64)
          | wsome n => n
          | wnone => subi (toI64 0) (toI64 77)

    def icsub : run Π (a : I64) → Π (b : I64) → I64 :=
      λ (a : I64) → λ (b : I64) →
        match (subc a b) motive (λ _ → I64)
          | wsome n => n
          | wnone => subi (toI64 0) (toI64 88)

    def icmul : run Π (a : I64) → Π (b : I64) → I64 :=
      λ (a : I64) → λ (b : I64) →
        match (mulc a b) motive (λ _ → I64)
          | wsome n => n
          | wnone => subi (toI64 0) (toI64 99)

    def mul10 : run Π (a : U64) → U64 :=
      λ (a : U64) → muli a (toU64 10)

    def div10 : run Π (a : U64) → U64 :=
      λ (a : U64) →
        match (divi a (toU64 10)) motive (λ _ → U64)
          | wsome q => q
          | wnone => toU64 999

    def rem10 : run Π (a : U64) → U64 :=
      λ (a : U64) →
        match (remi a (toU64 10)) motive (λ _ → U64)
          | wsome r => r
          | wnone => toU64 999

    def add64b : run Π (a : U64) → Π (b : U64) → U64 :=
      λ (a : U64) → λ (b : U64) → addi a b

    def sub64b : run Π (a : U64) → Π (b : U64) → U64 :=
      λ (a : U64) → λ (b : U64) → subi a b

    def mul64b : run Π (a : U64) → Π (b : U64) → U64 :=
      λ (a : U64) → λ (b : U64) → muli a b
    """

    calls = [
      {"nestedCalls", [{:u64, "3"}], :u64},
      {"swapPair", [{:nat, "0"}], :u64},
      {"swapPair", [{:nat, "1"}], :u64},
      {"swapPair", [{:nat, "2"}], :u64},
      {"swapPair", [{:nat, "5"}], :u64},
      {"evenM", [{:nat, "0"}], :u8},
      {"evenM", [{:nat, "5"}], :u8},
      {"oddM", [{:nat, "0"}], :u8},
      {"oddM", [{:nat, "5"}], :u8},
      {"icadd", [{:i64, "9223372036854775807"}, {:i64, "0"}], :i64},
      {"icadd", [{:i64, "9223372036854775807"}, {:i64, "1"}], :i64},
      {"icadd", [{:i64, "-9223372036854775808"}, {:i64, "-1"}], :i64},
      {"icadd", [{:i64, "-9223372036854775808"}, {:i64, "1"}], :i64},
      {"icsub", [{:i64, "9223372036854775807"}, {:i64, "-1"}], :i64},
      {"icsub", [{:i64, "-9223372036854775808"}, {:i64, "1"}], :i64},
      {"icsub", [{:i64, "-9223372036854775808"}, {:i64, "-1"}], :i64},
      {"icmul", [{:i64, "-9223372036854775808"}, {:i64, "1"}], :i64},
      {"icmul", [{:i64, "-9223372036854775808"}, {:i64, "-1"}], :i64},
      {"icmul", [{:i64, "-9223372036854775808"}, {:i64, "0"}], :i64},
      {"icmul", [{:i64, "3037000499"}, {:i64, "3037000499"}], :i64},
      {"icmul", [{:i64, "3037000500"}, {:i64, "3037000500"}], :i64},
      {"icmul", [{:i64, "-3037000499"}, {:i64, "-3037000499"}], :i64},
      {"icmul", [{:i64, "-3037000500"}, {:i64, "-3037000500"}], :i64},
      {"icmul", [{:i64, "3074457345618258602"}, {:i64, "-3"}], :i64},
      {"icmul", [{:i64, "3074457345618258603"}, {:i64, "-3"}], :i64},
      {"mul10", [{:u64, "0"}], :u64},
      {"mul10", [{:u64, "1"}], :u64},
      {"mul10", [{:u64, "214748364"}], :u64},
      {"mul10", [{:u64, "214748365"}], :u64},
      {"mul10", [{:u64, "18446744073709551615"}], :u64},
      {"div10", [{:u64, "0"}], :u64},
      {"div10", [{:u64, "21"}], :u64},
      {"div10", [{:u64, "99999"}], :u64},
      {"div10", [{:u64, "100000"}], :u64},
      {"div10", [{:u64, "18446744073709551615"}], :u64},
      {"rem10", [{:u64, "0"}], :u64},
      {"rem10", [{:u64, "21"}], :u64},
      {"rem10", [{:u64, "99999"}], :u64},
      {"rem10", [{:u64, "100000"}], :u64},
      {"rem10", [{:u64, "18446744073709551615"}], :u64},
      {"add64b", [{:u64, "5"}, {:u64, "2147483647"}], :u64},
      {"add64b", [{:u64, "5"}, {:u64, "2147483648"}], :u64},
      {"sub64b", [{:u64, "2147483650"}, {:u64, "2147483647"}], :u64},
      {"sub64b", [{:u64, "2147483650"}, {:u64, "2147483648"}], :u64},
      {"mul64b", [{:u64, "5"}, {:u64, "100000"}], :u64},
      {"mul64b", [{:u64, "100000"}, {:u64, "8"}], :u64},
      {"mul64b", [{:u64, "100"}, {:u64, "200"}], :u64}
    ]

    {dir, cob} = emit!(src)
    assert_matches(dir, cob, calls)

    # Also verify deep mutual TCO (far beyond GnuCOBOL's 63-frame recursive limit)
    deep_drv = """
    >>SOURCE FORMAT FREE
    IDENTIFICATION DIVISION.
    PROGRAM-ID. DRV.
    DATA DIVISION.
    WORKING-STORAGE SECTION.
    01 N USAGE BINARY-DOUBLE UNSIGNED VALUE 10000.
    01 R1 USAGE BINARY-CHAR UNSIGNED.
    01 R2 USAGE BINARY-CHAR UNSIGNED.
    PROCEDURE DIVISION.
        CALL "EVENM" USING BY REFERENCE N R1
        CALL "ODDM" USING BY REFERENCE N R2
        DISPLAY R1 " " R2
        STOP RUN.
    END PROGRAM DRV.
    """

    assert String.trim(compile_run(dir, cob, deep_drv)) == "001 000"
  end

  @tag skip: @cobc_skip
  test "zero-copy slice views, arena compaction, and recursive slice calls preserve bytes" do
    src = """
    import "std:maybe.muro"

    def recWrap : run Π (n : Nat) → Π (+s : Bytes) → Bytes :=
      λ (n : Nat) → λ (+s : Bytes) →
        match n motive (λ _ → Bytes)
          | 0 => s
          | suc k => bytesCat b"[" (bytesCat (recWrap k s) b"]")

    def checkTwo : run Π (+a : Bytes) → Π (+b : Bytes) → U64 :=
      λ (+a : Bytes) → λ (+b : Bytes) →
        match (bytesEq a b"[[hi]]") motive (λ _ → U64)
          | wtrue =>
              (match (bytesEq b b"[xyz]") motive (λ _ → U64)
                | wtrue => bytesLen (bytesCat a b)
                | wfalse => toU64 0)
          | wfalse => toU64 0

    def callRecTwice : run Π (+s : Bytes) → U64 :=
      λ (+s : Bytes) →
        checkTwo (recWrap (suc (suc 0)) s) (recWrap (suc 0) b"xyz")

    def addByte : run Π (+acc : U64) → Π (b : U8) → U64 :=
      λ (+acc : U64) → λ (b : U8) → addi acc (asU64 b)

    def unconsSum : run Π (fuel : Nat) → Π (+s : Slice) → Π (+acc : U64) → U64 :=
      λ (fuel : Nat) → λ (+s : Slice) → λ (+acc : U64) →
        match fuel motive (λ _ → U64)
          | 0 => acc
          | suc f1 =>
              (match (sliceUncons s) motive (λ _ → U64)
                | nothing => acc
                | just p => let (b, rest) = p in unconsSum f1 rest (addByte acc b))

    def sumBytes : run Π (+s : Slice) → U64 :=
      λ (+s : Slice) → unconsSum (toNat (sliceLen s)) s (toU64 0)

    def growLoop : run Π (n : Nat) → Π (+acc : Bytes) → Bytes :=
      λ (n : Nat) → λ (+acc : Bytes) →
        match n motive (λ _ → Bytes)
          | 0 => acc
          | suc k => growLoop k (bytesCat acc b"0123456789abcdef")

    def checkPrefix : run Π (+prefix : Bytes) → Π (n : Nat) → U64 :=
      λ (+prefix : Bytes) → λ (n : Nat) →
        checkPrefixDone prefix (growLoop n b"")

    def checkPrefixDone : run Π (+prefix : Bytes) → Π (+grown : Bytes) → U64 :=
      λ (+prefix : Bytes) → λ (+grown : Bytes) →
        match (bytesEq prefix b"HEAD:OK:") motive (λ _ → U64)
          | wtrue => bytesLen (bytesCat prefix grown)
          | wfalse => toU64 0

    def arenaStress : run Π (n : Nat) → U64 :=
      λ (n : Nat) → checkPrefix (bytesCat b"HEAD:" b"OK:") n
    """

    calls = [
      {"callRecTwice", [{:slice, "hi"}], :u64},
      {"sumBytes", [{:slice, "ABC"}], :u64},
      {"sumBytes", [{:slice, ""}], :u64},
      {"arenaStress", [{:nat, "10"}], :u64}
    ]

    {dir, cob} = emit!(src)
    assert_matches(dir, cob, calls)

    # Stress arena compaction well past 64 KB high-water mark:
    # 120 * 16 = 1920 bytes grown, ~116 KB of intermediate allocations.
    # Verifies both `grown` (1920B) and outer live `prefix` ("HEAD:OK:", 8B) survive compaction.
    stress_drv = """
    >>SOURCE FORMAT FREE
    IDENTIFICATION DIVISION.
    PROGRAM-ID. DRV.
    DATA DIVISION.
    WORKING-STORAGE SECTION.
    01 N USAGE BINARY-DOUBLE UNSIGNED VALUE 120.
    01 R USAGE BINARY-DOUBLE UNSIGNED.
    01 Z PIC Z(19)9.
    PROCEDURE DIVISION.
        CALL "ARENASTRESS" USING BY REFERENCE N R
        MOVE R TO Z
        DISPLAY FUNCTION TRIM(Z)
        STOP RUN.
    END PROGRAM DRV.
    """

    assert String.trim(compile_run(dir, cob, stress_drv)) == "1928"
  end

  @tag skip: @cobc_skip
  test "large single-step arena allocations near and past capacity boundary match Muro.Run without crashing" do
    chunk = String.duplicate("A", 2048)

    make_burn = fn fn_name, count ->
      inner = "#{fn_name} k (bytesCat chunk chunk)"

      nested =
        if count <= 1 do
          inner
        else
          Enum.reduce((count - 1)..1//-1, inner, fn i, acc ->
            "(λ (+w#{i} : Bytes) → #{acc}) (bytesCat chunk chunk)"
          end)
        end

      """
      def #{fn_name} : run Π (n : Nat) → Π (+acc : Bytes) → Bytes :=
        λ (n : Nat) → λ (+acc : Bytes) →
          match n motive (λ _ → Bytes)
            | 0 => acc
            | suc k => #{nested}

      def #{fn_name}Len : run Π (n : Nat) → U64 :=
        λ (n : Nat) → bytesLen (#{fn_name} n b"")
      """
    end

    inner_two = "burnTwo k (bytesCat chunk chunk) (bytesCat chunk chunk)"

    nested_two =
      Enum.reduce(19..1//-1, inner_two, fn i, acc ->
        "(λ (+w#{i} : Bytes) → #{acc}) (bytesCat chunk chunk)"
      end)

    src21 = """
    def chunk : run Bytes := b"#{chunk}"

    #{make_burn.("burn21", 21)}
    """

    {dir21, cob21} = emit!(src21)

    assert_matches(dir21, cob21, [
      {"burn21Len", [{:nat, "1"}], :u64},
      {"burn21Len", [{:nat, "2"}], :u64},
      {"burn21Len", [{:nat, "5"}], :u64}
    ])

    src = """
    def chunk : run Bytes := b"#{chunk}"

    #{make_burn.("burn20", 20)}
    #{make_burn.("burn21", 21)}
    #{make_burn.("burn25", 25)}

    def burnTwo : run Π (n : Nat) → Π (+a : Bytes) → Π (+b : Bytes) → U64 :=
      λ (n : Nat) → λ (+a : Bytes) → λ (+b : Bytes) →
        match n motive (λ _ → U64)
          | 0 => addi (bytesLen a) (bytesLen b)
          | suc k => #{nested_two}

    def burnTwoRun : run Π (n : Nat) → U64 :=
      λ (n : Nat) → burnTwo n b"" b""

    def checkOuter : run Π (+outer : Bytes) → Π (+res : Bytes) → U64 :=
      λ (+outer : Bytes) → λ (+res : Bytes) →
        match (bytesEq outer (bytesCat b"PRE:" b"OK")) motive (λ _ → U64)
          | wtrue => addi (bytesLen outer) (bytesLen res)
          | wfalse => toU64 0

    def burnOuter : run Π (n : Nat) → U64 :=
      λ (n : Nat) →
        (λ (+outer : Bytes) → checkOuter outer (burn21 n b"")) (bytesCat b"PRE:" b"OK")
    """

    calls = [
      {"burn20Len", [{:nat, "1"}], :u64},
      {"burn20Len", [{:nat, "3"}], :u64},
      {"burn21Len", [{:nat, "1"}], :u64},
      {"burn21Len", [{:nat, "2"}], :u64},
      {"burn21Len", [{:nat, "5"}], :u64},
      {"burn25Len", [{:nat, "1"}], :u64},
      {"burn25Len", [{:nat, "3"}], :u64},
      {"burnTwoRun", [{:nat, "1"}], :u64},
      {"burnTwoRun", [{:nat, "3"}], :u64},
      {"burnOuter", [{:nat, "3"}], :u64}
    ]

    {dir, cob} = emit!(src)
    assert_matches(dir, cob, calls)
  end

  @tag skip: @cobc_skip
  test "shadowed lambda, let, letp, and match binders emit and match Muro.Run" do
    src = """
    data PairU : Type where
      mkP : U64 → U64 → PairU

    def shadow : run Π (a : Nat) → Π (b : Nat) → Nat :=
      λ (a : Nat) → λ (b : Nat) →
        (λ (a : Nat) → (λ (b : Nat) → a) (suc 0)) b

    def shadowFree : run Π (x : Nat) → Π (y : Nat) → Nat :=
      λ (x : Nat) → λ (y : Nat) →
        (λ (a : Nat) → (λ (y : Nat) → a) (suc 0)) y

    def shadowPlus : run Π (a : Nat) → Π (b : Nat) → Nat :=
      λ (a : Nat) → λ (b : Nat) →
        (λ (a : Nat) → (λ (b : Nat) → plus a b) (suc (suc 0))) b

    def shadowLetp : run Π (a : U64) → Π (b : U64) → U64 :=
      λ (a : U64) → λ (b : U64) →
        let (a, b) = (b, a) in subi a b

    def shadowMatch : run Π (x : Nat) → Π (+y : Nat) → Nat :=
      λ (x : Nat) → λ (+y : Nat) →
        (λ (a : Nat) →
          match x motive (λ _ → Nat)
            | 0 => a
            | suc y => plus a y) y

    def buildP : run Π (a : U64) → Π (b : U64) → PairU :=
      λ (a : U64) → λ (b : U64) → mkP a b

    def shadowData : run Π (x : U64) → Π (y : U64) → U64 :=
      λ (x : U64) → λ (y : U64) →
        match (buildP y x) motive (λ _ → U64)
          | mkP x y => subi x y

    def shadowDupParam : run Π (x : Nat) → Π (x : Nat) → Nat :=
      λ (x : Nat) → λ (x : Nat) → x
    """

    calls = [
      {"shadow", [{:nat, "7"}, {:nat, "3"}], :nat},
      {"shadow", [{:nat, "3"}, {:nat, "7"}], :nat},
      {"shadowFree", [{:nat, "7"}, {:nat, "3"}], :nat},
      {"shadowFree", [{:nat, "3"}, {:nat, "7"}], :nat},
      {"shadowPlus", [{:nat, "7"}, {:nat, "3"}], :nat},
      {"shadowLetp", [{:u64, "2"}, {:u64, "10"}], :u64},
      {"shadowMatch", [{:nat, "0"}, {:nat, "9"}], :nat},
      {"shadowMatch", [{:nat, "4"}, {:nat, "9"}], :nat},
      {"shadowData", [{:u64, "2"}, {:u64, "10"}], :u64},
      {"shadowDupParam", [{:nat, "11"}, {:nat, "29"}], :nat}
    ]

    {dir, cob} = emit!(src)
    assert_matches(dir, cob, calls)
  end

  @tag skip: @cobc_skip
  test "mutual-TCO self-calls with overlapping slots for subi, addi, bytesCat, and noti match Muro.Run" do
    src = """
    def downSub : run Π (+ n : Nat) → Π (+ x : U64) → U64 :=
      λ (+ n : Nat) → λ (+ x : U64) →
        match n motive (λ _ → U64)
          | 0 => x
          | suc k =>
              (match k motive (λ _ → U64)
                | 0 => downSub k (subi x (toU64 1))
                | suc j => upSub j x)

    def upSub : run Π (+ n : Nat) → Π (+ x : U64) → U64 :=
      λ (+ n : Nat) → λ (+ x : U64) →
        match n motive (λ _ → U64)
          | 0 => x
          | suc k => downSub k x

    def downAdd : run Π (+ n : Nat) → Π (+ x : U64) → Π (+ y : U64) → U64 :=
      λ (+ n : Nat) → λ (+ x : U64) → λ (+ y : U64) →
        match n motive (λ _ → U64)
          | 0 => x
          | suc k =>
              (match k motive (λ _ → U64)
                | 0 => downAdd k (addi y x) y
                | suc j => upAdd j x y)

    def upAdd : run Π (+ n : Nat) → Π (+ x : U64) → Π (+ y : U64) → U64 :=
      λ (+ n : Nat) → λ (+ x : U64) → λ (+ y : U64) →
        match n motive (λ _ → U64)
          | 0 => x
          | suc k => downAdd k x y

    def tickCat : run Π (+ n : Nat) → Π (+ s : Bytes) → U64 :=
      λ (+ n : Nat) → λ (+ s : Bytes) →
        match n motive (λ _ → U64)
          | 0 =>
              (match (bytesEq s b"ABXY") motive (λ _ → U64)
                | wtrue => toU64 1
                | wfalse => bytesLen s)
          | suc k =>
              (match k motive (λ _ → U64)
                | 0 => tickCat k (bytesCat s b"XY")
                | suc j => tockCat j (bytesCat s b"Q"))

    def tockCat : run Π (+ n : Nat) → Π (+ s : Bytes) → U64 :=
      λ (+ n : Nat) → λ (+ s : Bytes) →
        match n motive (λ _ → U64)
          | 0 => bytesLen s
          | suc k => tickCat k s

    def downSwap : run Π (+ n : Nat) → Π (+ x : U64) → Π (+ y : U64) → U64 :=
      λ (+ n : Nat) → λ (+ x : U64) → λ (+ y : U64) →
        match n motive (λ _ → U64)
          | 0 => x
          | suc k =>
              (match k motive (λ _ → U64)
                | 0 => downSwap k (subi y x) (noti x)
                | suc j => upSwap j x y)

    def upSwap : run Π (+ n : Nat) → Π (+ x : U64) → Π (+ y : U64) → U64 :=
      λ (+ n : Nat) → λ (+ x : U64) → λ (+ y : U64) →
        match n motive (λ _ → U64)
          | 0 => x
          | suc k => downSwap k x y

    def tickCat3 : run Π (+ n : Nat) → Π (+ s : Bytes) → U64 :=
      λ (+ n : Nat) → λ (+ s : Bytes) →
        match n motive (λ _ → U64)
          | 0 =>
              (match (bytesEq s b"[AB]") motive (λ _ → U64)
                | wtrue => toU64 1
                | wfalse => bytesLen s)
          | suc k =>
              (match k motive (λ _ → U64)
                | 0 => tickCat3 k (bytesCat (bytesCat b"[" s) b"]")
                | suc j => tockCat3 j s)

    def tockCat3 : run Π (+ n : Nat) → Π (+ s : Bytes) → U64 :=
      λ (+ n : Nat) → λ (+ s : Bytes) →
        match n motive (λ _ → U64)
          | 0 => bytesLen s
          | suc k => tickCat3 k s
    """

    calls = [
      {"downSub", [{:nat, "1"}, {:u64, "0"}], :u64},
      {"downSub", [{:nat, "1"}, {:u64, "5"}], :u64},
      {"upSub", [{:nat, "2"}, {:u64, "0"}], :u64},
      {"downAdd", [{:nat, "1"}, {:u64, "9223372036854775808"}, {:u64, "5"}], :u64},
      {"downAdd", [{:nat, "1"}, {:u64, "5"}, {:u64, "9223372036854775808"}], :u64},
      {"upAdd", [{:nat, "2"}, {:u64, "9223372036854775808"}, {:u64, "5"}], :u64},
      {"tickCat", [{:nat, "1"}, {:slice, "AB"}], :u64},
      {"tickCat", [{:nat, "2"}, {:slice, "AB"}], :u64},
      {"downSwap", [{:nat, "1"}, {:u64, "10"}, {:u64, "3"}], :u64},
      {"tickCat3", [{:nat, "1"}, {:slice, "AB"}], :u64}
    ]

    {dir, cob} = emit!(src)
    assert_matches(dir, cob, calls)
  end

  @tag skip: @cobc_skip
  test "packed components with secondary exports of differing arities and types match Muro.Run" do
    src = """
    def countLen : run Π (n : Nat) → U64 :=
      λ (n : Nat) →
        match n motive (λ _ → U64)
          | 0 => bytesLen b"abcd"
          | suc k => addLen k b"xy"

    def addLen : run Π (n : Nat) → Π (+ s : Bytes) → U64 :=
      λ (n : Nat) → λ (+ s : Bytes) →
        match n motive (λ _ → U64)
          | 0 => bytesLen s
          | suc k => countLen k

    def swapLoop : run Π (n : Nat) → Π (+ a : U64) → Π (+ b : U64) → U64 :=
      λ (n : Nat) → λ (+ a : U64) → λ (+ b : U64) →
        match n motive (λ _ → U64)
          | 0 => a
          | suc k => swapLoop k b a

    def swapPair : run Π (n : Nat) → U64 :=
      λ (n : Nat) → swapLoop n (toU64 11) (toU64 22)

    def evenM : run Π (n : Nat) → U8 :=
      λ (n : Nat) →
        match n motive (λ _ → U8)
          | 0 => toU8 1
          | suc k => oddM k

    def oddM : run Π (n : Nat) → U8 :=
      λ (n : Nat) →
        match n motive (λ _ → U8)
          | 0 => toU8 0
          | suc k => evenM k
    """

    calls = [
      {"countLen", [{:nat, "0"}], :u64},
      {"countLen", [{:nat, "1"}], :u64},
      {"countLen", [{:nat, "2"}], :u64},
      {"addLen", [{:nat, "0"}, {:slice, "hello"}], :u64},
      {"addLen", [{:nat, "1"}, {:slice, "hello"}], :u64},
      {"addLen", [{:nat, "3"}, {:slice, ""}], :u64},
      {"swapPair", [{:nat, "0"}], :u64},
      {"swapPair", [{:nat, "3"}], :u64},
      {"swapLoop", [{:nat, "4"}, {:u64, "7"}, {:u64, "9"}], :u64},
      {"evenM", [{:nat, "6"}], :u8},
      {"oddM", [{:nat, "6"}], :u8},
      {"oddM", [{:nat, "7"}], :u8}
    ]

    {dir, cob} = emit!(src)
    text = File.read!(cob)

    # Every secondary ENTRY takes its arguments from the leading shared slots.
    # countLen/addLen and evenM/oddM are mutual tail calls. swapPair calls
    # swapLoop, so those two share one program as well. Each component keeps
    # one host and one secondary ENTRY.
    entries = Regex.scan(~r/ENTRY "(MI-[A-Z0-9-]+)" USING BY REFERENCE ([A-Z0-9 ]+)\./, text)
    assert length(entries) == 3, text

    for [_, name, using] <- entries do
      args = String.split(using, " ")
      expected = Enum.map(1..length(args), &"S#{&1}")
      assert args == expected, "#{name} uses #{using}"
    end

    refute text =~ ~r/^01 E\d+-(P\d+|RET)/m

    assert_matches(dir, cob, calls)

    # The same programs under cobc -debug, which checks linkage sizes.
    expected =
      Enum.map(calls, fn {name, args, _ret} -> run!(Path.join(dir, "book.muro"), name, args) end)

    drv = Path.join(dir, "dbg_drv.cob")
    bin = Path.join(dir, "dbg_drv")
    File.write!(drv, driver(calls))

    {out, status} =
      System.cmd(cobc!(), ["-x", "-free", "-debug", "-o", bin, drv, cob], stderr_to_stdout: true)

    assert status == 0, out
    {run, st} = System.cmd(bin, [], stderr_to_stdout: true)
    assert st == 0, run
    got = run |> String.split("\n", trim: true) |> Enum.map(&String.trim/1)
    assert got == Enum.with_index(expected, fn want, i -> "C#{i} #{want}" end)
  end

  @tag skip: @cobc_skip
  test "empty and out-of-range slice views run under cobc -debug" do
    src = """
    def tilEmpty : run U64 := sliceLen (sliceUntil b"" (toU8 32))
    def aftEmpty : run U64 := sliceLen (sliceAfter b"" (toU8 32))
    def tilPast : run Π (+ s : Bytes) → U64 :=
      λ (+ s : Bytes) → sliceLen (sliceUntil (slice s (toU64 9) (toU64 2)) (toU8 32))
    def aftPast : run Π (+ s : Bytes) → U64 :=
      λ (+ s : Bytes) → sliceLen (sliceAfter (slice s (toU64 9) (toU64 2)) (toU8 32))
    def tilZero : run Π (+ s : Bytes) → U64 :=
      λ (+ s : Bytes) → sliceLen (sliceUntil (slice s (toU64 4) (toU64 0)) (toU8 32))
    def tilIn : run Π (+ s : Bytes) → U64 :=
      λ (+ s : Bytes) → sliceLen (sliceUntil s (toU8 32))
    """

    {dir, cob} = emit!(src)

    driver = """
    >>SOURCE FORMAT FREE
    IDENTIFICATION DIVISION.
    PROGRAM-ID. DRV.
    DATA DIVISION.
    WORKING-STORAGE SECTION.
    01 R USAGE BINARY-DOUBLE UNSIGNED.
    01 Z PIC Z(19)9.
    01 REQ.
       03 REQ-L USAGE BINARY-LONG UNSIGNED.
       03 REQ-B PIC X(4096).
    PROCEDURE DIVISION.
        CALL "TILEMPTY" USING BY REFERENCE R
        MOVE R TO Z
        DISPLAY "tilEmpty " FUNCTION TRIM(Z)
        CALL "AFTEMPTY" USING BY REFERENCE R
        MOVE R TO Z
        DISPLAY "aftEmpty " FUNCTION TRIM(Z)
        MOVE 5 TO REQ-L
        MOVE "ab cd" TO REQ-B(1:5)
        CALL "TILPAST" USING BY REFERENCE REQ R
        MOVE R TO Z
        DISPLAY "tilPast " FUNCTION TRIM(Z)
        CALL "AFTPAST" USING BY REFERENCE REQ R
        MOVE R TO Z
        DISPLAY "aftPast " FUNCTION TRIM(Z)
        CALL "TILZERO" USING BY REFERENCE REQ R
        MOVE R TO Z
        DISPLAY "tilZero " FUNCTION TRIM(Z)
        CALL "TILIN" USING BY REFERENCE REQ R
        MOVE R TO Z
        DISPLAY "tilIn " FUNCTION TRIM(Z)
        STOP RUN.
    END PROGRAM DRV.
    """

    book = Path.join(dir, "book.muro")
    assert {:ok, "0"} = Muro.Run.eval(book, "tilEmpty", [])
    assert {:ok, "0"} = Muro.Run.eval(book, "aftEmpty", [])

    drv = Path.join(dir, "dbg_drv.cob")
    bin = Path.join(dir, "dbg_drv")
    File.write!(drv, driver)

    {out, status} =
      System.cmd(cobc!(), ["-x", "-free", "-debug", "-o", bin, drv, cob], stderr_to_stdout: true)

    assert status == 0, out
    {run, st} = System.cmd(bin, [], stderr_to_stdout: true)
    assert st == 0, run

    assert run |> String.split("\n", trim: true) |> Enum.map(&String.trim/1) == [
             "tilEmpty 0",
             "aftEmpty 0",
             "tilPast 0",
             "aftPast 0",
             "tilZero 0",
             "tilIn 2"
           ]
  end

  @tag skip: @cobc_skip
  test "separated exported runs with overlapping shared helpers and literal prefix tests match Muro.Run" do
    src = """
    def sharedAB : run internal Π (+ x : U64) → U64 :=
      λ (+ x : U64) → addi (muli x (toU64 3)) (toU64 10)

    def sharedBC : run internal Π (+ x : U64) → U64 :=
      λ (+ x : U64) → addi (muli x (toU64 5)) (toU64 20)

    def expA : run Π (+ x : U64) → U64 :=
      λ (+ x : U64) →
        match (lti x (toU64 5)) motive (λ _ → U64)
          | wtrue => sharedAB (sharedAB x)
          | wfalse => addi (sharedAB x) (toU64 1)

    def expB : run Π (+ x : U64) → U64 :=
      λ (+ x : U64) →
        match (lti x (toU64 5)) motive (λ _ → U64)
          | wtrue => sharedAB (sharedBC x)
          | wfalse => addi (sharedBC x) (sharedAB x)

    def expC : run Π (+ x : U64) → U64 :=
      λ (+ x : U64) →
        match (lti x (toU64 5)) motive (λ _ → U64)
          | wtrue => sharedBC (sharedBC x)
          | wfalse => addi (sharedBC x) (toU64 2)

    def has-prefix : run internal Π (+ s : Slice) → Π (+ p : Slice) → WBool :=
      λ (+ s : Slice) → λ (+ p : Slice) →
        match (lei (sliceLen p) (sliceLen s)) motive (λ _ → WBool)
          | wtrue => sliceEq (slice s (toU64 0) (sliceLen p)) p
          | wfalse => wfalse

    def starts-with : run internal Π (+ s : Slice) → Π (+ p : Slice) → WBool :=
      λ (+ s : Slice) → λ (+ p : Slice) → sliceEq s p

    def checkPrefix : run Π (+ s : Slice) → U8 :=
      λ (+ s : Slice) →
        match (has-prefix s b"BREW ") motive (λ _ → U8)
          | wtrue => toU8 1
          | wfalse => toU8 0

    def checkEmptyPrefix : run Π (+ s : Slice) → U8 :=
      λ (+ s : Slice) →
        match (has-prefix s b"") motive (λ _ → U8)
          | wtrue => toU8 1
          | wfalse => toU8 0

    def checkExactOnly : run Π (+ s : Slice) → U8 :=
      λ (+ s : Slice) →
        match (starts-with s b"BREW ") motive (λ _ → U8)
          | wtrue => toU8 1
          | wfalse => toU8 0
    """

    calls = [
      {"expA", [{:u64, "2"}], :u64},
      {"expA", [{:u64, "7"}], :u64},
      {"expB", [{:u64, "2"}], :u64},
      {"expB", [{:u64, "7"}], :u64},
      {"expC", [{:u64, "2"}], :u64},
      {"expC", [{:u64, "7"}], :u64},
      {"checkPrefix", [{:slice, "BREW /pot-0"}], :u8},
      {"checkPrefix", [{:slice, "BREW"}], :u8},
      {"checkPrefix", [{:slice, ""}], :u8},
      {"checkEmptyPrefix", [{:slice, ""}], :u8},
      {"checkEmptyPrefix", [{:slice, "abc"}], :u8},
      {"checkExactOnly", [{:slice, "BREW "}], :u8},
      {"checkExactOnly", [{:slice, "BREW /pot-0"}], :u8}
    ]

    {dir, cob} = emit!(src)
    text = File.read!(cob)
    refute text =~ ~s(ENTRY "MI-)
    assert_matches(dir, cob, calls)
  end

  test "recursive exports sharing a self-tail helper and recursive prefix checks compile with cobc -debug" do
    src = """
    def loop : run internal Π (n : Nat) → U64 :=
      λ (n : Nat) →
        match n motive (λ _ → U64)
          | 0 => toU64 0
          | suc k => loop k

    def a : run Π (n : Nat) → U64 :=
      λ (n : Nat) →
        match n motive (λ _ → U64)
          | 0 => loop (suc (suc 0))
          | suc k => addi (a k) (toU64 1)

    def b : run Π (n : Nat) → U64 :=
      λ (n : Nat) →
        match n motive (λ _ → U64)
          | 0 => loop (suc 0)
          | suc k => addi (b k) (toU64 2)

    def starts-with : run internal Π (+ s : Slice) → Π (+ p : Slice) → WBool :=
      λ (+ s : Slice) → λ (+ p : Slice) →
        match (lei (sliceLen p) (sliceLen s)) motive (λ _ → WBool)
          | wtrue => sliceEq (slice s (toU64 0) (sliceLen p)) p
          | wfalse => wfalse

    def walk : run Π (n : Nat) → Π (+ s : Slice) → U8 :=
      λ (n : Nat) → λ (+ s : Slice) →
        match n motive (λ _ → U8)
          | 0 =>
            (match (starts-with s b"AB") motive (λ _ → U8)
              | wtrue => toU8 1
              | wfalse => toU8 0)
          | suc k => addi (walk k s) (toU8 1)

    def starts-with-direct : run Π (+ s : Slice) → Π (+ p : Slice) → WBool :=
      λ (+ s : Slice) → λ (+ p : Slice) →
        match (lei (sliceLen p) (sliceLen s)) motive (λ _ → WBool)
          | wtrue => sliceEq (slice s (toU64 0) (sliceLen p)) p
          | wfalse => wfalse

    def walkDirect : run Π (n : Nat) → Π (+ s : Slice) → U8 :=
      λ (n : Nat) → λ (+ s : Slice) →
        match n motive (λ _ → U8)
          | 0 =>
            (match (starts-with-direct s b"AB") motive (λ _ → U8)
              | wtrue => toU8 1
              | wfalse => toU8 0)
          | suc k => addi (walkDirect k s) (toU8 1)
    """

    calls = [
      {"a", [{:nat, "0"}], :u64},
      {"a", [{:nat, "3"}], :u64},
      {"b", [{:nat, "3"}], :u64},
      {"walk", [{:nat, "0"}, {:slice, "ABC"}], :u8},
      {"walk", [{:nat, "2"}, {:slice, "BA"}], :u8},
      {"walk", [{:nat, "1"}, {:slice, "A"}], :u8},
      {"walkDirect", [{:nat, "0"}, {:slice, "ABC"}], :u8},
      {"walkDirect", [{:nat, "2"}, {:slice, "B"}], :u8}
    ]

    {dir, cob} = emit!(src)
    assert_matches(dir, cob, calls)

    expected =
      Enum.map(calls, fn {name, args, _ret} -> run!(Path.join(dir, "book.muro"), name, args) end)

    drv = Path.join(dir, "dbg_drv.cob")
    bin = Path.join(dir, "dbg_drv")
    File.write!(drv, driver(calls))

    {out, status} =
      System.cmd(cobc!(), ["-x", "-free", "-debug", "-o", bin, drv, cob], stderr_to_stdout: true)

    assert status == 0, out
    {run, st} = System.cmd(bin, [], stderr_to_stdout: true)
    assert st == 0, run

    got =
      run
      |> String.split("
",
        trim: true
      )
      |> Enum.map(&String.trim/1)

    assert got == Enum.with_index(expected, fn want, i -> "C#{i} #{want}" end)
  end

  test "a cloned helper packed beside an export runs through its wrapper with cobc -debug" do
    src = """
    def leaf : run Π (+ x : U64) → U64 :=
    λ (+ x : U64) → addi x (toU64 7)

    def h : run internal Π (n : Nat) → U64 :=
    λ (n : Nat) →
    match n motive (λ _ → U64)
      | 0 => leaf (toU64 1)
      | suc k => h k

    def a : run Π (n : Nat) → U64 :=
    λ (n : Nat) →
    match n motive (λ _ → U64)
      | 0 => h (suc (suc 0))
      | suc k => addi (a k) (h (suc 0))

    def b : run Π (n : Nat) → U64 :=
    λ (n : Nat) →
    match n motive (λ _ → U64)
      | 0 => h 0
      | suc k => addi (b k) (h 0)
    """

    calls = [
      {"a", [{:nat, "0"}], :u64},
      {"a", [{:nat, "2"}], :u64},
      {"b", [{:nat, "0"}], :u64},
      {"b", [{:nat, "3"}], :u64}
    ]

    {dir, cob} = emit!(src)
    assert_matches(dir, cob, calls)

    expected =
      Enum.map(calls, fn {name, args, _ret} -> run!(Path.join(dir, "book.muro"), name, args) end)

    drv = Path.join(dir, "dbg_drv.cob")
    bin = Path.join(dir, "dbg_drv")
    File.write!(drv, driver(calls))

    {out, status} =
      System.cmd(cobc!(), ["-x", "-free", "-debug", "-o", bin, drv, cob], stderr_to_stdout: true)

    assert status == 0, out
    {run, st} = System.cmd(bin, [], stderr_to_stdout: true)
    assert st == 0, run

    got =
      run
      |> String.split("\n", trim: true)
      |> Enum.map(&String.trim/1)

    assert got == Enum.with_index(expected, fn want, i -> "C#{i} #{want}" end)
  end

  test "overlapping cloned helpers packed beside each other run with cobc -debug" do
    src = """
    def step : run internal Π (n : Nat) → U64 :=
    λ (n : Nat) →
    match n motive (λ _ → U64)
      | 0 => toU64 3
      | suc k => step k

    def loop : run internal Π (n : Nat) → U64 :=
    λ (n : Nat) →
    match n motive (λ _ → U64)
      | 0 => step (suc 0)
      | suc k => loop k

    def a : run Π (n : Nat) → U64 :=
    λ (n : Nat) →
    match n motive (λ _ → U64)
      | 0 => loop 0
      | suc k => addi (a k) (toU64 1)

    def b : run Π (n : Nat) → U64 :=
    λ (n : Nat) →
    match n motive (λ _ → U64)
      | 0 => addi (loop (suc 0)) (step 0)
      | suc k => addi (b k) (toU64 2)

    def c : run Π (n : Nat) → U64 :=
    λ (n : Nat) →
    match n motive (λ _ → U64)
      | 0 => step (suc (suc 0))
      | suc k => addi (c k) (toU64 3)
    """

    calls = [
      {"a", [{:nat, "0"}], :u64},
      {"b", [{:nat, "0"}], :u64},
      {"c", [{:nat, "0"}], :u64},
      {"b", [{:nat, "2"}], :u64}
    ]

    {dir, cob} = emit!(src)
    assert_matches(dir, cob, calls)

    expected =
      Enum.map(calls, fn {name, args, _ret} -> run!(Path.join(dir, "book.muro"), name, args) end)

    drv = Path.join(dir, "dbg_drv.cob")
    bin = Path.join(dir, "dbg_drv")
    File.write!(drv, driver(calls))

    {out, status} =
      System.cmd(cobc!(), ["-x", "-free", "-debug", "-o", bin, drv, cob], stderr_to_stdout: true)

    assert status == 0, out
    {run, st} = System.cmd(bin, [], stderr_to_stdout: true)
    assert st == 0, run

    got =
      run
      |> String.split("\n", trim: true)
      |> Enum.map(&String.trim/1)

    assert got == Enum.with_index(expected, fn want, i -> "C#{i} #{want}" end)
  end

  test "fresh clone ids stay distinct from mutual tail call entries with cobc -debug" do
    src = """
    def even-m : run Π (n : Nat) → U64 :=
    λ (n : Nat) →
    match n motive (λ _ → U64)
      | 0 => toU64 1
      | suc k => odd-m k

    def odd-m : run Π (n : Nat) → U64 :=
    λ (n : Nat) →
    match n motive (λ _ → U64)
      | 0 => toU64 0
      | suc k => even-m k

    def mi-odd : run internal Π (n : Nat) → U64 :=
    λ (n : Nat) →
    match n motive (λ _ → U64)
      | 0 => toU64 5
      | suc k => mi-odd k

    def m : run Π (n : Nat) → U64 :=
    λ (n : Nat) →
    match n motive (λ _ → U64)
      | 0 => mi-odd (suc 0)
      | suc k => addi (m k) (toU64 1)

    def n1 : run Π (n : Nat) → U64 :=
    λ (n : Nat) →
    match n motive (λ _ → U64)
      | 0 => mi-odd 0
      | suc k => addi (n1 k) (toU64 2)
    """

    calls = [
      {"even-m", [{:nat, "3"}], :u64},
      {"odd-m", [{:nat, "3"}], :u64},
      {"m", [{:nat, "0"}], :u64},
      {"n1", [{:nat, "0"}], :u64},
      {"m", [{:nat, "2"}], :u64}
    ]

    {dir, cob} = emit!(src)
    assert_matches(dir, cob, calls)

    expected =
      Enum.map(calls, fn {name, args, _ret} -> run!(Path.join(dir, "book.muro"), name, args) end)

    drv = Path.join(dir, "dbg_drv.cob")
    bin = Path.join(dir, "dbg_drv")
    File.write!(drv, driver(calls))

    {out, status} =
      System.cmd(cobc!(), ["-x", "-free", "-debug", "-o", bin, drv, cob], stderr_to_stdout: true)

    assert status == 0, out
    {run, st} = System.cmd(bin, [], stderr_to_stdout: true)
    assert st == 0, run

    got =
      run
      |> String.split("\n", trim: true)
      |> Enum.map(&String.trim/1)

    assert got == Enum.with_index(expected, fn want, i -> "C#{i} #{want}" end)
  end

  @tag skip: @cobc_skip
  test "memchr scans, reused splits, and in-place trim match Muro.Run" do
    src = """
    def is-ws : run Π (+ b : U8) → WBool :=
      λ (+ b : U8) →
        match (eqi b (toU8 32)) motive (λ _ → WBool)
          | wtrue => wtrue
          | wfalse =>
              (match (eqi b (toU8 9)) motive (λ _ → WBool)
                | wtrue => wtrue
                | wfalse => eqi b (toU8 13))

    def trim-left : run Π (fuel : Nat) → Π (+ s : Slice) → Slice :=
      λ (fuel : Nat) → λ (+ s : Slice) →
        match fuel motive (λ _ → Slice)
          | 0 => s
          | suc f1 =>
              (match (sliceGet s (toU64 0)) motive (λ _ → Slice)
                | wsome c =>
                    (match (is-ws c) motive (λ _ → Slice)
                      | wtrue => trim-left f1 (slice s (toU64 1) (subi (sliceLen s) (toU64 1)))
                      | wfalse => s)
                | wnone => s)

    def trim-right : run Π (fuel : Nat) → Π (+ s : Slice) → Slice :=
      λ (fuel : Nat) → λ (+ s : Slice) →
        match fuel motive (λ _ → Slice)
          | 0 => s
          | suc f1 =>
              (match (eqi (sliceLen s) (toU64 0)) motive (λ _ → Slice)
                | wtrue => s
                | wfalse =>
                    (match (sliceGet s (subi (sliceLen s) (toU64 1))) motive (λ _ → Slice)
                      | wsome c =>
                          (match (is-ws c) motive (λ _ → Slice)
                            | wtrue => trim-right f1 (slice s (toU64 0) (subi (sliceLen s) (toU64 1)))
                            | wfalse => s)
                      | wnone => s))

    def trim : run Π (+ s : Slice) → Slice :=
      λ (+ s : Slice) → trim-right (toNat (sliceLen s)) (trim-left (toNat (sliceLen s)) s)

    def both : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        addi (sliceLen (sliceUntil s (toU8 44))) (sliceLen (sliceAfter s (toU8 44)))

    def aftFirst : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        addi (sliceLen (sliceAfter s (toU8 44))) (sliceLen (sliceUntil s (toU8 44)))

    def branched : run Π (+ s : Slice) → Π (+ flag : U64) → U64 :=
      λ (+ s : Slice) → λ (+ flag : U64) →
        match (eqi flag (toU64 0)) motive (λ _ → U64)
          | wtrue => sliceLen (sliceUntil s (toU8 44))
          | wfalse => sliceLen (sliceAfter s (toU8 44))

    def dyn : run Π (+ s : Slice) → Π (+ d : U8) → U64 :=
      λ (+ s : Slice) → λ (+ d : U8) → sliceLen (sliceUntil s d)

    def past : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        sliceLen (sliceAfter (slice s (toU64 0) (toU64 3)) (toU8 44))

    def trimmed : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) → sliceLen (trim s)

    def trimIs : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        match (sliceEq (trim s) b"ab") motive (λ _ → U64)
          | wtrue => toU64 1
          | wfalse => toU64 0

    def walk : run Π (fuel : Nat) → Π (+ s : Slice) → Π (+ a : U64) → U64 :=
      λ (fuel : Nat) → λ (+ s : Slice) → λ (+ a : U64) →
        match fuel motive (λ _ → U64)
          | 0 => a
          | suc f1 => walk f1 (sliceAfter s (toU8 44)) (addi a (sliceLen (sliceUntil s (toU8 44))))
    """

    ab = <<32, 9, 97, 98, 13>>
    ws = <<32, 9, 13, 32>>
    lf = <<97, 98, 10>>

    calls = [
      {"both", [{:slice, "ab,cd"}], :u64},
      {"both", [{:slice, "abcd"}], :u64},
      {"both", [{:slice, ""}], :u64},
      {"both", [{:slice, ",ab"}], :u64},
      {"both", [{:slice, "ab,"}], :u64},
      {"aftFirst", [{:slice, "ab,cd"}], :u64},
      {"aftFirst", [{:slice, "abcd"}], :u64},
      {"aftFirst", [{:slice, ""}], :u64},
      {"aftFirst", [{:slice, ",ab"}], :u64},
      {"branched", [{:slice, "ab,cd"}, {:u64, "0"}], :u64},
      {"branched", [{:slice, "ab,cd"}, {:u64, "1"}], :u64},
      {"branched", [{:slice, ""}, {:u64, "1"}], :u64},
      {"dyn", [{:slice, "ab,cd"}, {:u8, "44"}], :u64},
      {"dyn", [{:slice, "ab,cd"}, {:u8, "120"}], :u64},
      {"past", [{:slice, "abc,XXXX"}], :u64},
      {"past", [{:slice, "a,bcXXXX"}], :u64},
      {"past", [{:slice, "abc"}], :u64},
      {"trimmed", [{:slice, ab}], :u64},
      {"trimmed", [{:slice, ws}], :u64},
      {"trimmed", [{:slice, ""}], :u64},
      {"trimmed", [{:slice, "a b"}], :u64},
      {"trimmed", [{:slice, lf}], :u64},
      {"trimIs", [{:slice, ab}], :u64},
      {"trimIs", [{:slice, "ab"}], :u64},
      {"trimIs", [{:slice, "abc"}], :u64},
      {"walk", [{:nat, "5"}, {:slice, "a,b,c"}, {:u64, "0"}], :u64}
    ]

    {dir, cob} = emit!(src)
    assert_matches(dir, cob, calls)
    assert_matches(dir, cob, calls, ["-O2", "-fstatic-call"])
    assert_matches(dir, cob, calls, ["-debug", "-fstatic-call"])
  end

  @tag skip: @cobc_skip
  test "literal case folding and a reused trim scan match Muro.Run" do
    src = """
    def lower-u8 : run Π (+ b : U8) → U8 :=
      λ (+ b : U8) →
        match (lei (toU8 65) b) motive (λ _ → U8)
          | wtrue =>
              (match (lei b (toU8 90)) motive (λ _ → U8)
                | wtrue => addi b (toU8 32)
                | wfalse => b)
          | wfalse => b

    def eq-ci-from : run Π (fuel : Nat) → Π (+ a : Slice) → Π (+ b : Slice) → Π (+ i : U64) → WBool :=
      λ (fuel : Nat) → λ (+ a : Slice) → λ (+ b : Slice) → λ (+ i : U64) →
        match fuel motive (λ _ → WBool)
          | 0 => wtrue
          | suc f1 =>
              (match (sliceGet a i) motive (λ _ → WBool)
                | wsome ca =>
                    (match (sliceGet b i) motive (λ _ → WBool)
                      | wsome cb =>
                          (match (eqi (lower-u8 ca) (lower-u8 cb)) motive (λ _ → WBool)
                            | wtrue => eq-ci-from f1 a b (addi i (toU64 1))
                            | wfalse => wfalse)
                      | wnone => wfalse)
                | wnone => wfalse)

    def eq-ci : run Π (+ a : Slice) → Π (+ b : Slice) → WBool :=
      λ (+ a : Slice) → λ (+ b : Slice) →
        match (eqi (sliceLen a) (sliceLen b)) motive (λ _ → WBool)
          | wtrue => eq-ci-from (toNat (sliceLen a)) a b (toU64 0)
          | wfalse => wfalse

    def is-ws : run Π (+ b : U8) → WBool :=
      λ (+ b : U8) →
        match (eqi b (toU8 32)) motive (λ _ → WBool)
          | wtrue => wtrue
          | wfalse =>
              (match (eqi b (toU8 9)) motive (λ _ → WBool)
                | wtrue => wtrue
                | wfalse => eqi b (toU8 13))

    def trim-left : run Π (fuel : Nat) → Π (+ s : Slice) → Slice :=
      λ (fuel : Nat) → λ (+ s : Slice) →
        match fuel motive (λ _ → Slice)
          | 0 => s
          | suc f1 =>
              (match (sliceGet s (toU64 0)) motive (λ _ → Slice)
                | wsome c =>
                    (match (is-ws c) motive (λ _ → Slice)
                      | wtrue => trim-left f1 (slice s (toU64 1) (subi (sliceLen s) (toU64 1)))
                      | wfalse => s)
                | wnone => s)

    def trim-right : run Π (fuel : Nat) → Π (+ s : Slice) → Slice :=
      λ (fuel : Nat) → λ (+ s : Slice) →
        match fuel motive (λ _ → Slice)
          | 0 => s
          | suc f1 =>
              (match (eqi (sliceLen s) (toU64 0)) motive (λ _ → Slice)
                | wtrue => s
                | wfalse =>
                    (match (sliceGet s (subi (sliceLen s) (toU64 1))) motive (λ _ → Slice)
                      | wsome c =>
                          (match (is-ws c) motive (λ _ → Slice)
                            | wtrue => trim-right f1 (slice s (toU64 0) (subi (sliceLen s) (toU64 1)))
                            | wfalse => s)
                      | wnone => s))

    def trim : run Π (+ s : Slice) → Slice :=
      λ (+ s : Slice) → trim-right (toNat (sliceLen s)) (trim-left (toNat (sliceLen s)) s)

    def same : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        match (eq-ci s b"accept-additions") motive (λ _ → U64)
          | wtrue => toU64 1
          | wfalse => toU64 0

    def queued : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        match (eq-ci b"q" s) motive (λ _ → U64)
          | wtrue => toU64 1
          | wfalse => toU64 0

    def digit : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        match (eq-ci s b"A1") motive (λ _ → U64)
          | wtrue => toU64 1
          | wfalse => toU64 0

    def empty : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        match (eq-ci s b"") motive (λ _ → U64)
          | wtrue => toU64 1
          | wfalse => toU64 0

    def held : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        match (eqi (sliceLen (trim (sliceUntil s (toU8 44)))) (toU64 0)) motive (λ _ → U64)
          | wtrue => sliceLen (trim (sliceAfter s (toU8 44)))
          | wfalse => sliceLen (trim (sliceUntil s (toU8 44)))
    """

    calls = [
      {"same", [{:slice, "accept-additions"}], :u64},
      {"same", [{:slice, "Accept-Additions"}], :u64},
      {"same", [{:slice, "AcCePt-AdDiTiOnS"}], :u64},
      {"same", [{:slice, "accept-additions!"}], :u64},
      {"same", [{:slice, "accept-addition"}], :u64},
      {"same", [{:slice, ""}], :u64},
      {"queued", [{:slice, "Q"}], :u64},
      {"queued", [{:slice, "q"}], :u64},
      {"queued", [{:slice, "x"}], :u64},
      {"queued", [{:slice, ""}], :u64},
      {"digit", [{:slice, "a1"}], :u64},
      {"digit", [{:slice, "A1"}], :u64},
      {"digit", [{:slice, "a2"}], :u64},
      {"empty", [{:slice, ""}], :u64},
      {"empty", [{:slice, "a"}], :u64},
      {"held", [{:slice, "ab,cd"}], :u64},
      {"held", [{:slice, "  ,x"}], :u64},
      {"held", [{:slice, ",x"}], :u64},
      {"held", [{:slice, "abc"}], :u64},
      {"held", [{:slice, ""}], :u64},
      {"held", [{:slice, " \t,"}], :u64}
    ]

    {dir, cob} = emit!(src)
    assert_matches(dir, cob, calls)
    assert_matches(dir, cob, calls, ["-O2", "-fstatic-call"])
    assert_matches(dir, cob, calls, ["-debug", "-fstatic-call"])
  end

  @tag skip: @cobc_skip
  test "reused scans across plain internal PERFORM calls are not clobbered by callee parameter slots" do
    src = """
    def is-ws : run Π (+ b : U8) → WBool :=
      λ (+ b : U8) →
        match (eqi b (toU8 32)) motive (λ _ → WBool)
          | wtrue => wtrue
          | wfalse =>
              (match (eqi b (toU8 9)) motive (λ _ → WBool)
                | wtrue => wtrue
                | wfalse => eqi b (toU8 13))

    def trim-left : run Π (fuel : Nat) → Π (+ s : Slice) → Slice :=
      λ (fuel : Nat) → λ (+ s : Slice) →
        match fuel motive (λ _ → Slice)
          | 0 => s
          | suc f1 =>
              (match (sliceGet s (toU64 0)) motive (λ _ → Slice)
                | wsome c =>
                    (match (is-ws c) motive (λ _ → Slice)
                      | wtrue => trim-left f1 (slice s (toU64 1) (subi (sliceLen s) (toU64 1)))
                      | wfalse => s)
                | wnone => s)

    def trim-right : run Π (fuel : Nat) → Π (+ s : Slice) → Slice :=
      λ (fuel : Nat) → λ (+ s : Slice) →
        match fuel motive (λ _ → Slice)
          | 0 => s
          | suc f1 =>
              (match (eqi (sliceLen s) (toU64 0)) motive (λ _ → Slice)
                | wtrue => s
                | wfalse =>
                    (match (sliceGet s (subi (sliceLen s) (toU64 1))) motive (λ _ → Slice)
                      | wsome c =>
                          (match (is-ws c) motive (λ _ → Slice)
                            | wtrue => trim-right f1 (slice s (toU64 0) (subi (sliceLen s) (toU64 1)))
                            | wfalse => s)
                      | wnone => s))

    def trim : run Π (+ s : Slice) → Slice :=
      λ (+ s : Slice) → trim-right (toNat (sliceLen s)) (trim-left (toNat (sliceLen s)) s)

    def parseItem : run Π (+ item : Slice) → U64 :=
      λ (+ item : Slice) →
        match (sliceEq item b"") motive (λ _ → U64)
          | wtrue => sliceLen (trim b"01234567890123456789")
          | wfalse =>
              (match (sliceEq (trim (sliceUntil item (toU8 59))) b"alpha") motive (λ _ → U64)
                | wtrue => addi (sliceLen (trim b"01234567890123456789")) (toU64 100)
                | wfalse =>
                    (match (sliceEq (trim (sliceAfter item (toU8 59))) b"beta") motive (λ _ → U64)
                      | wtrue => addi (sliceLen (trim b"01234567890123456789")) (toU64 200)
                      | wfalse => sliceLen (trim b"01234567890123456789")))

    def splitAround : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        (λ (+ part : Slice) →
          (λ (+ v : U64) →
            addi v (sliceLen (sliceAfter s (toU8 44))))
          (parseItem part))
        (trim (sliceUntil s (toU8 44)))

    def splitLoop : run Π (fuel : Nat) → Π (+ s : Slice) → Π (+ acc : U64) → U64 :=
      λ (fuel : Nat) → λ (+ s : Slice) → λ (+ acc : U64) →
        match fuel motive (λ _ → U64)
          | 0 => acc
          | suc f1 =>
              (match (eqi (sliceLen s) (toU64 0)) motive (λ _ → U64)
                | wtrue => acc
                | wfalse =>
                    (λ (+ part : Slice) →
                      (λ (+ v : U64) →
                        splitLoop f1 (sliceAfter s (toU8 44)) (addi acc v))
                      (parseItem part))
                    (trim (sliceUntil s (toU8 44))))

    def otherCaller : run Π (+ x : Slice) → U64 :=
      λ (+ x : Slice) → parseItem x
    """

    calls = [
      {"splitAround", [{:slice, "alpha,tail"}], :u64},
      {"splitAround", [{:slice, " alpha ; x , tail "}], :u64},
      {"splitAround", [{:slice, "x;beta,rest"}], :u64},
      {"splitAround", [{:slice, "alpha"}], :u64},
      {"splitAround", [{:slice, ",tail"}], :u64},
      {"splitAround", [{:slice, ""}], :u64},
      {"splitLoop", [{:nat, "5"}, {:slice, "alpha;x,y;beta,other"}, {:u64, "0"}], :u64},
      {"splitLoop", [{:nat, "5"}, {:slice, " alpha , ;beta , "}, {:u64, "0"}], :u64},
      {"otherCaller", [{:slice, "alpha;1"}], :u64}
    ]

    {dir, cob} = emit!(src)
    assert_matches(dir, cob, calls)
    assert_matches(dir, cob, calls, ["-O2", "-fstatic-call"])
    assert_matches(dir, cob, calls, ["-debug", "-fstatic-call"])
  end

  @tag skip: @cobc_skip
  test "constant-length literal concatenations, direct RET-B exports, aliasing, and capacity limits match Muro.Run" do
    full4096 = String.duplicate("Z", 4096)
    half2048 = String.duplicate("A", 2048)
    long_lit = "0123456789abcdef0123456789abcdef-extra-bytes-past-32"

    src =
      ~S"""
      def innerCat : run Π (+ a : Bytes) → Π (+ b : Bytes) → U64 :=
        λ (+ a : Bytes) → λ (+ b : Bytes) →
          bytesLen (bytesCat b"pre:" (bytesCat a (bytesCat b"\r\n\"'\\" (bytesCat b b":end"))))

      def twoLitLeft : run Π (+ a : Bytes) → U64 :=
        λ (+ a : Bytes) → bytesLen (bytesCat b"HDR:" a)

      def twoLitRight : run Π (+ a : Bytes) → U64 :=
        λ (+ a : Bytes) → bytesLen (bytesCat a b"\r\n")

      def directResp : run Π (+ body : Bytes) → Bytes :=
        λ (+ body : Bytes) →
          bytesCat b"HTTP/1.1 200 OK\r\n\r\n" (bytesCat body b"\r\n")

      def directJoin : run Π (+ a : Bytes) → Π (+ b : Bytes) → Bytes :=
        λ (+ a : Bytes) → λ (+ b : Bytes) →
          bytesCat (bytesCat a b": ") b

      def directPairJoin : run Π (+ a : Bytes) → Π (+ b : Bytes) → Bytes :=
        λ (+ a : Bytes) → λ (+ b : Bytes) →
          bytesCat b"[" (bytesCat a (bytesCat b"|" (bytesCat b b"]")))

      def directBranch : run Π (+ s : Bytes) → Π (+ mode : U8) → Bytes :=
        λ (+ s : Bytes) → λ (+ mode : U8) →
          match (eqi mode (toU8 0)) motive (λ _ → Bytes)
            | wtrue => bytesCat b"CAT:" (bytesCat s b"!")
            | wfalse =>
                (match (eqi mode (toU8 1)) motive (λ _ → Bytes)
                  | wtrue => b"CONST-LIT"
                  | wfalse =>
                      (match (eqi mode (toU8 2)) motive (λ _ → Bytes)
                        | wtrue => b""
                        | wfalse => s))

      def directNoSliceParam : run Π (flag : U8) → Bytes :=
        λ (flag : U8) →
          match (eqi flag (toU8 0)) motive (λ _ → Bytes)
            | wtrue => bytesCat b"alpha" (bytesCat b"-" b"omega")
            | wfalse => b"solo"

      def directStr : run Π (+ s : String) → String :=
        λ (+ s : String) → strCat "λ:" (strCat s ":→")

      def directStrEmpty : run Π (+ a : String) → Π (+ b : String) → String :=
        λ (+ a : String) → λ (+ b : String) → strCat a b

      def innerStrLen : run Π (+ s : String) → Nat :=
        λ (+ s : String) → strLen (strCat "café:" (strCat s ":λ"))

      def helperPart : run Π (n : Nat) → Π (+ s : Bytes) → Bytes :=
        λ (n : Nat) → λ (+ s : Bytes) →
          match n motive (λ _ → Bytes)
            | 0 => s
            | suc k => helperPart k s

      def packedDirect : run Π (+ s : Bytes) → Bytes :=
        λ (+ s : Bytes) →
          match (eqi (bytesLen s) (toU64 0)) motive (λ _ → Bytes)
            | wtrue => b"NONE"
            | wfalse => bytesCat b"PK:" (bytesCat (helperPart (suc 0) s) b":END")

      def tcoDirect : run Π (n : Nat) → Π (+ acc : Bytes) → Bytes :=
        λ (n : Nat) → λ (+ acc : Bytes) →
          match n motive (λ _ → Bytes)
            | 0 => bytesCat b"<" (bytesCat acc b">")
            | suc k => tcoDirect k (bytesCat acc b"x")

      def recLitCat : run Π (n : Nat) → Π (+ s : Bytes) → Bytes :=
        λ (n : Nat) → λ (+ s : Bytes) →
          match n motive (λ _ → Bytes)
            | 0 => s
            | suc k => bytesCat b"(" (bytesCat (recLitCat k s) b")")

      def recLitCatEq : run Π (+ n : Nat) → Π (+ s : Bytes) → U64 :=
        λ (+ n : Nat) → λ (+ s : Bytes) →
          (λ (+ r : Bytes) →
            match (bytesEq r b"((hi))") motive (λ _ → U64)
              | wtrue => toU64 1
              | wfalse => bytesLen r)
          (recLitCat n s)
      """ <>
        """
        def longCatEq : run Π (+ s : Bytes) → U64 :=
          λ (+ s : Bytes) →
            match (bytesEq (bytesCat b"#{long_lit}" s) b"#{long_lit}OK") motive (λ _ → U64)
              | wtrue => toU64 1
              | wfalse => toU64 0

        def fullPlusDyn : run Π (+ s : Bytes) → Bytes :=
          λ (+ s : Bytes) → bytesCat b"#{full4096}" s

        def halfPlusHalf : run Bytes :=
          bytesCat b"#{half2048}" b"#{half2048}"

        def overCapLits : run Bytes :=
          bytesCat b"#{half2048}" (bytesCat b"#{half2048}" b"!")
        """

    calls = [
      {"innerCat", [{:slice, "ab"}, {:slice, "cd"}], :u64},
      {"innerCat", [{:slice, ""}, {:slice, ""}], :u64},
      {"twoLitLeft", [{:slice, ""}], :u64},
      {"twoLitLeft", [{:slice, "xyz"}], :u64},
      {"twoLitRight", [{:slice, ""}], :u64},
      {"twoLitRight", [{:slice, "xyz"}], :u64},
      {"innerStrLen", [{:string, "a→b"}], :nat},
      {"innerStrLen", [{:string, ""}], :nat},
      {"recLitCatEq", [{:nat, "2"}, {:slice, "hi"}], :u64},
      {"recLitCatEq", [{:nat, "0"}, {:slice, "hi"}], :u64},
      {"longCatEq", [{:slice, "OK"}], :u64},
      {"longCatEq", [{:slice, "NO"}], :u64}
    ]

    {dir, cob} = emit!(src)
    assert_matches(dir, cob, calls)
    assert_matches(dir, cob, calls, ["-debug"])

    # Direct COBOL driver verifying exact output bytes, UTF-8 scalar counts,
    # caller-side buffer aliasing (same buffer for input and output), and
    # packed / TCO / 4096-byte boundary direct exports.
    drv = """
    >>SOURCE FORMAT FREE
    IDENTIFICATION DIVISION.
    PROGRAM-ID. DRV.
    DATA DIVISION.
    WORKING-STORAGE SECTION.
    01 B1.
       03 B1-L USAGE BINARY-LONG UNSIGNED.
       03 B1-B PIC X(4096).
    01 B2.
       03 B2-L USAGE BINARY-LONG UNSIGNED.
       03 B2-B PIC X(4096).
    01 OUTB.
       03 OUTB-L USAGE BINARY-LONG UNSIGNED.
       03 OUTB-B PIC X(4096).
    01 S1.
       03 S1-L USAGE BINARY-LONG UNSIGNED.
       03 S1-C USAGE BINARY-LONG UNSIGNED.
       03 S1-B PIC X(4096).
    01 S2.
       03 S2-L USAGE BINARY-LONG UNSIGNED.
       03 S2-C USAGE BINARY-LONG UNSIGNED.
       03 S2-B PIC X(4096).
    01 OUTS.
       03 OUTS-L USAGE BINARY-LONG UNSIGNED.
       03 OUTS-C USAGE BINARY-LONG UNSIGNED.
       03 OUTS-B PIC X(4096).
    01 FLG USAGE BINARY-CHAR UNSIGNED.
    01 N USAGE BINARY-DOUBLE UNSIGNED.
    01 Z1 PIC Z(9)9.
    01 Z2 PIC Z(9)9.
    PROCEDURE DIVISION.
        *> Non-aliased directResp
        MOVE 5 TO B1-L
        MOVE "hello" TO B1-B(1:5)
        CALL "DIRECTRESP" USING BY REFERENCE B1 OUTB
        MOVE OUTB-L TO Z1
        DISPLAY "R1|" FUNCTION TRIM(Z1) "|" OUTB-B(1:OUTB-L)

        *> Aliased directResp: same buffer B1 for input and output
        MOVE 5 TO B1-L
        MOVE "hello" TO B1-B(1:5)
        CALL "DIRECTRESP" USING BY REFERENCE B1 B1
        MOVE B1-L TO Z1
        DISPLAY "R2|" FUNCTION TRIM(Z1) "|" B1-B(1:B1-L)

        *> Aliased directJoin: same buffer for a, b, and RET
        MOVE 3 TO B1-L
        MOVE "abc" TO B1-B(1:3)
        CALL "DIRECTJOIN" USING BY REFERENCE B1 B1 B1
        MOVE B1-L TO Z1
        DISPLAY "R3|" FUNCTION TRIM(Z1) "|" B1-B(1:B1-L)

        *> Aliased directPairJoin: second argument aliases RET
        MOVE 3 TO B1-L
        MOVE "foo" TO B1-B(1:3)
        MOVE 3 TO B2-L
        MOVE "bar" TO B2-B(1:3)
        CALL "DIRECTPAIRJOIN" USING BY REFERENCE B1 B2 B2
        MOVE B2-L TO Z1
        DISPLAY "R4|" FUNCTION TRIM(Z1) "|" B2-B(1:B2-L)

        *> directBranch across all 4 arms
        MOVE 2 TO B1-L
        MOVE "hi" TO B1-B(1:2)
        MOVE 0 TO FLG
        CALL "DIRECTBRANCH" USING BY REFERENCE B1 FLG OUTB
        DISPLAY "B0|" OUTB-B(1:OUTB-L)
        MOVE 1 TO FLG
        CALL "DIRECTBRANCH" USING BY REFERENCE B1 FLG OUTB
        DISPLAY "B1|" OUTB-B(1:OUTB-L)
        MOVE 2 TO FLG
        CALL "DIRECTBRANCH" USING BY REFERENCE B1 FLG OUTB
        MOVE OUTB-L TO Z1
        DISPLAY "B2|" FUNCTION TRIM(Z1)
        MOVE 3 TO FLG
        CALL "DIRECTBRANCH" USING BY REFERENCE B1 FLG OUTB
        DISPLAY "B3|" OUTB-B(1:OUTB-L)

        *> directNoSliceParam
        MOVE 0 TO FLG
        CALL "DIRECTNOSLICEPARAM" USING BY REFERENCE FLG OUTB
        DISPLAY "NS0|" OUTB-B(1:OUTB-L)
        MOVE 1 TO FLG
        CALL "DIRECTNOSLICEPARAM" USING BY REFERENCE FLG OUTB
        DISPLAY "NS1|" OUTB-B(1:OUTB-L)

        *> directStr (UTF-8 multibyte, non-aliased and aliased)
        MOVE 4 TO S1-L
        MOVE 3 TO S1-C
        MOVE X"61C3A962" TO S1-B(1:4)
        CALL "DIRECTSTR" USING BY REFERENCE S1 OUTS
        MOVE OUTS-L TO Z1
        MOVE OUTS-C TO Z2
        DISPLAY "ST1|" FUNCTION TRIM(Z1) "|" FUNCTION TRIM(Z2)
        CALL "DIRECTSTR" USING BY REFERENCE S1 S1
        MOVE S1-L TO Z1
        MOVE S1-C TO Z2
        DISPLAY "ST2|" FUNCTION TRIM(Z1) "|" FUNCTION TRIM(Z2)
        IF S1-B(1:S1-L) = OUTS-B(1:OUTS-L)
            DISPLAY "STEQ|OK"
        ELSE
            DISPLAY "STEQ|BAD"
        END-IF

        *> directStrEmpty when both inputs are empty
        MOVE 0 TO S1-L
        MOVE 0 TO S1-C
        MOVE 0 TO S2-L
        MOVE 0 TO S2-C
        CALL "DIRECTSTREMPTY" USING BY REFERENCE S1 S2 OUTS
        MOVE OUTS-L TO Z1
        MOVE OUTS-C TO Z2
        DISPLAY "STE|" FUNCTION TRIM(Z1) "|" FUNCTION TRIM(Z2)

        *> packedDirect (packed host writing directly into S2V1)
        MOVE 3 TO B1-L
        MOVE "foo" TO B1-B(1:3)
        CALL "PACKEDDIRECT" USING BY REFERENCE B1 OUTB
        DISPLAY "PK1|" OUTB-B(1:OUTB-L)
        CALL "PACKEDDIRECT" USING BY REFERENCE B1 B1
        DISPLAY "PK2|" B1-B(1:B1-L)
        MOVE 2 TO N
        MOVE 1 TO B1-L
        MOVE "A" TO B1-B(1:1)
        CALL "HELPERPART" USING BY REFERENCE N B1 OUTB
        DISPLAY "PKH|" OUTB-B(1:OUTB-L)
        MOVE 0 TO B1-L
        CALL "PACKEDDIRECT" USING BY REFERENCE B1 OUTB
        DISPLAY "PK3|" OUTB-B(1:OUTB-L)

        *> tcoDirect (self-TCO base case writing directly to RET)
        MOVE 3 TO N
        MOVE 2 TO B1-L
        MOVE "go" TO B1-B(1:2)
        CALL "TCODIRECT" USING BY REFERENCE N B1 OUTB
        DISPLAY "TC1|" OUTB-B(1:OUTB-L)
        MOVE 0 TO N
        MOVE 2 TO B1-L
        MOVE "go" TO B1-B(1:2)
        CALL "TCODIRECT" USING BY REFERENCE N B1 B1
        DISPLAY "TC2|" B1-B(1:B1-L)

        *> Exact 4096-byte boundary with empty dynamic suffix and 2048+2048 literals
        MOVE 0 TO B1-L
        CALL "FULLPLUSDYN" USING BY REFERENCE B1 OUTB
        MOVE OUTB-L TO Z1
        DISPLAY "F4096|" FUNCTION TRIM(Z1) "|" OUTB-B(1:1) "|" OUTB-B(4096:1)
        CALL "HALFPLUSHALF" USING BY REFERENCE OUTB
        MOVE OUTB-L TO Z1
        DISPLAY "H4096|" FUNCTION TRIM(Z1) "|" OUTB-B(1:1) "|" OUTB-B(4096:1)
        STOP RUN.
    END PROGRAM DRV.
    """

    for flags <- [["-O2"], ["-debug"]] do
      out = compile_run(dir, cob, drv, flags)
      lines = String.split(out, "\n", trim: true)

      assert lines == [
               "R1|26|HTTP/1.1 200 OK\r",
               "\r",
               "hello\r",
               "R2|26|HTTP/1.1 200 OK\r",
               "\r",
               "hello\r",
               "R3|8|abc: abc",
               "R4|9|[foo|bar]",
               "B0|CAT:hi!",
               "B1|CONST-LIT",
               "B2|0",
               "B3|hi",
               "NS0|alpha-omega",
               "NS1|solo",
               "ST1|11|7",
               "ST2|11|7",
               "STEQ|OK",
               "STE|0|0",
               "PK1|PK:foo:END",
               "PK2|PK:foo:END",
               "PKH|A",
               "PK3|NONE",
               "TC1|<goxxx>",
               "TC2|<go>",
               "F4096|4096|Z|Z",
               "H4096|4096|A|A"
             ]
    end

    # Verify capacity overflow traps cleanly with status 1 for both literal-only
    # and literal+dynamic concatenations past 4096 bytes.
    for {prog, setup} <- [
          {"OVERCAPLITS", "CALL \"OVERCAPLITS\" USING BY REFERENCE OUTB"},
          {"FULLPLUSDYN",
           "MOVE 1 TO B1-L\n        MOVE \"!\" TO B1-B(1:1)\n        CALL \"FULLPLUSDYN\" USING BY REFERENCE B1 OUTB"}
        ] do
      trap_drv = """
      >>SOURCE FORMAT FREE
      IDENTIFICATION DIVISION.
      PROGRAM-ID. DRV.
      DATA DIVISION.
      WORKING-STORAGE SECTION.
      01 B1.
         03 B1-L USAGE BINARY-LONG UNSIGNED.
         03 B1-B PIC X(4096).
      01 OUTB.
         03 OUTB-L USAGE BINARY-LONG UNSIGNED.
         03 OUTB-B PIC X(4096).
      PROCEDURE DIVISION.
          #{setup}
          STOP RUN.
      END PROGRAM DRV.
      """

      drv_path = Path.join(dir, "trap_#{prog}.cob")
      bin_path = Path.join(dir, "trap_#{prog}")
      File.write!(drv_path, trap_drv)

      {comp_out, comp_st} =
        System.cmd(cobc!(), ["-x", "-free", "-O2", "-o", bin_path, drv_path, cob],
          stderr_to_stdout: true
        )

      assert comp_st == 0, comp_out
      {run_out, run_st} = System.cmd(bin_path, [], stderr_to_stdout: true)
      assert run_st == 1
      assert run_out =~ "cobol: slice capacity"
    end
  end

  @tag skip: @cobc_skip
  test "4-byte unrolled delimiter scans handle all lengths, first match, sub-slice bounds, and NUL/high bytes" do
    src = """
    def tilComma : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) → sliceLen (sliceUntil s (toU8 44))

    def aftComma : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) → sliceLen (sliceAfter s (toU8 44))

    def tilDyn : run Π (+ s : Slice) → Π (+ d : U8) → U64 :=
      λ (+ s : Slice) → λ (+ d : U8) → sliceLen (sliceUntil s d)

    def aftDyn : run Π (+ s : Slice) → Π (+ d : U8) → U64 :=
      λ (+ s : Slice) → λ (+ d : U8) → sliceLen (sliceAfter s d)

    def subTil : run Π (+ s : Slice) → Π (+ off : U64) → Π (+ len : U64) → U64 :=
      λ (+ s : Slice) → λ (+ off : U64) → λ (+ len : U64) →
        sliceLen (sliceUntil (slice s off len) (toU8 44))

    def subAft : run Π (+ s : Slice) → Π (+ off : U64) → Π (+ len : U64) → U64 :=
      λ (+ s : Slice) → λ (+ off : U64) → λ (+ len : U64) →
        sliceLen (sliceAfter (slice s off len) (toU8 44))

    def firstByteAfter : run Π (+ s : Slice) → U8 :=
      λ (+ s : Slice) →
        match (sliceGet (sliceAfter s (toU8 44)) (toU64 0)) motive (λ _ → U8)
          | wsome b => b
          | wnone => toU8 0

    def bothReused : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        addi (muli (sliceLen (sliceUntil s (toU8 44))) (toU64 100)) (sliceLen (sliceAfter s (toU8 44)))

    def aftFirstReused : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        addi (muli (sliceLen (sliceAfter s (toU8 44))) (toU64 100)) (sliceLen (sliceUntil s (toU8 44)))
    """

    # Every length 0..10 with delimiter at every position plus missing delimiter,
    # and multiple delimiters inside the same 4-byte chunk.
    edge_slices =
      for len <- 0..10,
          pos <- Enum.to_list(0..(len - 1)//1) ++ [:none] do
        case pos do
          :none ->
            String.duplicate("a", len)

          i ->
            String.duplicate("a", i) <> "," <> String.duplicate("b", len - i - 1)
        end
      end

    multi_delim = [
      ",a,b",
      "a,,b",
      "ab,,",
      "a,b,",
      "0123,,67",
      "0123,5,7",
      "0123456,,9",
      "0123456789abcdef,end",
      "0123456789abcdef"
    ]

    calls =
      Enum.flat_map(edge_slices ++ multi_delim, fn s ->
        [
          {"tilComma", [{:slice, s}], :u64},
          {"aftComma", [{:slice, s}], :u64},
          {"firstByteAfter", [{:slice, s}], :u8},
          {"bothReused", [{:slice, s}], :u64},
          {"aftFirstReused", [{:slice, s}], :u64}
        ]
      end) ++
        [
          {"tilDyn", [{:slice, "01234567,9"}, {:u8, "44"}], :u64},
          {"aftDyn", [{:slice, "01234567,9"}, {:u8, "44"}], :u64},
          {"tilDyn", [{:slice, "01234567"}, {:u8, "44"}], :u64},
          {"tilDyn", [{:slice, "ab"}, {:u8, "44"}], :u64},
          {"tilDyn", [{:slice, <<1, 2, 3, 4, 0, 5, 6>>}, {:u8, "0"}], :u64},
          {"aftDyn", [{:slice, <<1, 2, 3, 4, 0, 5, 6>>}, {:u8, "0"}], :u64},
          {"tilDyn", [{:slice, <<1, 2, 3, 4, 255, 5>>}, {:u8, "255"}], :u64},
          {"subTil", [{:slice, "abcd,efgh"}, {:u64, "0"}, {:u64, "4"}], :u64},
          {"subAft", [{:slice, "abcd,efgh"}, {:u64, "0"}, {:u64, "4"}], :u64},
          {"subTil", [{:slice, "01234567,"}, {:u64, "1"}, {:u64, "7"}], :u64},
          {"subAft", [{:slice, "01234567,"}, {:u64, "1"}, {:u64, "7"}], :u64},
          {"subTil", [{:slice, "01234567,"}, {:u64, "2"}, {:u64, "7"}], :u64},
          {"subAft", [{:slice, "01234567,"}, {:u64, "2"}, {:u64, "7"}], :u64}
        ]

    {dir, cob} = emit!(src)
    assert_matches(dir, cob, calls)
    assert_matches(dir, cob, calls, ["-debug"])

    # Verify scanning right up to byte 4096 of a 4096-byte slice under cobc -debug.
    end_drv = """
    >>SOURCE FORMAT FREE
    IDENTIFICATION DIVISION.
    PROGRAM-ID. DRV.
    DATA DIVISION.
    WORKING-STORAGE SECTION.
    01 REQ.
       03 REQ-L USAGE BINARY-LONG UNSIGNED VALUE 4096.
       03 REQ-B PIC X(4096) VALUE ALL "a".
    01 OFFV USAGE BINARY-DOUBLE UNSIGNED VALUE 4092.
    01 LENV USAGE BINARY-DOUBLE UNSIGNED VALUE 4.
    01 R USAGE BINARY-DOUBLE UNSIGNED.
    01 Z PIC Z(19)9.
    PROCEDURE DIVISION.
        CALL "TILCOMMA" USING BY REFERENCE REQ R
        MOVE R TO Z
        DISPLAY "FULL4096=" FUNCTION TRIM(Z)
        CALL "SUBTIL" USING BY REFERENCE REQ OFFV LENV R
        MOVE R TO Z
        DISPLAY "TAIL4=" FUNCTION TRIM(Z)
        MOVE "," TO REQ-B(4096:1)
        CALL "TILCOMMA" USING BY REFERENCE REQ R
        MOVE R TO Z
        DISPLAY "LAST4096=" FUNCTION TRIM(Z)
        CALL "SUBTIL" USING BY REFERENCE REQ OFFV LENV R
        MOVE R TO Z
        DISPLAY "TAILLAST=" FUNCTION TRIM(Z)
        STOP RUN.
    END PROGRAM DRV.
    """

    out = compile_run(dir, cob, end_drv, ["-debug"])

    assert String.split(out, "\n", trim: true) == [
             "FULL4096=4096",
             "TAIL4=4",
             "LAST4096=4095",
             "TAILLAST=3"
           ]

    # Verify early-exit scan compiles to tight C with zero cob_move.
    cfile = Path.join(dir, "scan.c")

    {cout, cst} =
      System.cmd(cobc!(), ["-C", "-free", "-O2", "-o", cfile, cob], stderr_to_stdout: true)

    assert cst == 0, cout
    ctext = File.read!(cfile)

    for id <- ["TILCOMMA", "AFTCOMMA", "TILDYN", "AFTDYN"] do
      [_, chunk] = Regex.run(~r/PROGRAM-ID .#{id}.(.*?)(?=PROGRAM-ID|\z)/s, ctext)
      [_, body] = Regex.run(~r/Paragraph MURO-ENTRY(.*?)exit_program:/s, chunk)
      assert body =~ "EXIT PERFORM"
      refute body =~ ~r/\bcob_move\b/, "#{id} unexpectedly emitted cob_move:\n#{body}"
    end
  end

  @tag skip: @cobc_skip
  test "comp_bsub, U64 add/sub, and U32/U8 shift-add literal multiplies match Muro.Run with zero cob_move/cob_mul" do
    src = """
    def subS : run Π (+ s : Slice) → Π (+ off : U64) → Π (+ len : U64) → U64 :=
      λ (+ s : Slice) → λ (+ off : U64) → λ (+ len : U64) →
        sliceLen (slice s off len)

    def subByte : run Π (+ s : Slice) → Π (+ off : U64) → Π (+ len : U64) → U8 :=
      λ (+ s : Slice) → λ (+ off : U64) → λ (+ len : U64) →
        match (sliceGet (slice s off len) (toU64 0)) motive (λ _ → U8)
          | wsome b => b
          | wnone => toU8 0

    def recSub : run Π (n : Nat) → Π (+ s : Slice) → Π (+ off : U64) → Π (+ len : U64) → U64 :=
      λ (n : Nat) → λ (+ s : Slice) → λ (+ off : U64) → λ (+ len : U64) →
        match n motive (λ _ → U64)
          | 0 => sliceLen (slice s off len)
          | suc k => addi (recSub k s off len) (toU64 0)

    def add64 : run Π (a : U64) → Π (b : U64) → U64 := λ (a : U64) → λ (b : U64) → addi a b
    def add64Self : run Π (+ a : U64) → U64 := λ (+ a : U64) → addi a a
    def sub64 : run Π (a : U64) → Π (b : U64) → U64 := λ (a : U64) → λ (b : U64) → subi a b
    def sub64Self : run Π (+ a : U64) → U64 := λ (+ a : U64) → subi a a

    def mul32_0 : run Π (a : U32) → U32 := λ (a : U32) → muli a (toU32 0)
    def mul32_1 : run Π (a : U32) → U32 := λ (a : U32) → muli a (toU32 1)
    def mul32_2 : run Π (a : U32) → U32 := λ (a : U32) → muli a (toU32 2)
    def mul32_3 : run Π (a : U32) → U32 := λ (a : U32) → muli (toU32 3) a
    def mul32_8 : run Π (a : U32) → U32 := λ (a : U32) → muli a (toU32 8)
    def mul32_10 : run Π (a : U32) → U32 := λ (a : U32) → muli a (toU32 10)
    def mul32_10L : run Π (a : U32) → U32 := λ (a : U32) → muli (toU32 10) a
    def mul32_1000 : run Π (a : U32) → U32 := λ (a : U32) → muli a (toU32 1000)
    def mul32_65535 : run Π (a : U32) → U32 := λ (a : U32) → muli a (toU32 65535)
    def mul32_1e9 : run Π (a : U32) → U32 := λ (a : U32) → muli a (toU32 1000000000)
    def mul32_hi : run Π (a : U32) → U32 := λ (a : U32) → muli a (toU32 2147483648)
    def mul32_max : run Π (a : U32) → U32 := λ (a : U32) → muli a (toU32 4294967295)

    def mul8_0 : run Π (a : U8) → U8 := λ (a : U8) → muli a (toU8 0)
    def mul8_1 : run Π (a : U8) → U8 := λ (a : U8) → muli a (toU8 1)
    def mul8_4 : run Π (a : U8) → U8 := λ (a : U8) → muli a (toU8 4)
    def mul8_10 : run Π (a : U8) → U8 := λ (a : U8) → muli a (toU8 10)
    def mul8_10L : run Π (a : U8) → U8 := λ (a : U8) → muli (toU8 10) a
    def mul8_255 : run Π (a : U8) → U8 := λ (a : U8) → muli a (toU8 255)

    def mul0Trap : run Π (n : Nat) → U32 :=
      λ (n : Nat) → muli (toU32 (suc n)) (toU32 0)
    """

    calls = [
      # comp_bsub boundaries (views?: true and views?: false)
      {"subS", [{:slice, "abcdef"}, {:u64, "0"}, {:u64, "0"}], :u64},
      {"subS", [{:slice, "abcdef"}, {:u64, "0"}, {:u64, "6"}], :u64},
      {"subS", [{:slice, "abcdef"}, {:u64, "2"}, {:u64, "4"}], :u64},
      {"subS", [{:slice, "abcdef"}, {:u64, "6"}, {:u64, "0"}], :u64},
      {"subS", [{:slice, "abcdef"}, {:u64, "7"}, {:u64, "0"}], :u64},
      {"subS", [{:slice, "abcdef"}, {:u64, "2"}, {:u64, "5"}], :u64},
      {"subS", [{:slice, "abcdef"}, {:u64, "2147483648"}, {:u64, "1"}], :u64},
      {"subS", [{:slice, "abcdef"}, {:u64, "4294967296"}, {:u64, "1"}], :u64},
      {"subS", [{:slice, "abcdef"}, {:u64, "18446744073709551615"}, {:u64, "1"}], :u64},
      {"subS", [{:slice, "abcdef"}, {:u64, "1"}, {:u64, "4294967296"}], :u64},
      {"subByte", [{:slice, "abcdef"}, {:u64, "3"}, {:u64, "2"}], :u8},
      {"subByte", [{:slice, "abcdef"}, {:u64, "5"}, {:u64, "1"}], :u8},
      {"subByte", [{:slice, "abcdef"}, {:u64, "6"}, {:u64, "0"}], :u8},
      {"recSub", [{:nat, "1"}, {:slice, "abcdef"}, {:u64, "2"}, {:u64, "3"}], :u64},
      {"recSub", [{:nat, "1"}, {:slice, "abcdef"}, {:u64, "4294967296"}, {:u64, "1"}], :u64},
      # U64 add/sub boundaries across 2^31-1, 2^31, 2^32, 2^64-1
      {"add64", [{:u64, "0"}, {:u64, "0"}], :u64},
      {"add64", [{:u64, "10"}, {:u64, "2147483647"}], :u64},
      {"add64", [{:u64, "10"}, {:u64, "2147483648"}], :u64},
      {"add64", [{:u64, "18446744073709551615"}, {:u64, "2147483647"}], :u64},
      {"add64", [{:u64, "18446744073709551615"}, {:u64, "2147483648"}], :u64},
      {"add64", [{:u64, "4294967296"}, {:u64, "2147483647"}], :u64},
      {"add64Self", [{:u64, "2147483647"}], :u64},
      {"add64Self", [{:u64, "9223372036854775808"}], :u64},
      {"sub64", [{:u64, "2147483648"}, {:u64, "2147483647"}], :u64},
      {"sub64", [{:u64, "2147483647"}, {:u64, "2147483648"}], :u64},
      {"sub64", [{:u64, "4294967296"}, {:u64, "2147483647"}], :u64},
      {"sub64", [{:u64, "0"}, {:u64, "2147483647"}], :u64},
      {"sub64Self", [{:u64, "2147483647"}], :u64},
      {"sub64Self", [{:u64, "18446744073709551615"}], :u64},
      # U32 literal multiplies including wrapping past 2^31 and 2^32
      {"mul32_0", [{:u32, "4294967295"}], :u32},
      {"mul32_1", [{:u32, "4294967295"}], :u32},
      {"mul32_2", [{:u32, "2147483648"}], :u32},
      {"mul32_3", [{:u32, "1431655766"}], :u32},
      {"mul32_8", [{:u32, "536870913"}], :u32},
      {"mul32_10", [{:u32, "0"}], :u32},
      {"mul32_10", [{:u32, "429496729"}], :u32},
      {"mul32_10", [{:u32, "429496730"}], :u32},
      {"mul32_10", [{:u32, "4294967295"}], :u32},
      {"mul32_10L", [{:u32, "2147483648"}], :u32},
      {"mul32_1000", [{:u32, "4294968"}], :u32},
      {"mul32_65535", [{:u32, "65537"}], :u32},
      {"mul32_1e9", [{:u32, "5"}], :u32},
      {"mul32_hi", [{:u32, "3"}], :u32},
      {"mul32_max", [{:u32, "1"}], :u32},
      {"mul32_max", [{:u32, "4294967295"}], :u32},
      # U8 literal multiplies including wrapping past 128 and 256
      {"mul8_0", [{:u8, "255"}], :u8},
      {"mul8_1", [{:u8, "255"}], :u8},
      {"mul8_4", [{:u8, "64"}], :u8},
      {"mul8_10", [{:u8, "0"}], :u8},
      {"mul8_10", [{:u8, "25"}], :u8},
      {"mul8_10", [{:u8, "200"}], :u8},
      {"mul8_10L", [{:u8, "255"}], :u8},
      {"mul8_255", [{:u8, "255"}], :u8},
      {"mul0Trap", [{:nat, "5"}], :u32}
    ]

    {dir, cob} = emit!(src)
    assert_matches(dir, cob, calls)
    assert_matches(dir, cob, calls, ["-O2", "-fstatic-call"])
    assert_matches(dir, cob, calls, ["-debug"])

    # Verify generated C PROCEDURE DIVISION has zero cob_move in SUBS/ADD64/SUB64
    # and zero cob_mul in MUL32_*/MUL8_*.
    cfile = Path.join(dir, "book.c")

    {cout, cst} =
      System.cmd(cobc!(), ["-C", "-free", "-O2", "-o", cfile, cob], stderr_to_stdout: true)

    assert cst == 0, cout
    ctext = File.read!(cfile)

    for id <- [
          "SUBS",
          "ADD64",
          "SUB64",
          "MUL32-10",
          "MUL32-10L",
          "MUL32-MAX",
          "MUL8-10",
          "MUL8-255"
        ] do
      [_, chunk] = Regex.run(~r/PROGRAM-ID .#{id}.(.*?)(?=PROGRAM-ID|\z)/s, ctext)
      [_, body] = Regex.run(~r/Paragraph MURO-ENTRY(.*?)exit_program:/s, chunk)
      refute body =~ ~r/\bcob_move\b/, "#{id} unexpectedly emitted cob_move:\n#{body}"
      refute body =~ ~r/\bcob_mul\b/, "#{id} unexpectedly emitted cob_mul:\n#{body}"
    end

    # Verify multiplying a trapping expression by 0 still traps on Nat overflow.
    trap_drv = """
    >>SOURCE FORMAT FREE
    IDENTIFICATION DIVISION.
    PROGRAM-ID. DRV.
    DATA DIVISION.
    WORKING-STORAGE SECTION.
    01 N USAGE BINARY-DOUBLE UNSIGNED VALUE 18446744073709551615.
    01 R USAGE BINARY-LONG UNSIGNED.
    PROCEDURE DIVISION.
        CALL "MUL0TRAP" USING BY REFERENCE N R
        STOP RUN.
    END PROGRAM DRV.
    """

    drv_path = Path.join(dir, "trap_mul0.cob")
    bin_path = Path.join(dir, "trap_mul0")
    File.write!(drv_path, trap_drv)

    {comp_out, comp_st} =
      System.cmd(cobc!(), ["-x", "-free", "-O2", "-o", bin_path, drv_path, cob],
        stderr_to_stdout: true
      )

    assert comp_st == 0, comp_out
    {run_out, run_st} = System.cmd(bin_path, [], stderr_to_stdout: true)
    assert run_st == 1
    assert run_out =~ "cobol: nat overflow"
  end

  @tag skip: @cobc_skip
  test "String concatenations store scalar counts without cob_move and match Muro.Run" do
    src = """
    def directStr : run Π (+ a : String) → Π (+ b : String) → String :=
      λ (+ a : String) → λ (+ b : String) → strCat "α:" (strCat a (strCat ":" b))

    def innerStr : run Π (+ a : String) → Π (+ b : String) → Nat :=
      λ (+ a : String) → λ (+ b : String) → strLen (strCat "β" (strCat a b))

    def litViewStr : run Π (+ a : String) → Nat :=
      λ (+ a : String) → strLen (strCat "γ" a)

    def twoViewStr : run Π (+ a : String) → Π (+ b : String) → Nat :=
      λ (+ a : String) → λ (+ b : String) → strLen (strCat a b)
    """

    calls = [
      {"innerStr", [{:string, "café"}, {:string, "🚀"}], :nat},
      {"innerStr", [{:string, ""}, {:string, ""}], :nat},
      {"litViewStr", [{:string, "héllo"}], :nat},
      {"litViewStr", [{:string, ""}], :nat},
      {"twoViewStr", [{:string, "αβ"}, {:string, "γδ"}], :nat},
      {"twoViewStr", [{:string, ""}, {:string, "é"}], :nat},
      {"twoViewStr", [{:string, "é"}, {:string, ""}], :nat}
    ]

    {dir, cob} = emit!(src)
    assert_matches(dir, cob, calls)
    assert_matches(dir, cob, calls, ["-debug"])

    cfile = Path.join(dir, "book.c")

    {cout, cst} =
      System.cmd(cobc!(), ["-C", "-free", "-O2", "-o", cfile, cob], stderr_to_stdout: true)

    assert cst == 0, cout
    ctext = File.read!(cfile)

    for id <- ["DIRECTSTR", "INNERSTR", "LITVIEWSTR", "TWOVIEWSTR"] do
      assert_no_scalar_cob_move!(ctext, id)
    end
  end

  @tag skip: @cobc_skip
  test "TCO loops with exit-only allocations skip GC while loop-path allocations still compact" do
    src = """
    def exitOnly : run Π (n : Nat) → Π (+ a : Bytes) → Bytes :=
      λ (n : Nat) → λ (+ a : Bytes) →
        match n motive (λ _ → Bytes)
          | 0 => bytesCat b"done:" a
          | suc k => exitOnly k a

    def exitOnlyLen : run Π (n : Nat) → Π (+ a : Bytes) → U64 :=
      λ (n : Nat) → λ (+ a : Bytes) → bytesLen (exitOnly n a)

    def evenExit : run internal Π (n : Nat) → Π (+ a : Bytes) → Bytes :=
      λ (n : Nat) → λ (+ a : Bytes) →
        match n motive (λ _ → Bytes)
          | 0 => bytesCat b"even:" a
          | suc k => oddExit k a

    def oddExit : run internal Π (n : Nat) → Π (+ a : Bytes) → Bytes :=
      λ (n : Nat) → λ (+ a : Bytes) →
        match n motive (λ _ → Bytes)
          | 0 => bytesCat b"odd:" a
          | suc k => evenExit k a

    def mutExitLen : run Π (n : Nat) → Π (+ a : Bytes) → U64 :=
      λ (n : Nat) → λ (+ a : Bytes) → bytesLen (evenExit n a)

    def innerExit : run internal Π (n : Nat) → Π (+ a : Bytes) → Bytes :=
      λ (n : Nat) → λ (+ a : Bytes) →
        match n motive (λ _ → Bytes)
          | 0 => bytesCat b"[" (bytesCat a b"]")
          | suc k => innerExit k a

    def outerStress : run Π (n : Nat) → Π (+ a : Bytes) → U64 :=
      λ (n : Nat) → λ (+ a : Bytes) →
        match n motive (λ _ → U64)
          | 0 => bytesLen a
          | suc k =>
              let (r, _) = (innerExit (suc 0) a, toU8 0) in
              match (eqi (bytesLen r) (toU64 0)) motive (λ _ → U64)
                | wtrue => toU64 0
                | wfalse => outerStress k a

    def scrutAlloc : run Π (n : Nat) → Π (+ a : Bytes) → U64 :=
      λ (n : Nat) → λ (+ a : Bytes) →
        match n motive (λ _ → U64)
          | 0 => bytesLen a
          | suc k =>
              match (eqi (bytesLen (bytesCat a b"!")) (toU64 0)) motive (λ _ → U64)
                | wtrue => toU64 0
                | wfalse => scrutAlloc k a
    """

    calls = [
      {"exitOnlyLen", [{:nat, "0"}, {:slice, "abc"}], :u64},
      {"exitOnlyLen", [{:nat, "50"}, {:slice, "abc"}], :u64},
      {"mutExitLen", [{:nat, "0"}, {:slice, "xy"}], :u64},
      {"mutExitLen", [{:nat, "7"}, {:slice, "xy"}], :u64},
      {"mutExitLen", [{:nat, "8"}, {:slice, "xy"}], :u64},
      {"outerStress", [{:nat, "10"}, {:slice, "hello"}], :u64},
      {"scrutAlloc", [{:nat, "10"}, {:slice, "hello"}], :u64}
    ]

    {dir, cob} = emit!(src)
    assert_matches(dir, cob, calls)
    assert_matches(dir, cob, calls, ["-debug"])

    # Drive 5000 iterations of outerStress and scrutAlloc on a 64-byte slice
    # (~320 KB allocated, well past the 65536-byte arena) to confirm GC still compacts.
    stress_drv = """
    >>SOURCE FORMAT FREE
    IDENTIFICATION DIVISION.
    PROGRAM-ID. DRV.
    DATA DIVISION.
    WORKING-STORAGE SECTION.
    01 N USAGE BINARY-DOUBLE UNSIGNED VALUE 5000.
    01 REQ.
       03 REQ-L USAGE BINARY-LONG UNSIGNED VALUE 64.
       03 REQ-B PIC X(4096) VALUE ALL "x".
    01 R USAGE BINARY-DOUBLE UNSIGNED.
    01 Z PIC Z(19)9.
    PROCEDURE DIVISION.
        CALL "OUTERSTRESS" USING BY REFERENCE N REQ R
        MOVE R TO Z
        DISPLAY "OUTER=" FUNCTION TRIM(Z)
        CALL "SCRUTALLOC" USING BY REFERENCE N REQ R
        MOVE R TO Z
        DISPLAY "SCRUT=" FUNCTION TRIM(Z)
        CALL "EXITONLYLEN" USING BY REFERENCE N REQ R
        MOVE R TO Z
        DISPLAY "EXIT=" FUNCTION TRIM(Z)
        STOP RUN.
    END PROGRAM DRV.
    """

    out = compile_run(dir, cob, stress_drv, ["-O2"])
    assert String.split(out, "\n", trim: true) == ["OUTER=64", "SCRUT=64", "EXIT=69"]

    out_dbg = compile_run(dir, cob, stress_drv, ["-debug"])
    assert String.split(out_dbg, "\n", trim: true) == ["OUTER=64", "SCRUT=64", "EXIT=69"]
  end

  @tag skip: @cobc_skip
  test "caller-buffer direct export through tail helpers handles multi-entry, aliasing, UTF-8, mutual TCO, and mixed callers" do
    src = """
    def leafCat : run internal Π (+ hdr : Bytes) → Π (+ body : Bytes) → Bytes :=
      λ (+ hdr : Bytes) → λ (+ body : Bytes) →
        bytesCat hdr (bytesCat b"::" (bytesCat body b"::end"))

    def tcoHop : run internal Π (n : Nat) → Π (+ s : Bytes) → Bytes :=
      λ (n : Nat) → λ (+ s : Bytes) →
        match n motive (λ _ → Bytes)
          | 0 => leafCat b"ok" s
          | suc k => tcoHop k s

    def entryA : run Π (n : Nat) → Π (+ s : Bytes) → Bytes :=
      λ (n : Nat) → λ (+ s : Bytes) →
        match n motive (λ _ → Bytes)
          | 0 =>
              (match (eqi (bytesLen s) (toU64 0)) motive (λ _ → Bytes)
                | wtrue => b"empty"
                | wfalse => leafCat b"ok" s)
          | suc k => entryA k s

    def entryB : run Π (flag : U8) → Π (n : Nat) → Π (+ s : Bytes) → Bytes :=
      λ (flag : U8) → λ (n : Nat) → λ (+ s : Bytes) →
        match (eqi flag (toU8 0)) motive (λ _ → Bytes)
          | wtrue => entryA n s
          | wfalse => tcoHop n s

    def evenOut : run internal Π (n : Nat) → Π (+ s : Bytes) → Bytes :=
      λ (n : Nat) → λ (+ s : Bytes) →
        match n motive (λ _ → Bytes)
          | 0 => leafCat b"even" s
          | suc k => oddOut k s

    def oddOut : run internal Π (n : Nat) → Π (+ s : Bytes) → Bytes :=
      λ (n : Nat) → λ (+ s : Bytes) →
        match n motive (λ _ → Bytes)
          | 0 => leafCat b"odd" s
          | suc k => evenOut k s

    def entryMut : run Π (n : Nat) → Π (+ s : Bytes) → Bytes :=
      λ (n : Nat) → λ (+ s : Bytes) → evenOut n s

    def sharedMixed : run internal Π (+ s : Bytes) → Bytes :=
      λ (+ s : Bytes) → bytesCat b"<" (bytesCat s b">")

    def mixedTail : run Π (+ s : Bytes) → Bytes :=
      λ (+ s : Bytes) → sharedMixed s

    def mixedNonTail : run Π (+ s : Bytes) → Bytes :=
      λ (+ s : Bytes) → bytesCat (sharedMixed s) b"!"

    def strLeaf : run internal Π (+ a : String) → Π (+ b : String) → String :=
      λ (+ a : String) → λ (+ b : String) →
        strCat "α:" (strCat a (strCat ":" b))

    def strLoop : run internal Π (n : Nat) → Π (+ a : String) → String :=
      λ (n : Nat) → λ (+ a : String) →
        match n motive (λ _ → String)
          | 0 => strLeaf a "Ω"
          | suc k => strLoop k a

    def strEntry : run Π (+ a : String) → String :=
      λ (+ a : String) → strLoop (suc 0) a
    """

    {dir, cob} = emit!(src)

    drv = """
    >>SOURCE FORMAT FREE
    IDENTIFICATION DIVISION.
    PROGRAM-ID. DRV.
    DATA DIVISION.
    WORKING-STORAGE SECTION.
    01 N USAGE BINARY-DOUBLE UNSIGNED.
    01 FLG USAGE BINARY-CHAR UNSIGNED.
    01 BUF1.
       03 BUF1-L USAGE BINARY-LONG UNSIGNED.
       03 BUF1-B PIC X(4096).
    01 BUF2.
       03 BUF2-L USAGE BINARY-LONG UNSIGNED.
       03 BUF2-B PIC X(4096).
    01 S1.
       03 S1-L USAGE BINARY-LONG UNSIGNED.
       03 S1-C USAGE BINARY-LONG UNSIGNED.
       03 S1-B PIC X(4096).
    01 Z PIC Z(9)9.
    PROCEDURE DIVISION.
        MOVE 2 TO N
        MOVE 0 TO BUF1-L
        CALL "ENTRYA" USING BY REFERENCE N BUF1 BUF2
        DISPLAY "A0=" BUF2-B(1:BUF2-L)

        MOVE 2 TO N
        MOVE 3 TO BUF1-L
        MOVE "xyz" TO BUF1-B(1:3)
        CALL "ENTRYA" USING BY REFERENCE N BUF1 BUF2
        DISPLAY "A1=" BUF2-B(1:BUF2-L)

        *> Aliased input and output through multi-hop TCO helper chain.
        MOVE 2 TO N
        MOVE 4 TO BUF1-L
        MOVE "self" TO BUF1-B(1:4)
        CALL "ENTRYA" USING BY REFERENCE N BUF1 BUF1
        DISPLAY "AA=" BUF1-B(1:BUF1-L)

        MOVE 0 TO FLG
        MOVE 1 TO N
        MOVE 3 TO BUF1-L
        MOVE "abc" TO BUF1-B(1:3)
        CALL "ENTRYB" USING BY REFERENCE FLG N BUF1 BUF1
        DISPLAY "BA0=" BUF1-B(1:BUF1-L)

        MOVE 1 TO FLG
        MOVE 1 TO N
        MOVE 2 TO BUF1-L
        MOVE "hi" TO BUF1-B(1:2)
        CALL "ENTRYB" USING BY REFERENCE FLG N BUF1 BUF1
        DISPLAY "BA1=" BUF1-B(1:BUF1-L)

        MOVE 4 TO N
        MOVE 2 TO BUF1-L
        MOVE "m4" TO BUF1-B(1:2)
        CALL "ENTRYMUT" USING BY REFERENCE N BUF1 BUF1
        DISPLAY "M4=" BUF1-B(1:BUF1-L)

        MOVE 5 TO N
        MOVE 2 TO BUF1-L
        MOVE "m5" TO BUF1-B(1:2)
        CALL "ENTRYMUT" USING BY REFERENCE N BUF1 BUF1
        DISPLAY "M5=" BUF1-B(1:BUF1-L)

        MOVE 3 TO BUF1-L
        MOVE "mix" TO BUF1-B(1:3)
        CALL "MIXEDTAIL" USING BY REFERENCE BUF1 BUF1
        DISPLAY "MT=" BUF1-B(1:BUF1-L)

        MOVE 3 TO BUF1-L
        MOVE "mix" TO BUF1-B(1:3)
        CALL "MIXEDNONTAIL" USING BY REFERENCE BUF1 BUF1
        DISPLAY "MN=" BUF1-B(1:BUF1-L)

        *> Aliased UTF-8 String through helper chain.
        MOVE 5 TO S1-L
        MOVE 4 TO S1-C
        MOVE X"636166C3A9" TO S1-B(1:5)
        CALL "STRENTRY" USING BY REFERENCE S1 S1
        MOVE S1-L TO Z
        DISPLAY "SL=" FUNCTION TRIM(Z)
        MOVE S1-C TO Z
        DISPLAY "SC=" FUNCTION TRIM(Z)
        DISPLAY "SB=" S1-B(1:S1-L)
        STOP RUN.
    END PROGRAM DRV.
    """

    want = [
      "A0=empty",
      "A1=ok::xyz::end",
      "AA=ok::self::end",
      "BA0=ok::abc::end",
      "BA1=ok::hi::end",
      "M4=even::m4::end",
      "M5=odd::m5::end",
      "MT=<mix>",
      "MN=<mix>!",
      "SL=11",
      "SC=8",
      "SB=α:café:Ω"
    ]

    for flags <- [["-O2"], ["-O2", "-fstatic-call"], ["-debug"]] do
      out = compile_run(dir, cob, drv, flags)
      assert String.split(out, "\n", trim: true) == want
    end

    # Verify zero scalar cob_move in generated C for STRENTRY and ENTRYB.
    cfile = Path.join(dir, "helpers.c")

    {cout, cst} =
      System.cmd(cobc!(), ["-C", "-free", "-O2", "-o", cfile, cob], stderr_to_stdout: true)

    assert cst == 0, cout
    ctext = File.read!(cfile)

    for id <- ["STRENTRY", "ENTRYB"] do
      assert_no_scalar_cob_move!(ctext, id)
    end
  end

  @tag skip: @cobc_skip
  test "direct GO TO tail calls, THRU exit returns, and guarded shared helpers match Muro.Run" do
    src = """
    def sharedWrap : run internal Π (+ a : Bytes) → Π (+ b : Bytes) → Bytes :=
      λ (+ a : Bytes) → λ (+ b : Bytes) →
        bytesCat b"HTTP/1.1 " (bytesCat a (bytesCat b"\\r\\nLen: " (bytesCat b b"\\r\\n")))

    def multiArm : run Π (+ code : U8) → Π (+ body : Bytes) → Bytes :=
      λ (+ code : U8) → λ (+ body : Bytes) →
        match (eqi code (toU8 1)) motive (λ _ → Bytes)
          | wtrue => sharedWrap b"200" body
          | wfalse =>
              (match (eqi code (toU8 2)) motive (λ _ → Bytes)
                | wtrue => sharedWrap b"201" body
                | wfalse =>
                    (match (eqi code (toU8 3)) motive (λ _ → Bytes)
                      | wtrue => sharedWrap b"400" body
                      | wfalse =>
                          (match (eqi code (toU8 4)) motive (λ _ → Bytes)
                            | wtrue => sharedWrap b"404" body
                            | wfalse =>
                                (match (eqi code (toU8 5)) motive (λ _ → Bytes)
                                  | wtrue => sharedWrap b"406" body
                                  | wfalse => sharedWrap b"418" body))))

    def multiArmLen : run Π (code : U8) → Π (+ body : Bytes) → U64 :=
      λ (code : U8) → λ (+ body : Bytes) → bytesLen (multiArm code body)

    def leafLoop : run internal Π (n : Nat) → Π (+ acc : U64) → U64 :=
      λ (n : Nat) → λ (+ acc : U64) →
        match n motive (λ _ → U64)
          | 0 => acc
          | suc k => leafLoop k (addi acc (toU64 3))

    def midLoop : run internal Π (n : Nat) → Π (+ acc : U64) → U64 :=
      λ (n : Nat) → λ (+ acc : U64) →
        match n motive (λ _ → U64)
          | 0 => leafLoop (suc (suc 0)) acc
          | suc k => midLoop k (addi acc (toU64 1))

    def entryGoto : run Π (n : Nat) → U64 :=
      λ (n : Nat) → midLoop n (toU64 10)

    def perfLeaf : run internal Π (n : Nat) → Π (+ acc : U64) → U64 :=
      λ (n : Nat) → λ (+ acc : U64) →
        match n motive (λ _ → U64)
          | 0 => acc
          | suc k => perfLeaf k (addi acc (toU64 7))

    def perfMid : run internal Π (n : Nat) → Π (+ s : Slice) → U64 :=
      λ (n : Nat) → λ (+ s : Slice) →
        let (x, _) = (sliceUntil s (toU8 44), sliceAfter s (toU8 44)) in
        let (y, _) = (sliceUntil s (toU8 59), sliceAfter s (toU8 59)) in
        perfLeaf n (addi (sliceLen x) (sliceLen y))

    def perfCaller : run Π (n : Nat) → Π (+ s : Slice) → U64 :=
      λ (n : Nat) → λ (+ s : Slice) → addi (perfMid n s) (perfMid (suc 0) s)

    data BigRec : Type where
      mkBig : Bytes → Bytes → Bytes → BigRec

    def bigWrap : run internal Π (+ r : BigRec) → Bytes :=
      λ (+ r : BigRec) →
        match r motive (λ _ → Bytes)
          | mkBig a b c => bytesCat a (bytesCat b":" (bytesCat b (bytesCat b":" c)))

    def bigEntry : run Π (+ x : Bytes) → Π (+ y : Bytes) → Bytes :=
      λ (+ x : Bytes) → λ (+ y : Bytes) →
        match (eqi (bytesLen x) (toU64 0)) motive (λ _ → Bytes)
          | wtrue => bigWrap (mkBig b"e1" y b"z")
          | wfalse =>
              (match (eqi (bytesLen x) (toU64 1)) motive (λ _ → Bytes)
                | wtrue => bigWrap (mkBig x y b"1")
                | wfalse =>
                    (match (eqi (bytesLen x) (toU64 2)) motive (λ _ → Bytes)
                      | wtrue => bigWrap (mkBig x y b"2")
                      | wfalse =>
                          (match (eqi (bytesLen x) (toU64 3)) motive (λ _ → Bytes)
                            | wtrue => bigWrap (mkBig x y b"3")
                            | wfalse =>
                                (match (eqi (bytesLen x) (toU64 4)) motive (λ _ → Bytes)
                                  | wtrue => bigWrap (mkBig x y b"4")
                                  | wfalse => bigWrap (mkBig x y b"5")))))

    def bigEntryLen : run Π (+ x : Bytes) → Π (+ y : Bytes) → U64 :=
      λ (+ x : Bytes) → λ (+ y : Bytes) → bytesLen (bigEntry x y)
    """

    calls = [
      {"multiArmLen", [{:u8, "1"}, {:slice, "ok"}], :u64},
      {"multiArmLen", [{:u8, "4"}, {:slice, "missing"}], :u64},
      {"multiArmLen", [{:u8, "9"}, {:slice, ""}], :u64},
      {"entryGoto", [{:nat, "0"}], :u64},
      {"entryGoto", [{:nat, "5"}], :u64},
      {"perfCaller", [{:nat, "0"}, {:slice, "ab,cd;ef"}], :u64},
      {"perfCaller", [{:nat, "4"}, {:slice, "ab,cd;ef"}], :u64},
      {"bigEntryLen", [{:slice, ""}, {:slice, "yy"}], :u64},
      {"bigEntryLen", [{:slice, "ab"}, {:slice, "cde"}], :u64},
      {"bigEntryLen", [{:slice, "hello"}, {:slice, "world"}], :u64}
    ]

    {dir, cob} = emit!(src)
    assert_matches(dir, cob, calls)
    assert_matches(dir, cob, calls, ["-O2", "-fstatic-call"])
    assert_matches(dir, cob, calls, ["-debug"])

    # Also test aliased direct output through the guarded sharedWrap helper.
    alias_drv = """
    >>SOURCE FORMAT FREE
    IDENTIFICATION DIVISION.
    PROGRAM-ID. DRV.
    DATA DIVISION.
    WORKING-STORAGE SECTION.
    01 CODEV USAGE BINARY-CHAR UNSIGNED.
    01 BUF.
       03 BUF-L USAGE BINARY-LONG UNSIGNED.
       03 BUF-B PIC X(4096).
    01 Z PIC Z(9)9.
    PROCEDURE DIVISION.
        MOVE 2 TO CODEV
        MOVE 4 TO BUF-L
        MOVE "body" TO BUF-B(1:4)
        CALL "MULTIARM" USING BY REFERENCE CODEV BUF BUF
        MOVE BUF-L TO Z
        DISPLAY "LEN=" FUNCTION TRIM(Z)
        DISPLAY "HEAD=" BUF-B(1:12)
        STOP RUN.
    END PROGRAM DRV.
    """

    for flags <- [["-O2"], ["-debug"]] do
      out = compile_run(dir, cob, alias_drv, flags)
      assert String.split(out, "\n", trim: true) == ["LEN=25", "HEAD=HTTP/1.1 201"]
    end

    # Also verify aliased by_ptr BigRec tail GO TO directly into caller buffer.
    big_drv = """
    >>SOURCE FORMAT FREE
    IDENTIFICATION DIVISION.
    PROGRAM-ID. DRV.
    DATA DIVISION.
    WORKING-STORAGE SECTION.
    01 B1.
       03 B1-L USAGE BINARY-LONG UNSIGNED VALUE 2.
       03 B1-B PIC X(4096) VALUE "hi".
    01 B2.
       03 B2-L USAGE BINARY-LONG UNSIGNED VALUE 3.
       03 B2-B PIC X(4096) VALUE "mid".
    PROCEDURE DIVISION.
        CALL "BIGENTRY" USING BY REFERENCE B1 B2 B1
        DISPLAY "BIG=" B1-B(1:B1-L)
        STOP RUN.
    END PROGRAM DRV.
    """

    for flags <- [["-O2"], ["-debug"]] do
      out = compile_run(dir, cob, big_drv, flags)
      assert String.split(out, "\n", trim: true) == ["BIG=hi:mid:2"]
    end
  end

  @tag skip: @cobc_skip
  test "outside_called direct_ext entries tail-calling helpers overwrite sentinel output buffers" do
    src = """
    def tcoLeaf : run internal Π (n : Nat) → Π (+ s : Bytes) → Bytes :=
      λ (n : Nat) → λ (+ s : Bytes) →
        match n motive (λ _ → Bytes)
          | 0 =>
              (match (eqi (bytesLen s) (toU64 0)) motive (λ _ → Bytes)
                | wtrue => b""
                | wfalse => bytesCat b"helped:" s)
          | suc k => tcoLeaf k s

    def tcoEnd : run internal Π (n : Nat) → Π (+ s : Bytes) → Bytes :=
      λ (n : Nat) → λ (+ s : Bytes) →
        match n motive (λ _ → Bytes)
          | 0 => bytesCat b"chain:" s
          | suc k => tcoEnd k s

    def tcoMid : run internal Π (n : Nat) → Π (+ s : Bytes) → Bytes :=
      λ (n : Nat) → λ (+ s : Bytes) →
        match n motive (λ _ → Bytes)
          | 0 => tcoEnd (suc 0) s
          | suc k => tcoMid k s

    def entryTco : run Π (m : Nat) → Π (+ flag : U8) → Π (n : Nat) → Π (+ s : Bytes) → Bytes :=
      λ (m : Nat) → λ (+ flag : U8) → λ (n : Nat) → λ (+ s : Bytes) →
        match m motive (λ _ → Bytes)
          | 0 =>
              (match (eqi flag (toU8 0)) motive (λ _ → Bytes)
                | wtrue => bytesCat b"direct:" s
                | wfalse =>
                    (match (eqi flag (toU8 1)) motive (λ _ → Bytes)
                      | wtrue => tcoLeaf n s
                      | wfalse => tcoMid n s))
          | suc k => entryTco k flag n s

    def recCallerTco : run Π (m : Nat) → Π (flag : U8) → Π (+ s : Bytes) → Bytes :=
      λ (m : Nat) → λ (flag : U8) → λ (+ s : Bytes) →
        match m motive (λ _ → Bytes)
          | 0 => entryTco (suc 0) flag (suc 0) s
          | suc k => bytesCat b"r" (recCallerTco k flag s)

    def plainLeaf : run internal Π (n : Nat) → Π (+ s : Bytes) → Bytes :=
      λ (n : Nat) → λ (+ s : Bytes) →
        match n motive (λ _ → Bytes)
          | 0 =>
              (match (eqi (bytesLen s) (toU64 0)) motive (λ _ → Bytes)
                | wtrue => b""
                | wfalse => bytesCat b"pleaf:" s)
          | suc k => plainLeaf k s

    def plainEnd : run internal Π (n : Nat) → Π (+ s : Bytes) → Bytes :=
      λ (n : Nat) → λ (+ s : Bytes) →
        match n motive (λ _ → Bytes)
          | 0 => bytesCat b"pchain:" s
          | suc k => plainEnd k s

    def plainMid : run internal Π (n : Nat) → Π (+ s : Bytes) → Bytes :=
      λ (n : Nat) → λ (+ s : Bytes) →
        match n motive (λ _ → Bytes)
          | 0 => plainEnd (suc 0) s
          | suc k => plainMid k s

    def plainEnd2 : run internal Π (n : Nat) → Π (+ s : Bytes) → Bytes :=
      λ (n : Nat) → λ (+ s : Bytes) →
        match n motive (λ _ → Bytes)
          | 0 => bytesCat b"p2end:" s
          | suc k => plainEnd2 k s

    def plainMidPlain : run internal Π (n : Nat) → Π (+ s : Bytes) → Bytes :=
      λ (n : Nat) → λ (+ s : Bytes) →
        match (eqi (bytesLen s) (toU64 0)) motive (λ _ → Bytes)
          | wtrue => plainEnd2 n s
          | wfalse =>
              (match (eqi (bytesLen s) (toU64 1)) motive (λ _ → Bytes)
                | wtrue => plainEnd2 (suc n) s
                | wfalse =>
                    (match (eqi (bytesLen s) (toU64 2)) motive (λ _ → Bytes)
                      | wtrue => plainEnd2 (suc (suc n)) s
                      | wfalse =>
                          (match (eqi (bytesLen s) (toU64 3)) motive (λ _ → Bytes)
                            | wtrue => plainEnd2 n s
                            | wfalse => plainEnd2 (suc n) s)))

    def entryPlain : run Π (+ flag : U8) → Π (n : Nat) → Π (+ s : Bytes) → Bytes :=
      λ (+ flag : U8) → λ (n : Nat) → λ (+ s : Bytes) →
        match (eqi flag (toU8 0)) motive (λ _ → Bytes)
          | wtrue => bytesCat b"pdir:" (bytesCat s (bytesCat b":" (bytesCat s b"!")))
          | wfalse =>
              (match (eqi flag (toU8 1)) motive (λ _ → Bytes)
                | wtrue => plainLeaf n s
                | wfalse =>
                    (match (eqi flag (toU8 2)) motive (λ _ → Bytes)
                      | wtrue => plainMid n s
                      | wfalse =>
                          (match (eqi flag (toU8 3)) motive (λ _ → Bytes)
                            | wtrue => plainMidPlain n s
                            | wfalse => plainMidPlain (suc n) s)))

    def recCallerPlain : run Π (m : Nat) → Π (+ flag : U8) → Π (+ s : Bytes) → Bytes :=
      λ (m : Nat) → λ (+ flag : U8) → λ (+ s : Bytes) →
        match m motive (λ _ → Bytes)
          | 0 =>
              (match (eqi flag (toU8 9)) motive (λ _ → Bytes)
                | wtrue => entryPlain (toU8 0) 0 s
                | wfalse => entryPlain flag (suc 0) s)
          | suc k => bytesCat b"p" (recCallerPlain k flag s)

    def strEnd : run internal Π (n : Nat) → Π (+ s : String) → String :=
      λ (n : Nat) → λ (+ s : String) →
        match n motive (λ _ → String)
          | 0 =>
              (match (strLen s) motive (λ _ → String)
                | 0 => ""
                | suc _ => strCat "α:" s)
          | suc k => strEnd k s

    def strMid : run internal Π (n : Nat) → Π (+ s : String) → String :=
      λ (n : Nat) → λ (+ s : String) →
        match n motive (λ _ → String)
          | 0 => strEnd (suc 0) s
          | suc k => strMid k s

    def entryStr : run Π (+ flag : U8) → Π (n : Nat) → Π (+ s : String) → String :=
      λ (+ flag : U8) → λ (n : Nat) → λ (+ s : String) →
        match (eqi flag (toU8 0)) motive (λ _ → String)
          | wtrue => strCat "β:" (strCat s (strCat ":" (strCat s "!")))
          | wfalse =>
              (match (eqi flag (toU8 2)) motive (λ _ → String)
                | wtrue => strCat "γ:" (strCat s (strCat ":" (strCat s "?")))
                | wfalse =>
                    (match (eqi flag (toU8 3)) motive (λ _ → String)
                      | wtrue => strCat "δ:" (strCat s (strCat ":" (strCat s ".")))
                      | wfalse => strMid n s))

    def recCallerStr : run Π (m : Nat) → Π (+ flag : U8) → Π (+ s : String) → String :=
      λ (m : Nat) → λ (+ flag : U8) → λ (+ s : String) →
        match m motive (λ _ → String)
          | 0 =>
              (match (eqi flag (toU8 9)) motive (λ _ → String)
                | wtrue => entryStr (toU8 0) 0 s
                | wfalse => entryStr flag (suc 0) s)
          | suc k => strCat "s" (recCallerStr k flag s)

    def tcoLen : run Π (flag : U8) → Π (+ s : Bytes) → Π (m : Nat) → U64 :=
      λ (flag : U8) → λ (+ s : Bytes) → λ (m : Nat) → bytesLen (recCallerTco m flag s)

    def plainLen : run Π (flag : U8) → Π (+ s : Bytes) → Π (m : Nat) → U64 :=
      λ (flag : U8) → λ (+ s : Bytes) → λ (m : Nat) → bytesLen (recCallerPlain m flag s)

    def strRecLen : run Π (m : Nat) → Π (+ s : String) → Nat :=
      λ (m : Nat) → λ (+ s : String) → strLen (recCallerStr m (toU8 1) s)
    """

    {dir, cob} = emit!(src)

    calls = [
      {"tcoLen", [{:u8, "0"}, {:slice, "xyz"}, {:nat, "2"}], :u64},
      {"tcoLen", [{:u8, "1"}, {:slice, "xyz"}, {:nat, "2"}], :u64},
      {"tcoLen", [{:u8, "2"}, {:slice, "xyz"}, {:nat, "2"}], :u64},
      {"plainLen", [{:u8, "0"}, {:slice, "a,b"}, {:nat, "2"}], :u64},
      {"plainLen", [{:u8, "1"}, {:slice, "xyz"}, {:nat, "2"}], :u64},
      {"plainLen", [{:u8, "2"}, {:slice, "xyz"}, {:nat, "2"}], :u64},
      {"plainLen", [{:u8, "3"}, {:slice, "a,b;c"}, {:nat, "2"}], :u64},
      {"strRecLen", [{:nat, "2"}, {:string, "café"}], :nat}
    ]

    assert_matches(dir, cob, calls)
    assert_matches(dir, cob, calls, ["-debug"])

    drv = """
    >>SOURCE FORMAT FREE
    IDENTIFICATION DIVISION.
    PROGRAM-ID. DRV.
    DATA DIVISION.
    WORKING-STORAGE SECTION.
    01 MV USAGE BINARY-DOUBLE UNSIGNED.
    01 NV USAGE BINARY-DOUBLE UNSIGNED.
    01 FV USAGE BINARY-CHAR UNSIGNED.
    01 Z PIC Z(9)9.
    01 INB.
       03 INB-L USAGE BINARY-LONG UNSIGNED.
       03 INB-B PIC X(4096).
    01 OUTB.
       03 OUTB-L USAGE BINARY-LONG UNSIGNED.
       03 OUTB-B PIC X(4096).
    01 INS.
       03 INS-L USAGE BINARY-LONG UNSIGNED.
       03 INS-C USAGE BINARY-LONG UNSIGNED.
       03 INS-B PIC X(4096).
    01 OUTS.
       03 OUTS-L USAGE BINARY-LONG UNSIGNED.
       03 OUTS-C USAGE BINARY-LONG UNSIGNED.
       03 OUTS-B PIC X(4096).
    PROCEDURE DIVISION.
        *> :tco direct_ext entry, flag 0 (direct bytesCat)
        PERFORM RESET-OUTB
        MOVE 2 TO MV
        MOVE 0 TO FV
        MOVE 1 TO NV
        MOVE 3 TO INB-L
        MOVE "abc" TO INB-B(1:3)
        CALL "ENTRYTCO" USING BY REFERENCE MV FV NV INB OUTB
        PERFORM SHOW-OUTB-T0

        *> :tco direct_ext entry, flag 1 (1-hop tail helper, non-empty)
        PERFORM RESET-OUTB
        MOVE 2 TO MV
        MOVE 1 TO FV
        MOVE 1 TO NV
        MOVE 3 TO INB-L
        MOVE "abc" TO INB-B(1:3)
        CALL "ENTRYTCO" USING BY REFERENCE MV FV NV INB OUTB
        PERFORM SHOW-OUTB-T1

        *> :tco direct_ext entry, flag 1 (1-hop tail helper, empty overwrites sentinel)
        PERFORM RESET-OUTB
        MOVE 1 TO MV
        MOVE 1 TO FV
        MOVE 1 TO NV
        MOVE 0 TO INB-L
        CALL "ENTRYTCO" USING BY REFERENCE MV FV NV INB OUTB
        MOVE OUTB-L TO Z
        DISPLAY "T1E=" FUNCTION TRIM(Z)

        *> :tco direct_ext entry, flag 2 (2-hop tail chain tcoMid -> tcoEnd)
        PERFORM RESET-OUTB
        MOVE 2 TO MV
        MOVE 2 TO FV
        MOVE 2 TO NV
        MOVE 3 TO INB-L
        MOVE "abc" TO INB-B(1:3)
        CALL "ENTRYTCO" USING BY REFERENCE MV FV NV INB OUTB
        PERFORM SHOW-OUTB-T2

        *> :tco aliased input and output buffer through 2-hop tail chain
        MOVE 2 TO MV
        MOVE 2 TO FV
        MOVE 1 TO NV
        MOVE 4 TO INB-L
        MOVE "self" TO INB-B(1:4)
        CALL "ENTRYTCO" USING BY REFERENCE MV FV NV INB INB
        MOVE INB-L TO Z
        DISPLAY "TA=" FUNCTION TRIM(Z) ":" INB-B(1:INB-L)

        *> Recursive caller invoking :tco entry on 1-hop and 2-hop arms
        PERFORM RESET-OUTB
        MOVE 2 TO MV
        MOVE 1 TO FV
        MOVE 3 TO INB-L
        MOVE "xyz" TO INB-B(1:3)
        CALL "RECCALLERTCO" USING BY REFERENCE MV FV INB OUTB
        MOVE OUTB-L TO Z
        DISPLAY "RT1=" FUNCTION TRIM(Z) ":" OUTB-B(1:OUTB-L)

        PERFORM RESET-OUTB
        MOVE 2 TO MV
        MOVE 2 TO FV
        MOVE 3 TO INB-L
        MOVE "xyz" TO INB-B(1:3)
        CALL "RECCALLERTCO" USING BY REFERENCE MV FV INB OUTB
        MOVE OUTB-L TO Z
        DISPLAY "RT2=" FUNCTION TRIM(Z) ":" OUTB-B(1:OUTB-L)

        *> :plain direct_ext entry, flag 0 (direct bytesCat)
        PERFORM RESET-OUTB
        MOVE 0 TO FV
        MOVE 1 TO NV
        MOVE 3 TO INB-L
        MOVE "a,b" TO INB-B(1:3)
        CALL "ENTRYPLAIN" USING BY REFERENCE FV NV INB OUTB
        MOVE OUTB-L TO Z
        DISPLAY "P0=" FUNCTION TRIM(Z) ":" OUTB-B(1:OUTB-L)

        *> :plain direct_ext entry, flag 1 (1-hop tail helper, non-empty)
        PERFORM RESET-OUTB
        MOVE 1 TO FV
        MOVE 2 TO NV
        MOVE 3 TO INB-L
        MOVE "abc" TO INB-B(1:3)
        CALL "ENTRYPLAIN" USING BY REFERENCE FV NV INB OUTB
        MOVE OUTB-L TO Z
        DISPLAY "P1=" FUNCTION TRIM(Z) ":" OUTB-B(1:OUTB-L)

        *> :plain direct_ext entry, flag 1 (empty overwrites sentinel)
        PERFORM RESET-OUTB
        MOVE 1 TO FV
        MOVE 1 TO NV
        MOVE 0 TO INB-L
        CALL "ENTRYPLAIN" USING BY REFERENCE FV NV INB OUTB
        MOVE OUTB-L TO Z
        DISPLAY "P1E=" FUNCTION TRIM(Z)

        *> :plain direct_ext entry, flag 2 (2-hop tail chain plainMid -> plainEnd)
        PERFORM RESET-OUTB
        MOVE 2 TO FV
        MOVE 2 TO NV
        MOVE 3 TO INB-L
        MOVE "abc" TO INB-B(1:3)
        CALL "ENTRYPLAIN" USING BY REFERENCE FV NV INB OUTB
        MOVE OUTB-L TO Z
        DISPLAY "P2=" FUNCTION TRIM(Z) ":" OUTB-B(1:OUTB-L)

        *> :plain direct_ext entry, flag 3 (2-hop :plain mid -> :tco end)
        PERFORM RESET-OUTB
        MOVE 3 TO FV
        MOVE 1 TO NV
        MOVE 5 TO INB-L
        MOVE "a,b;c" TO INB-B(1:5)
        CALL "ENTRYPLAIN" USING BY REFERENCE FV NV INB OUTB
        MOVE OUTB-L TO Z
        DISPLAY "P3=" FUNCTION TRIM(Z) ":" OUTB-B(1:OUTB-L)

        *> :plain aliased input and output buffer through 2-hop chain
        MOVE 2 TO FV
        MOVE 1 TO NV
        MOVE 4 TO INB-L
        MOVE "same" TO INB-B(1:4)
        CALL "ENTRYPLAIN" USING BY REFERENCE FV NV INB INB
        MOVE INB-L TO Z
        DISPLAY "PA=" FUNCTION TRIM(Z) ":" INB-B(1:INB-L)

        *> Recursive caller invoking :plain entry on 2-hop arm
        PERFORM RESET-OUTB
        MOVE 2 TO MV
        MOVE 2 TO FV
        MOVE 3 TO INB-L
        MOVE "xyz" TO INB-B(1:3)
        CALL "RECCALLERPLAIN" USING BY REFERENCE MV FV INB OUTB
        MOVE OUTB-L TO Z
        DISPLAY "RP2=" FUNCTION TRIM(Z) ":" OUTB-B(1:OUTB-L)

        *> :plain String direct_ext entry, direct arm + 2-hop tail chain + empty overwrite
        PERFORM RESET-OUTS
        MOVE 0 TO FV
        MOVE 1 TO NV
        MOVE 5 TO INS-L
        MOVE 4 TO INS-C
        MOVE X"636166C3A9" TO INS-B(1:5)
        CALL "ENTRYSTR" USING BY REFERENCE FV NV INS OUTS
        MOVE OUTS-L TO Z
        DISPLAY "S0L=" FUNCTION TRIM(Z)
        MOVE OUTS-C TO Z
        DISPLAY "S0C=" FUNCTION TRIM(Z)
        DISPLAY "S0B=" OUTS-B(1:OUTS-L)

        PERFORM RESET-OUTS
        MOVE 1 TO FV
        MOVE 2 TO NV
        MOVE 5 TO INS-L
        MOVE 4 TO INS-C
        MOVE X"636166C3A9" TO INS-B(1:5)
        CALL "ENTRYSTR" USING BY REFERENCE FV NV INS OUTS
        MOVE OUTS-L TO Z
        DISPLAY "S1L=" FUNCTION TRIM(Z)
        MOVE OUTS-C TO Z
        DISPLAY "S1C=" FUNCTION TRIM(Z)
        DISPLAY "S1B=" OUTS-B(1:OUTS-L)

        PERFORM RESET-OUTS
        MOVE 1 TO FV
        MOVE 1 TO NV
        MOVE 0 TO INS-L
        MOVE 0 TO INS-C
        CALL "ENTRYSTR" USING BY REFERENCE FV NV INS OUTS
        MOVE OUTS-L TO Z
        DISPLAY "S1EL=" FUNCTION TRIM(Z)
        MOVE OUTS-C TO Z
        DISPLAY "S1EC=" FUNCTION TRIM(Z)

        PERFORM RESET-OUTS
        MOVE 2 TO MV
        MOVE 1 TO FV
        MOVE 5 TO INS-L
        MOVE 4 TO INS-C
        MOVE X"636166C3A9" TO INS-B(1:5)
        CALL "RECCALLERSTR" USING BY REFERENCE MV FV INS OUTS
        MOVE OUTS-L TO Z
        DISPLAY "RSL=" FUNCTION TRIM(Z)
        MOVE OUTS-C TO Z
        DISPLAY "RSC=" FUNCTION TRIM(Z)
        DISPLAY "RSB=" OUTS-B(1:OUTS-L)
        STOP RUN.

    RESET-OUTB.
        MOVE 6 TO OUTB-L
        MOVE "STALE!" TO OUTB-B(1:6).
    RESET-OUTS.
        MOVE 6 TO OUTS-L
        MOVE 6 TO OUTS-C
        MOVE "STALE!" TO OUTS-B(1:6).
    SHOW-OUTB-T0.
        MOVE OUTB-L TO Z
        DISPLAY "T0=" FUNCTION TRIM(Z) ":" OUTB-B(1:OUTB-L).
    SHOW-OUTB-T1.
        MOVE OUTB-L TO Z
        DISPLAY "T1=" FUNCTION TRIM(Z) ":" OUTB-B(1:OUTB-L).
    SHOW-OUTB-T2.
        MOVE OUTB-L TO Z
        DISPLAY "T2=" FUNCTION TRIM(Z) ":" OUTB-B(1:OUTB-L).
    END PROGRAM DRV.
    """

    want = [
      "T0=10:direct:abc",
      "T1=10:helped:abc",
      "T1E=0",
      "T2=9:chain:abc",
      "TA=10:chain:self",
      "RT1=12:rrhelped:xyz",
      "RT2=11:rrchain:xyz",
      "P0=13:pdir:a,b:a,b!",
      "P1=9:pleaf:abc",
      "P1E=0",
      "P2=10:pchain:abc",
      "P3=11:p2end:a,b;c",
      "PA=11:pchain:same",
      "RP2=12:pppchain:xyz",
      "S0L=15",
      "S0C=12",
      "S0B=β:café:café!",
      "S1L=8",
      "S1C=6",
      "S1B=α:café",
      "S1EL=0",
      "S1EC=0",
      "RSL=10",
      "RSC=8",
      "RSB=ssα:café"
    ]

    for flags <- [["-O2"], ["-O2", "-fstatic-call"], ["-debug"]] do
      out = compile_run(dir, cob, drv, flags)
      assert String.split(out, "\n", trim: true) == want
    end
  end

  defp emit!(src) do
    dir = Path.join(System.tmp_dir!(), "muro-cobol-live-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, "book.muro")
    File.write!(path, src)
    assert {:ok, [cob]} = Muro.emit_cobol(path)
    {dir, cob}
  end

  defp assert_matches(dir, cob, calls, flags \\ ["-O2"]) do
    book = Path.join(dir, "book.muro")
    expected = Enum.map(calls, fn {name, args, _ret} -> run!(book, name, args) end)
    driver = driver(calls)
    out = compile_run(dir, cob, driver, flags)
    got = out |> String.split("\n", trim: true) |> Enum.map(&String.trim/1)

    assert length(got) == length(expected)

    Enum.with_index(calls)
    |> Enum.zip(Enum.zip(expected, got))
    |> Enum.each(fn {{{name, args, _}, i}, {want, line}} ->
      assert line == "C#{i} #{want}",
             "#{name} #{inspect(args)}: cobol #{inspect(line)} muro #{inspect(want)}"
    end)
  end

  defp run!(book, name, args) do
    literals = Enum.map(args, &literal/1)
    assert {:ok, text} = Muro.Run.eval(book, name, literals)
    text
  end

  defp literal({:slice, bin}) do
    body =
      bin
      |> :binary.bin_to_list()
      |> Enum.map_join(fn
        ?\\ -> "\\\\"
        ?" -> "\\\""
        ?\n -> "\\n"
        ?\r -> "\\r"
        ?\t -> "\\t"
        b when b >= 32 and b <= 126 -> <<b>>
        b -> "\\x" <> (b |> Integer.to_string(16) |> String.pad_leading(2, "0"))
      end)

    "b\"" <> body <> "\""
  end

  defp literal({:string, text}), do: text

  defp literal({_kind, text}), do: text

  defp driver(calls) do
    parts = Enum.with_index(calls)

    body =
      Enum.map_join(parts, "\n", fn {{name, args, ret}, i} ->
        id = Muro.Emit.Cobol.mangle(name)
        args_sql = arg_moves(args)
        using = (arg_names(args) ++ [ret_name(ret)]) |> Enum.join(" ")

        """
        P-#{i}.
            #{args_sql}CALL "#{id}" USING BY REFERENCE #{using}
            #{show(ret, "C#{i}")}
        """
      end)

    performs = Enum.map_join(parts, "\n", fn {_, i} -> "    PERFORM P-#{i}" end)

    """
    >>SOURCE FORMAT FREE
    IDENTIFICATION DIVISION.
    PROGRAM-ID. DRV.
    DATA DIVISION.
    WORKING-STORAGE SECTION.
    01 Z PIC Z(19)9.
    01 S PIC -(19)9.
    01 NATV USAGE BINARY-DOUBLE UNSIGNED.
    01 U64V USAGE BINARY-DOUBLE UNSIGNED.
    01 U32V USAGE BINARY-LONG UNSIGNED.
    01 U8V USAGE BINARY-CHAR UNSIGNED.
    01 I64V USAGE BINARY-DOUBLE SIGNED.
    01 AN USAGE BINARY-DOUBLE UNSIGNED.
    01 BN USAGE BINARY-DOUBLE UNSIGNED.
    01 CN USAGE BINARY-DOUBLE UNSIGNED.
    01 AU USAGE BINARY-CHAR UNSIGNED.
    01 BU USAGE BINARY-CHAR UNSIGNED.
    01 AI USAGE BINARY-DOUBLE SIGNED.
    01 BI USAGE BINARY-DOUBLE SIGNED.
    01 A64 USAGE BINARY-DOUBLE UNSIGNED.
    01 B64 USAGE BINARY-DOUBLE UNSIGNED.
    01 C64 USAGE BINARY-DOUBLE UNSIGNED.
    01 D64 USAGE BINARY-DOUBLE UNSIGNED.
    01 A32 USAGE BINARY-LONG UNSIGNED.
    01 B32 USAGE BINARY-LONG UNSIGNED.
    01 REQ1.
       03 REQ1-L USAGE BINARY-LONG UNSIGNED.
       03 REQ1-B PIC X(4096).
    01 REQ2.
       03 REQ2-L USAGE BINARY-LONG UNSIGNED.
       03 REQ2-B PIC X(4096).
    01 STR1.
       03 STR1-L USAGE BINARY-LONG UNSIGNED.
       03 STR1-C USAGE BINARY-LONG UNSIGNED.
       03 STR1-B PIC X(4096).
    01 STR2.
       03 STR2-L USAGE BINARY-LONG UNSIGNED.
       03 STR2-C USAGE BINARY-LONG UNSIGNED.
       03 STR2-B PIC X(4096).
    PROCEDURE DIVISION.
    MAIN-PARA.
    #{performs}
        STOP RUN.
    #{body}
    END PROGRAM DRV.
    """
  end

  defp arg_moves(args) do
    args
    |> Enum.with_index(1)
    |> Enum.map_join("", fn {arg, i} -> move(arg, i) end)
  end

  defp move({:nat, n}, i), do: "MOVE #{n} TO #{nth(:nat, i)}\n    "
  defp move({:u64, n}, i), do: "MOVE #{n} TO #{nth(:u64, i)}\n    "
  defp move({:u32, n}, i), do: "MOVE #{n} TO #{nth(:u32, i)}\n    "
  defp move({:u8, n}, i), do: "MOVE #{n} TO #{nth(:u8, i)}\n    "
  defp move({:i64, n}, i), do: "MOVE #{n} TO #{nth(:i64, i)}\n    "

  defp move({:slice, bin}, i) do
    slot = nth(:slice, i)
    hex = Base.encode16(bin)
    n = byte_size(bin)

    if n == 0 do
      "MOVE 0 TO #{slot}-L\n    "
    else
      "MOVE #{n} TO #{slot}-L\n    MOVE X\"#{hex}\" TO #{slot}-B(1:#{n})\n    "
    end
  end

  defp move({:string, text}, i) do
    slot = nth(:string, i)
    hex = Base.encode16(text)
    n = byte_size(text)
    c = Muro.Print.scalar_count(text)

    if n == 0 do
      "MOVE 0 TO #{slot}-L\n    MOVE 0 TO #{slot}-C\n    "
    else
      "MOVE #{n} TO #{slot}-L\n    MOVE #{c} TO #{slot}-C\n    MOVE X\"#{hex}\" TO #{slot}-B(1:#{n})\n    "
    end
  end

  defp arg_names(args) do
    args
    |> Enum.with_index(1)
    |> Enum.map(fn {{kind, _}, i} -> nth(kind, i) end)
  end

  defp nth(:nat, 1), do: "AN"
  defp nth(:nat, 2), do: "BN"
  defp nth(:nat, 3), do: "CN"
  defp nth(:u64, 1), do: "A64"
  defp nth(:u64, 2), do: "B64"
  defp nth(:u64, 3), do: "C64"
  defp nth(:u64, 4), do: "D64"
  defp nth(:u32, 1), do: "A32"
  defp nth(:u32, 2), do: "B32"
  defp nth(:u8, 1), do: "AU"
  defp nth(:u8, 2), do: "BU"
  defp nth(:i64, 1), do: "AI"
  defp nth(:i64, 2), do: "BI"
  defp nth(:slice, 1), do: "REQ1"
  defp nth(:slice, 2), do: "REQ2"
  defp nth(:string, 1), do: "STR1"
  defp nth(:string, 2), do: "STR2"

  defp ret_name(:nat), do: "NATV"
  defp ret_name(:u64), do: "U64V"
  defp ret_name(:u32), do: "U32V"
  defp ret_name(:u8), do: "U8V"
  defp ret_name(:i64), do: "I64V"

  defp show(:i64, label), do: "MOVE I64V TO S\n    DISPLAY \"#{label} \" FUNCTION TRIM(S)."

  defp show(ret, label) do
    "MOVE #{ret_name(ret)} TO Z\n    DISPLAY \"#{label} \" FUNCTION TRIM(Z)."
  end

  # `System.cmd/3` needs a binary. `@cobc` is `nil` when `cobc` is not on
  # PATH, so pass `"cobc"` then. Those tests are skipped; without this
  # Elixir warns `System.cmd(nil, …)` and `--warnings-as-errors` aborts a
  # green run, as CI did.
  defp cobc!, do: @cobc || "cobc"

  defp compile_run(dir, cob, driver, flags \\ ["-O2"]) do
    drv = Path.join(dir, "drv.cob")
    bin = Path.join(dir, "drv")
    File.write!(drv, driver)

    {out, status} =
      System.cmd(cobc!(), ["-x", "-free"] ++ flags ++ ["-o", bin, drv, cob],
        stderr_to_stdout: true
      )

    assert status == 0, out
    {run, st} = System.cmd(bin, [], stderr_to_stdout: true)
    assert st == 0, run
    run
  end

  defp compile_status(cobc, args) do
    {_out, status} = System.cmd(cobc, args, stderr_to_stdout: true)
    status
  end

  # GnuCOBOL 3.1.2 lowers variable-length reference-modified `PIC X` copies to
  # `cob_move (COB_SET_FLD(...), COB_SET_FLD(...))`, whereas GnuCOBOL 3.2 uses
  # `memmove`. Scalar/numeric conversions always emit a non-refmod `cob_move`.
  defp assert_no_scalar_cob_move!(ctext, id) do
    [_, chunk] = Regex.run(~r/PROGRAM-ID .#{id}.(.*?)(?=PROGRAM-ID|\z)/s, ctext)
    [_, body] = Regex.run(~r/Paragraph MURO-ENTRY(.*?)exit_program:/s, chunk)

    scalar_moves =
      Regex.scan(~r/\bcob_move\b[^;]*;/, body)
      |> Enum.map(&hd/1)
      |> Enum.reject(
        &(&1 =~ ~r/\Acob_move\s*\(COB_SET_FLD\(.*&a_\d+\),\s*COB_SET_FLD\(.*&a_\d+\)\);\z/s)
      )

    assert scalar_moves == [],
           "#{id} unexpectedly emitted scalar cob_move:\n#{Enum.join(scalar_moves, "\n")}\n\n#{body}"
  end
end
