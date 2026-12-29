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
      |> String.replace("\\", "\\\\")
      |> String.replace("\"", "\\\"")
      |> String.replace("\n", "\\n")

    "b\"" <> body <> "\""
  end

  defp literal({_kind, text}), do: text

  defp driver(calls) do
    parts = Enum.with_index(calls)

    body =
      Enum.map_join(parts, "\n", fn {{name, args, ret}, i} ->
        id = Muro.Emit.Cobol.mangle(name)
        args_sql = arg_moves(args)
        using = (arg_names(args) ++ [ret_name(ret)]) |> Enum.join(" ")

        """
        C#{i}.
            #{args_sql}CALL "#{id}" USING BY REFERENCE #{using}
            #{show(ret, "C#{i}")}
        """
      end)

    performs = Enum.map_join(parts, "\n", fn {_, i} -> "    PERFORM C#{i}" end)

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
    01 A32 USAGE BINARY-LONG UNSIGNED.
    01 B32 USAGE BINARY-LONG UNSIGNED.
    01 REQ.
       03 REQ-L USAGE BINARY-LONG UNSIGNED.
       03 REQ-B PIC X(4096).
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

  defp move({:slice, bin}, _i) do
    hex = Base.encode16(bin)
    n = byte_size(bin)

    if n == 0 do
      "MOVE 0 TO REQ-L\n    "
    else
      "MOVE #{n} TO REQ-L\n    MOVE X\"#{hex}\" TO REQ-B(1:#{n})\n    "
    end
  end

  defp arg_names(args) do
    args
    |> Enum.with_index(1)
    |> Enum.map(fn {{kind, _}, i} -> if kind == :slice, do: "REQ", else: nth(kind, i) end)
  end

  defp nth(:nat, 1), do: "AN"
  defp nth(:nat, 2), do: "BN"
  defp nth(:nat, 3), do: "CN"
  defp nth(:u64, 1), do: "A64"
  defp nth(:u64, 2), do: "B64"
  defp nth(:u64, 3), do: "C64"
  defp nth(:u32, 1), do: "A32"
  defp nth(:u32, 2), do: "B32"
  defp nth(:u8, 1), do: "AU"
  defp nth(:u8, 2), do: "BU"
  defp nth(:i64, 1), do: "AI"
  defp nth(:i64, 2), do: "BI"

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
end
