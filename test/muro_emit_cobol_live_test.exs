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

  defp emit!(src) do
    dir = Path.join(System.tmp_dir!(), "muro-cobol-live-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, "book.muro")
    File.write!(path, src)
    assert {:ok, [cob]} = Muro.emit_cobol(path)
    {dir, cob}
  end

  defp assert_matches(dir, cob, calls) do
    book = Path.join(dir, "book.muro")
    expected = Enum.map(calls, fn {name, args, _ret} -> run!(book, name, args) end)
    driver = driver(calls)
    out = compile_run(dir, cob, driver)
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
    01 AU USAGE BINARY-CHAR UNSIGNED.
    01 BU USAGE BINARY-CHAR UNSIGNED.
    01 AI USAGE BINARY-DOUBLE SIGNED.
    01 BI USAGE BINARY-DOUBLE SIGNED.
    01 A64 USAGE BINARY-DOUBLE UNSIGNED.
    01 B64 USAGE BINARY-DOUBLE UNSIGNED.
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
  defp nth(:u64, 1), do: "A64"
  defp nth(:u64, 2), do: "B64"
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

  defp compile_run(dir, cob, driver) do
    drv = Path.join(dir, "drv.cob")
    bin = Path.join(dir, "drv")
    File.write!(drv, driver)

    {out, status} =
      System.cmd(cobc!(), ["-x", "-free", "-O2", "-o", bin, drv, cob], stderr_to_stdout: true)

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
