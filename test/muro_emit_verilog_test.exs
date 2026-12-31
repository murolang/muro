defmodule Muro.EmitVerilogTest do
  use ExUnit.Case, async: false

  import Bitwise
  import ExUnit.CaptureIO

  alias Muro.{Grade, IR, Load, Prelude}
  alias Muro.Emit.Verilog
  alias Muro.EmitVerilogTest.VerilogSim

  @u64_max 0xFFFFFFFFFFFFFFFF
  @i64_min 0x8000000000000000
  @i64_max 0x7FFFFFFFFFFFFFFF

  # ---------------------------------------------------------------------
  # Golden fixtures and structural invariants
  # ---------------------------------------------------------------------

  test "examples/verilog_alu.muro matches the golden Verilog fixture" do
    actual = render_file!("examples/verilog_alu.muro")
    golden = File.read!("test/fixtures/verilog/verilog_alu.v.golden")
    assert actual == golden

    assert actual =~ Verilog.trust_line()
    assert actual =~ "`default_nettype none"
    assert actual =~ "`default_nettype wire"

    # Evidence and internal helpers are absent as standalone modules.
    refute actual =~ "alu-add-wraps"
    refute actual =~ "alu_add_wraps"
    refute actual =~ "signed-shift-min"
    refute actual =~ "sum4-example"
    refute actual =~ "module sumVec"

    # Pure combinational Verilog-2001: no reg or always blocks (no latches).
    refute actual =~ ~r/\breg\b/
    refute actual =~ ~r/\balways\b/
  end

  test "std:gpu static 4-lane vector folds match the golden Verilog fixture" do
    actual = render_file!("test/fixtures/verilog/gpu_fold.muro")
    golden = File.read!("test/fixtures/verilog/gpu_fold.v.golden")
    assert actual == golden
    refute actual =~ "module greduce"
    refute actual =~ "module gmap"
    refute actual =~ "module gzip"
    refute actual =~ "module gscan8"
  end

  test "doc clauses are erased and produce identical Verilog bytes" do
    noted = """
    data Mode : Type where
      fast : Mode doc "single cycle"
      safe : Mode doc "checked"

    def choose : run Π (m : Mode) → Π (a : U8) → Π (b : U8) → U8 :=
      λ (m : Mode) → λ (a : U8) → λ (b : U8) →
        match m motive (λ _ → U8)
          | fast => a
          | safe => b

    doc choose "pick one byte"
    """

    plain = """
    data Mode : Type where
      fast : Mode
      safe : Mode

    def choose : run Π (m : Mode) → Π (a : U8) → Π (b : U8) → U8 :=
      λ (m : Mode) → λ (a : U8) → λ (b : U8) →
        match m motive (λ _ → U8)
          | fast => a
          | safe => b
    """

    assert render_src!("doc_test", noted) == render_src!("doc_test", plain)
    refute render_src!("doc_test", noted) =~ "single cycle"
    refute render_src!("doc_test", noted) =~ "pick one byte"
  end

  # ---------------------------------------------------------------------
  # Differential bit-for-bit verification against Muro.IR.Eval
  # ---------------------------------------------------------------------

  test "wrapping arithmetic, bitwise ops, and unsigned/signed comparisons agree bit for bit on boundary values" do
    src = """
    def add8 : run Π (a : U8) → Π (b : U8) → U8 := λ (a : U8) → λ (b : U8) → addi a b
    def sub8 : run Π (a : U8) → Π (b : U8) → U8 := λ (a : U8) → λ (b : U8) → subi a b
    def mul8 : run Π (a : U8) → Π (b : U8) → U8 := λ (a : U8) → λ (b : U8) → muli a b
    def and8 : run Π (a : U8) → Π (b : U8) → U8 := λ (a : U8) → λ (b : U8) → andi a b
    def or8  : run Π (a : U8) → Π (b : U8) → U8 := λ (a : U8) → λ (b : U8) → ori a b
    def xor8 : run Π (a : U8) → Π (b : U8) → U8 := λ (a : U8) → λ (b : U8) → xori a b
    def not8 : run Π (a : U8) → U8 := λ (a : U8) → noti a
    def eq8  : run Π (a : U8) → Π (b : U8) → WBool := λ (a : U8) → λ (b : U8) → eqi a b
    def lt8  : run Π (a : U8) → Π (b : U8) → WBool := λ (a : U8) → λ (b : U8) → lti a b
    def le8  : run Π (a : U8) → Π (b : U8) → WBool := λ (a : U8) → λ (b : U8) → lei a b

    def add32 : run Π (a : U32) → Π (b : U32) → U32 := λ (a : U32) → λ (b : U32) → addi a b
    def sub32 : run Π (a : U32) → Π (b : U32) → U32 := λ (a : U32) → λ (b : U32) → subi a b
    def mul32 : run Π (a : U32) → Π (b : U32) → U32 := λ (a : U32) → λ (b : U32) → muli a b
    def not32 : run Π (a : U32) → U32 := λ (a : U32) → noti a
    def lt32  : run Π (a : U32) → Π (b : U32) → WBool := λ (a : U32) → λ (b : U32) → lti a b

    def add64 : run Π (a : U64) → Π (b : U64) → U64 := λ (a : U64) → λ (b : U64) → addi a b
    def sub64 : run Π (a : U64) → Π (b : U64) → U64 := λ (a : U64) → λ (b : U64) → subi a b
    def mul64 : run Π (a : U64) → Π (b : U64) → U64 := λ (a : U64) → λ (b : U64) → muli a b
    def lt64  : run Π (a : U64) → Π (b : U64) → WBool := λ (a : U64) → λ (b : U64) → lti a b
    def le64  : run Π (a : U64) → Π (b : U64) → WBool := λ (a : U64) → λ (b : U64) → lei a b

    def addI  : run Π (a : I64) → Π (b : I64) → I64 := λ (a : I64) → λ (b : I64) → addi a b
    def subI  : run Π (a : I64) → Π (b : I64) → I64 := λ (a : I64) → λ (b : I64) → subi a b
    def mulI  : run Π (a : I64) → Π (b : I64) → I64 := λ (a : I64) → λ (b : I64) → muli a b
    def notI  : run Π (a : I64) → I64 := λ (a : I64) → noti a
    def eqI   : run Π (a : I64) → Π (b : I64) → WBool := λ (a : I64) → λ (b : I64) → eqi a b
    def ltI   : run Π (a : I64) → Π (b : I64) → WBool := λ (a : I64) → λ (b : I64) → lti a b
    def leI   : run Π (a : I64) → Π (b : I64) → WBool := λ (a : I64) → λ (b : I64) → lei a b
    """

    {verilog, ir_funs} = compile_for_oracle!("arith_ops", src)

    u8_vals = [0, 1, 127, 128, 254, 255]
    u32_vals = [0, 1, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFE, 0xFFFFFFFF]
    u64_vals = [0, 1, @i64_max, @i64_min, @u64_max - 1, @u64_max]

    u8_cases = for a <- u8_vals, b <- u8_vals, do: [{:word, :u8, a}, {:word, :u8, b}]
    u32_cases = for a <- u32_vals, b <- u32_vals, do: [{:word, :u32, a}, {:word, :u32, b}]
    u64_cases = for a <- u64_vals, b <- u64_vals, do: [{:word, :u64, a}, {:word, :u64, b}]
    i64_cases = for a <- u64_vals, b <- u64_vals, do: [{:word, :i64, a}, {:word, :i64, b}]

    for name <- ~w(add8 sub8 mul8 and8 or8 xor8 eq8 lt8 le8) do
      assert_oracle(verilog, ir_funs, name, u8_cases)
    end

    assert_oracle(verilog, ir_funs, "not8", Enum.map(u8_vals, &[{:word, :u8, &1}]))

    for name <- ~w(add32 sub32 mul32 lt32) do
      assert_oracle(verilog, ir_funs, name, u32_cases)
    end

    assert_oracle(verilog, ir_funs, "not32", Enum.map(u32_vals, &[{:word, :u32, &1}]))

    for name <- ~w(add64 sub64 mul64 lt64 le64) do
      assert_oracle(verilog, ir_funs, name, u64_cases)
    end

    for name <- ~w(addI subI mulI eqI ltI leI) do
      assert_oracle(verilog, ir_funs, name, i64_cases)
    end

    assert_oracle(verilog, ir_funs, "notI", Enum.map(u64_vals, &[{:word, :i64, &1}]))
  end

  test "constant and dynamic guarded shifts agree bit for bit at and past the width" do
    src = """
    def shl8c0  : run Π (x : U8) → U8 := λ (x : U8) → shli x 0
    def shl8c1  : run Π (x : U8) → U8 := λ (x : U8) → shli x 1
    def shl8c7  : run Π (x : U8) → U8 := λ (x : U8) → shli x 7
    def shl8c8  : run Π (x : U8) → U8 := λ (x : U8) → shli x 8
    def shl8c9  : run Π (x : U8) → U8 := λ (x : U8) → shli x 9
    def shr8c7  : run Π (x : U8) → U8 := λ (x : U8) → shri x 7
    def shr8c8  : run Π (x : U8) → U8 := λ (x : U8) → shri x 8

    def shl8d   : run Π (x : U8) → Π (n : U8) → U8 := λ (x : U8) → λ (n : U8) → shli x (toNat n)
    def shr8d   : run Π (x : U8) → Π (n : U8) → U8 := λ (x : U8) → λ (n : U8) → shri x (toNat n)

    def shl32d  : run Π (x : U32) → Π (n : U8) → U32 := λ (x : U32) → λ (n : U8) → shli x (toNat n)
    def shr32d  : run Π (x : U32) → Π (n : U8) → U32 := λ (x : U32) → λ (n : U8) → shri x (toNat n)

    def shl64d  : run Π (x : U64) → Π (n : U8) → U64 := λ (x : U64) → λ (n : U8) → shli x (toNat n)
    def shr64d  : run Π (x : U64) → Π (n : U8) → U64 := λ (x : U64) → λ (n : U8) → shri x (toNat n)

    def shrIc0  : run Π (x : I64) → I64 := λ (x : I64) → shri x 0
    def shrIc1  : run Π (x : I64) → I64 := λ (x : I64) → shri x 1
    def shrIc63 : run Π (x : I64) → I64 := λ (x : I64) → shri x 63
    def shrIc64 : run Π (x : I64) → I64 := λ (x : I64) → shri x 64
    def shrIc99 : run Π (x : I64) → I64 := λ (x : I64) → shri x 99
    def shlId   : run Π (x : I64) → Π (n : U8) → I64 := λ (x : I64) → λ (n : U8) → shli x (toNat n)
    def shrId   : run Π (x : I64) → Π (n : U8) → I64 := λ (x : I64) → λ (n : U8) → shri x (toNat n)
    def shrIdNegAmt : run Π (x : I64) → Π (n : I64) → I64 := λ (x : I64) → λ (n : I64) → shri x (toNat n)
    """

    {verilog, ir_funs} = compile_for_oracle!("shifts", src)

    u8_xs = [0, 1, 0x80, 0xA5, 0xFF]

    for name <- ~w(shl8c0 shl8c1 shl8c7 shl8c8 shl8c9 shr8c7 shr8c8) do
      assert_oracle(verilog, ir_funs, name, Enum.map(u8_xs, &[{:word, :u8, &1}]))
    end

    sh8_cases =
      for x <- u8_xs, n <- [0, 1, 4, 7, 8, 9, 255], do: [{:word, :u8, x}, {:word, :u8, n}]

    assert_oracle(verilog, ir_funs, "shl8d", sh8_cases)
    assert_oracle(verilog, ir_funs, "shr8d", sh8_cases)

    u32_xs = [0, 1, 0x80000000, 0xDEADBEEF, 0xFFFFFFFF]

    sh32_cases =
      for x <- u32_xs,
          n <- [0, 1, 16, 31, 32, 33, 64, 255],
          do: [{:word, :u32, x}, {:word, :u8, n}]

    assert_oracle(verilog, ir_funs, "shl32d", sh32_cases)
    assert_oracle(verilog, ir_funs, "shr32d", sh32_cases)

    u64_xs = [0, 1, @i64_max, @i64_min, @u64_max]

    sh64_cases =
      for x <- u64_xs,
          n <- [0, 1, 32, 62, 63, 64, 65, 255],
          do: [{:word, :u64, x}, {:word, :u8, n}]

    assert_oracle(verilog, ir_funs, "shl64d", sh64_cases)
    assert_oracle(verilog, ir_funs, "shr64d", sh64_cases)

    for name <- ~w(shrIc0 shrIc1 shrIc63 shrIc64 shrIc99) do
      assert_oracle(verilog, ir_funs, name, Enum.map(u64_xs, &[{:word, :i64, &1}]))
    end

    shI_cases =
      for x <- u64_xs,
          n <- [0, 1, 32, 62, 63, 64, 65, 255],
          do: [{:word, :i64, x}, {:word, :u8, n}]

    assert_oracle(verilog, ir_funs, "shlId", shI_cases)
    assert_oracle(verilog, ir_funs, "shrId", shI_cases)

    # I64 -1 has toNat = 2^64 - 1 >= 64, so shri guards to sign fill.
    neg_amt_cases =
      for x <- u64_xs,
          n <- [0, 1, 63, 64, @i64_min, @u64_max],
          do: [{:word, :i64, x}, {:word, :i64, n}]

    assert_oracle(verilog, ir_funs, "shrIdNegAmt", neg_amt_cases)
  end

  test "casts and checked arithmetic (addc, subc, mulc) agree bit for bit on overflow boundaries" do
    src = """
    def u8ToI64  : run Π (x : U8) → I64 := λ (x : U8) → asI64 x
    def u64ToU8  : run Π (x : U64) → U8 := λ (x : U64) → asU8 x
    def i64ToU32 : run Π (x : I64) → U32 := λ (x : I64) → asU32 x
    def u64ToI64 : run Π (x : U64) → I64 := λ (x : U64) → asI64 x
    def i64ToU64 : run Π (x : I64) → U64 := λ (x : I64) → asU64 x
    def viaToNat : run Π (x : U8) → U32 := λ (x : U8) → toU32 (toNat x)

    def cadd8  : run Π (a : U8) → Π (b : U8) → Opt U8 := λ (a : U8) → λ (b : U8) → addc a b
    def csub8  : run Π (a : U8) → Π (b : U8) → Opt U8 := λ (a : U8) → λ (b : U8) → subc a b
    def cmul8  : run Π (a : U8) → Π (b : U8) → Opt U8 := λ (a : U8) → λ (b : U8) → mulc a b

    def cadd32 : run Π (a : U32) → Π (b : U32) → Opt U32 := λ (a : U32) → λ (b : U32) → addc a b
    def csub32 : run Π (a : U32) → Π (b : U32) → Opt U32 := λ (a : U32) → λ (b : U32) → subc a b
    def cmul32 : run Π (a : U32) → Π (b : U32) → Opt U32 := λ (a : U32) → λ (b : U32) → mulc a b

    def caddI  : run Π (a : I64) → Π (b : I64) → Opt I64 := λ (a : I64) → λ (b : I64) → addc a b
    def csubI  : run Π (a : I64) → Π (b : I64) → Opt I64 := λ (a : I64) → λ (b : I64) → subc a b
    def cmulI  : run Π (a : I64) → Π (b : I64) → Opt I64 := λ (a : I64) → λ (b : I64) → mulc a b

    def cadd64 : run Π (a : U64) → Π (b : U64) → Opt U64 := λ (a : U64) → λ (b : U64) → addc a b
    def csub64 : run Π (a : U64) → Π (b : U64) → Opt U64 := λ (a : U64) → λ (b : U64) → subc a b
    def cmul64 : run Π (a : U64) → Π (b : U64) → Opt U64 := λ (a : U64) → λ (b : U64) → mulc a b
    """

    {verilog, ir_funs} = compile_for_oracle!("casts_checked", src)

    assert_oracle(
      verilog,
      ir_funs,
      "u8ToI64",
      Enum.map([0, 1, 127, 128, 255], &[{:word, :u8, &1}])
    )

    assert_oracle(verilog, ir_funs, "viaToNat", Enum.map([0, 1, 128, 255], &[{:word, :u8, &1}]))

    assert_oracle(
      verilog,
      ir_funs,
      "u64ToU8",
      Enum.map([0, 255, 256, @i64_min, @u64_max], &[{:word, :u64, &1}])
    )

    assert_oracle(
      verilog,
      ir_funs,
      "i64ToU32",
      Enum.map([0, 1, @i64_min, @i64_max, @u64_max], &[{:word, :i64, &1}])
    )

    assert_oracle(
      verilog,
      ir_funs,
      "u64ToI64",
      Enum.map([0, @i64_min, @u64_max], &[{:word, :u64, &1}])
    )

    assert_oracle(
      verilog,
      ir_funs,
      "i64ToU64",
      Enum.map([0, @i64_min, @u64_max], &[{:word, :i64, &1}])
    )

    u8_pairs =
      for a <- [0, 1, 15, 16, 17, 200, 255],
          b <- [0, 1, 15, 16, 17, 55, 56, 255],
          do: [{:word, :u8, a}, {:word, :u8, b}]

    for name <- ~w(cadd8 csub8 cmul8), do: assert_oracle(verilog, ir_funs, name, u8_pairs)

    u32_pairs =
      for a <- [0, 1, 0xFFFF, 0x10000, 0xFFFFFFFF],
          b <- [0, 1, 0xFFFF, 0x10000, 0xFFFFFFFF],
          do: [{:word, :u32, a}, {:word, :u32, b}]

    for name <- ~w(cadd32 csub32 cmul32), do: assert_oracle(verilog, ir_funs, name, u32_pairs)

    i64_edge = [
      0,
      1,
      2,
      @u64_max,
      @u64_max - 1,
      @i64_min,
      @i64_min + 1,
      @i64_max,
      @i64_max - 1,
      0x4000000000000000,
      0xC000000000000000
    ]

    i64_pairs = for a <- i64_edge, b <- i64_edge, do: [{:word, :i64, a}, {:word, :i64, b}]
    for name <- ~w(caddI csubI cmulI), do: assert_oracle(verilog, ir_funs, name, i64_pairs)

    u64_edge = [0, 1, 2, @i64_min, @i64_max, @u64_max - 1, @u64_max]
    u64_pairs = for a <- u64_edge, b <- u64_edge, do: [{:word, :u64, a}, {:word, :u64, b}]

    # Overflow is wnone: max+1, 0-1, and max*2.
    assert {:ok, :none} =
             IR.Eval.call(ir_funs, "cadd64", [{:word, :u64, @u64_max}, {:word, :u64, 1}])

    assert {:ok, :none} =
             IR.Eval.call(ir_funs, "csub64", [{:word, :u64, 0}, {:word, :u64, 1}])

    assert {:ok, :none} =
             IR.Eval.call(ir_funs, "cmul64", [{:word, :u64, @u64_max}, {:word, :u64, 2}])

    for name <- ~w(cadd64 csub64 cmul64), do: assert_oracle(verilog, ir_funs, name, u64_pairs)
  end

  test "all-nullary data, Opt, pairs, records, unboxed data, erased proof fields, and calls agree bit for bit" do
    src = """
    data Solo : Type where
      only : Solo

    data Color : Type where
      red   : Color
      green : Color
      blue  : Color

    unboxed data Packet : Type where
      packet : Π (+ tag : U8) → Π (+ flag : WBool) → Π (+ val : U32) → Packet

    data Refined : Type where
      refined : Π (+ x : U8) → Π (- eq : {toU8 1 ≡ toU8 1 : U8}) → Refined

    data Box (A : Type) : Type where
      box : Π (v : A) → Box A

    -- Forward reference: caller appears before callee in the book.
    def doubleInc : run Π (x : U8) → U8 :=
      λ (x : U8) → inc8 (inc8 x)

    def inc8 : run Π (x : U8) → U8 :=
      λ (x : U8) → addi x (toU8 1)

    def zeroArg : run U8 := toU8 42

    def useZeroArg : run Π (x : U8) → U8 :=
      λ (x : U8) → addi x zeroArg

    def colorCode : run Π (c : Color) → U8 :=
      λ (c : Color) →
        match c motive (λ _ → U8)
          | red => toU8 10
          | green => toU8 20
          | blue => toU8 30

    def soloVal : run Π (s : Solo) → U8 :=
      λ (s : Solo) →
        match s motive (λ _ → U8)
          | only => toU8 7

    def optColor : run Π (b : WBool) → Π (c : Color) → Opt Color :=
      λ (b : WBool) → λ (c : Color) →
        match b motive (λ _ → Opt Color)
          | wtrue => wsome c
          | wfalse => wnone

    def matchOptColor : run Π (o : Opt Color) → U8 :=
      λ (o : Opt Color) →
        match o motive (λ _ → U8)
          | wsome c => colorCode c
          | wnone => toU8 99

    def optBool : run Π (o : Opt WBool) → U8 :=
      λ (o : Opt WBool) →
        match o motive (λ _ → U8)
          | wsome b =>
              (match b motive (λ _ → U8)
                | wtrue => toU8 2
                | wfalse => toU8 1)
          | wnone => toU8 0

    def optPair : run Π (o : Opt (U8 × WBool)) → U8 :=
      λ (o : Opt (U8 × WBool)) →
        match o motive (λ _ → U8)
          | wsome p =>
              let (x, b) = p in
              (match b motive (λ _ → U8)
                | wtrue => addi x (toU8 1)
                | wfalse => x)
          | wnone => toU8 0

    def readPacket : run Π (p : Packet) → U32 :=
      λ (p : Packet) →
        match p motive (λ _ → U32)
          | packet tag flag val =>
              (match flag motive (λ _ → U32)
                | wtrue => addi val (asU32 tag)
                | wfalse => subi val (asU32 tag))

    def mkPacket : run Π (tag : U8) → Π (flag : WBool) → Π (val : U32) → Packet :=
      λ (tag : U8) → λ (flag : WBool) → λ (val : U32) → packet tag flag val

    def unRefined : run Π (r : Refined) → U8 :=
      λ (r : Refined) →
        match r motive (λ _ → U8)
          | refined x _ => addi x (toU8 5)

    def unboxU32 : run Π (b : Box U32) → U32 :=
      λ (b : Box U32) →
        match b motive (λ _ → U32)
          | box v => addi v (toU32 1)

    def makeNoneHelper : run internal Π (b : WBool) → Π (x : U8) → Opt U8 :=
      λ (b : WBool) → λ (x : U8) →
        match b motive (λ _ → Opt U8)
          | wtrue => wsome x
          | wfalse => wnone

    def useInternalOpt : run Π (b : WBool) → Π (x : U8) → U8 :=
      λ (b : WBool) → λ (x : U8) →
        match (makeNoneHelper b x) motive (λ _ → U8)
          | wsome y => addi y (toU8 10)
          | wnone => toU8 0
    """

    {verilog, ir_funs} = compile_for_oracle!("data_types", src, closures: true, type_params: true)

    # Topological order: callee `inc8` is emitted before caller `doubleInc`.
    {inc_pos, _} = :binary.match(verilog, "module inc8 ")
    {dbl_pos, _} = :binary.match(verilog, "module doubleInc ")
    assert inc_pos < dbl_pos

    assert_oracle(verilog, ir_funs, "doubleInc", Enum.map([0, 1, 254, 255], &[{:word, :u8, &1}]))
    assert_oracle(verilog, ir_funs, "useZeroArg", Enum.map([0, 214, 255], &[{:word, :u8, &1}]))

    colors = [
      {:con, "Color", "red", []},
      {:con, "Color", "green", []},
      {:con, "Color", "blue", []}
    ]

    assert_oracle(verilog, ir_funs, "colorCode", Enum.map(colors, &[&1]))
    assert_oracle(verilog, ir_funs, "soloVal", [[{:con, "Solo", "only", []}]])

    opt_color_cases = for b <- [true, false], c <- colors, do: [b, c]
    assert_oracle(verilog, ir_funs, "optColor", opt_color_cases)

    assert_oracle(
      verilog,
      ir_funs,
      "matchOptColor",
      [[:none] | Enum.map(colors, &[{:some, &1}])]
    )

    assert_oracle(verilog, ir_funs, "optBool", [[:none], [{:some, false}], [{:some, true}]])

    assert_oracle(verilog, ir_funs, "optPair", [
      [:none],
      [{:some, {:pair, {:word, :u8, 0}, false}}],
      [{:some, {:pair, {:word, :u8, 255}, true}}],
      [{:some, {:pair, {:word, :u8, 42}, false}}]
    ])

    pkt_cases =
      for tag <- [0, 7, 255], flag <- [true, false], val <- [0, 100, 0xFFFFFFFF] do
        [{:con, "Packet", "packet", [{:word, :u8, tag}, flag, {:word, :u32, val}]}]
      end

    assert_oracle(verilog, ir_funs, "readPacket", pkt_cases)

    mk_cases =
      for tag <- [0, 255], flag <- [true, false], val <- [0, 0xDEADBEEF] do
        [{:word, :u8, tag}, flag, {:word, :u32, val}]
      end

    assert_oracle(verilog, ir_funs, "mkPacket", mk_cases)

    assert_oracle(
      verilog,
      ir_funs,
      "unRefined",
      Enum.map([0, 250, 255], &[{:con, "Refined", "refined", [{:word, :u8, &1}]}])
    )

    assert_oracle(
      verilog,
      ir_funs,
      "unboxU32",
      Enum.map([0, 41, 0xFFFFFFFF], &[{:con, "Box", "box", [{:word, :u32, &1}]}])
    )

    assert_oracle(
      verilog,
      ir_funs,
      "useInternalOpt",
      for(b <- [true, false], x <- [0, 5, 250], do: [b, {:word, :u8, x}])
    )
  end

  test "static vector folds (custom, erased-len, zero-len, muxed, and std:gpu) agree bit for bit" do
    {alu_v, alu_ir} =
      compile_file_for_oracle!("examples/verilog_alu.muro", closures: true, type_params: true)

    alu_ops =
      for ctor <- ~w(opAdd opSub opAnd opXor opShl opShr), do: {:con, "AluOp", ctor, []}

    alu_cases =
      for op <- alu_ops,
          a <- [0, 1, 0x80000000, 0xFFFFFFFF],
          b <- [0, 1, 31, 32, 40, 0xFFFFFFFF],
          do: [op, {:word, :u32, a}, {:word, :u32, b}]

    assert_oracle(alu_v, alu_ir, "alu32", alu_cases)
    assert_oracle(alu_v, alu_ir, "aluTagged", Enum.take(alu_cases, 24))

    assert_oracle(
      alu_v,
      alu_ir,
      "signedShift",
      for(
        x <- [0, 1, @i64_min, @i64_max, @u64_max],
        a <- [0, 1, 63, 64, 65, 255],
        do: [{:word, :i64, x}, {:word, :u8, a}]
      )
    )

    assert_oracle(
      alu_v,
      alu_ir,
      "sum4",
      [
        [vec_ir([0, 0, 0, 0], :u32)],
        [vec_ir([10, 20, 30, 40], :u32)],
        [vec_ir([0xFFFFFFFF, 1, 0xFFFFFFFF, 2], :u32)]
      ]
    )

    gpu_v = render_file!("test/fixtures/verilog/gpu_fold.muro")

    {:ok, gpu_ex} =
      Muro.emit_file("test/fixtures/verilog/gpu_fold.muro", Muro.EmitVerilogTest.GpuFoldOracle)

    Code.eval_string(gpu_ex)

    assert_elixir_oracle(
      gpu_v,
      Muro.EmitVerilogTest.GpuFoldOracle,
      :sum4,
      [
        [vec_ex([0, 0, 0, 0])],
        [vec_ex([1, 2, 3, 4])],
        [vec_ex([0xFFFFFFFF, 2, 3, 4])]
      ],
      [{:vec, :u32}],
      :u32
    )

    assert_elixir_oracle(
      gpu_v,
      Muro.EmitVerilogTest.GpuFoldOracle,
      :scale4,
      [
        [3, vec_ex([1, 2, 0x80000000, 0xFFFFFFFF])]
      ],
      [:u32, {:vec, :u32}],
      {:vec, :u32}
    )

    assert_elixir_oracle(
      gpu_v,
      Muro.EmitVerilogTest.GpuFoldOracle,
      :dot4,
      [
        [vec_ex([1, 2, 3, 4]), vec_ex([10, 20, 30, 40])],
        [vec_ex([0xFFFFFFFF, 2, 0, 1]), vec_ex([2, 0xFFFFFFFF, 99, 5])]
      ],
      [{:vec, :u32}, {:vec, :u32}],
      :u32
    )

    assert_elixir_oracle(
      gpu_v,
      Muro.EmitVerilogTest.GpuFoldOracle,
      :scan4,
      [
        [vec_ex([1, 2, 3, 4])],
        [vec_ex([200, 100, 50, 255])]
      ],
      [{:vec, :u8}],
      {:vec, :u8}
    )

    # Erased-length Vec, zero-length Vec, and muxing two static vectors before folding.
    erased_vec_src = """
    data EVec (A : Type) : Nat → Type where
      enil  : EVec A 0
      econs : Π (- n : Nat) → A → EVec A n → EVec A (suc n)

    def foldAcc : run internal Π (- n : Nat) → Π (acc : U8) → Π (xs : EVec U8 n) → U8 :=
      λ (- n : Nat) → λ (acc : U8) → λ (xs : EVec U8 n) →
        match xs motive (λ (k : Nat) → λ (_ : EVec U8 k) → U8)
          | enil => acc
          | econs m x xs1 => foldAcc m (xori acc x) xs1

    def xorEmpty : run Π (xs : EVec U8 0) → U8 :=
      λ (xs : EVec U8 0) → foldAcc 0 (toU8 9) xs

    def condXor3 : run Π (b : WBool) → Π (xs : EVec U8 3) → Π (ys : EVec U8 3) → U8 :=
      λ (b : WBool) → λ (xs : EVec U8 3) → λ (ys : EVec U8 3) →
        foldAcc 3 (toU8 0)
          (match b motive (λ _ → EVec U8 3)
            | wtrue => xs
            | wfalse => ys)
    """

    {ev_v, ev_ir} =
      compile_for_oracle!("erased_vec", erased_vec_src, closures: true, type_params: true)

    assert_oracle(ev_v, ev_ir, "xorEmpty", [[{:con, "EVec", "enil", []}]])

    evec = fn xs ->
      xs
      |> Enum.reverse()
      |> Enum.reduce({:con, "EVec", "enil", []}, fn x, tail ->
        {:con, "EVec", "econs", [{:word, :u8, x}, tail]}
      end)
    end

    assert_oracle(ev_v, ev_ir, "condXor3", [
      [true, evec.([0x12, 0x34, 0x56]), evec.([0xAA, 0xBB, 0xCC])],
      [false, evec.([0x12, 0x34, 0x56]), evec.([0xAA, 0xBB, 0xCC])]
    ])
  end

  test "Verilog keywords and hyphenated identifiers are escaped without collision" do
    src = """
    def module : run Π (wire : U8) → Π (muro_out : U8) → U8 :=
      λ (wire : U8) → λ (muro_out : U8) → addi wire muro_out

    def add-one : run Π (reg : U8) → U8 :=
      λ (reg : U8) → module reg (toU8 1)
    """

    {verilog, ir_funs} = compile_for_oracle!("keywords", src)
    assert verilog =~ "module module_k ("
    assert verilog =~ "input  wire [7:0] wire_k,"
    assert verilog =~ "input  wire [7:0] murozuout,"
    assert verilog =~ "module add_one ("
    assert verilog =~ "input  wire [7:0] reg_k,"

    assert_oracle(verilog, ir_funs, "module", [[{:word, :u8, 5}, {:word, :u8, 252}]], "module_k")

    assert_oracle(
      verilog,
      ir_funs,
      "add-one",
      [[{:word, :u8, 255}], [{:word, :u8, 10}]],
      "add_one"
    )
  end

  test "single-constructor data with only erased or zero-grade fields emits a 1-bit tag instead of 0-width ports" do
    erased_src = """
    data ProofTag : Type where
      mkProofTag : Π (- eq : {toU8 1 ≡ toU8 1 : U8}) → ProofTag

    def makeProofTag : run ProofTag := mkProofTag refl

    def readProofTag : run Π (t : ProofTag) → U8 :=
      λ (t : ProofTag) →
        match t motive (λ _ → U8)
          | mkProofTag _ => toU8 42
    """

    verilog = render_src!("erased_only_tag", erased_src)
    refute verilog =~ "[-1:0]"
    refute verilog =~ "{}"
    assert verilog =~ "output wire muro_out"
    assert verilog =~ "input  wire t,"

    netlist = VerilogSim.parse!(verilog)
    assert VerilogSim.eval_module!(netlist, "makeProofTag", %{}) == 0
    assert VerilogSim.eval_module!(netlist, "readProofTag", %{"t" => 0}) == 42

    # Direct Verilog.render/3 call on an un-erased (0, 0) graded book must also
    # treat the constructor as a 1-bit tag rather than emitting 0-width ports.
    graded_src = """
    data ZeroTag : Type where
      mkZeroTag : Π (x : (0, 0) U8) → ZeroTag

    def makeTag : run ZeroTag := mkZeroTag (toU8 7)

    def readTag : run Π (t : ZeroTag) → U8 :=
      λ (t : ZeroTag) →
        match t motive (λ _ → U8)
          | mkZeroTag _ => toU8 42
    """

    dir = tmp_dir()
    path = Path.join(dir, "zero_grade_tag.muro")
    File.write!(path, graded_src)
    assert {:ok, book} = Load.file(path, [])
    assert {:ok, graded_v} = Verilog.render(Prelude.for_emit(book), "zero_grade_tag", entry: path)
    refute graded_v =~ "[-1:0]"
    refute graded_v =~ "{}"
    assert graded_v =~ "output wire muro_out"
    assert graded_v =~ "input  wire t,"

    gnet = VerilogSim.parse!(graded_v)
    assert VerilogSim.eval_module!(gnet, "makeTag", %{}) == 0
    assert VerilogSim.eval_module!(gnet, "readTag", %{"t" => 0}) == 42
  end

  test "multi-constructor, interval-graded zero-grade enums and mixed zero-grade records emit valid layouts on un-erased books" do
    src = """
    data MultiZero : Type where
      mzA : Π (s : (0, 0) String) → MultiZero
      mzB : Π (n : ([0, 0], 0) Nat) → MultiZero
      mzC : MultiZero

    data MixedRec : Type where
      mkMixed : Π (s : (0, 0) String) → Π (x : U8) → Π (n : ([0, 0], 0) Nat) → Π (y : U32) → MixedRec

    def mkA : run MultiZero := mzA "erased"
    def mkB : run MultiZero := mzB 3
    def mkC : run MultiZero := mzC

    def readMulti : run Π (m : MultiZero) → U8 :=
      λ (m : MultiZero) →
        match m motive (λ _ → U8)
          | mzA _ => toU8 11
          | mzB _ => toU8 22
          | mzC => toU8 33

    def buildMixed : run Π (x : U8) → Π (y : U32) → MixedRec :=
      λ (x : U8) → λ (y : U32) → mkMixed "ghost" x 9 y

    def readMixed : run Π (r : MixedRec) → U32 :=
      λ (r : MixedRec) →
        match r motive (λ _ → U32)
          | mkMixed _ x _ y => addi (asU32 x) y
    """

    dir = tmp_dir()
    path = Path.join(dir, "zero_grade_variants.muro")
    File.write!(path, src)
    assert {:ok, book} = Load.file(path, [])
    assert {:ok, v} = Verilog.render(Prelude.for_emit(book), "zero_grade_variants", entry: path)
    refute v =~ "[-1:0]"
    refute v =~ "{}"
    assert v =~ "output wire [1:0] muro_out"
    assert v =~ "output wire [39:0] muro_out"

    net = VerilogSim.parse!(v)
    assert VerilogSim.eval_module!(net, "mkA", %{}) == 0
    assert VerilogSim.eval_module!(net, "mkB", %{}) == 1
    assert VerilogSim.eval_module!(net, "mkC", %{}) == 2
    assert VerilogSim.eval_module!(net, "readMulti", %{"m" => 0}) == 11
    assert VerilogSim.eval_module!(net, "readMulti", %{"m" => 1}) == 22
    assert VerilogSim.eval_module!(net, "readMulti", %{"m" => 2}) == 33

    assert VerilogSim.eval_module!(net, "buildMixed", %{"x" => 0xAB, "y" => 0x12345678}) ==
             0xAB12345678

    assert VerilogSim.eval_module!(net, "readMixed", %{"r" => 0x0500000010}) == 0x15
  end

  # ---------------------------------------------------------------------
  # Regression tests for Bugs 1-4 and topo_order cycles
  # ---------------------------------------------------------------------

  test "polymorphic helpers, partial applications, closures, constructors, and Opt vectors resolve callee telescopes without caller shadowing" do
    src = """
    data OptBox (A : Type) : Type where
      optBox : Π (v : Opt A) → OptBox A

    data Vec (A : Type) : Nat → Type where
      vnil  : Vec A 0
      vcons : Π (n : Nat) → A → Vec A n → Vec A (suc n)

    -- Deliberately different binder names in type (A, o) vs body (B, x).
    def idOpt : run internal Π (- A : Type) → Π (o : Opt A) → Opt A :=
      λ (- B : Type) → λ (x : Opt B) → x

    def unboxOpt : run internal Π (- A : Type) → Π (b : OptBox A) → Opt A :=
      λ (- A : Type) → λ (b : OptBox A) →
        match b motive (λ _ → Opt A)
          | optBox v => v

    def applyOpt32 : run internal Π (f : Opt U32 → Opt U32) → Opt U32 :=
      λ (f : Opt U32 → Opt U32) → f wnone

    def applyPolyOpt : run internal Π (f : Π (- A : Type) → Opt A → Opt A) → Opt U32 :=
      λ (f : Π (- A : Type) → Opt A → Opt A) → f U32 wnone

    def outerDirect : run internal Π (- A : Type) → Π (x : A) → (U8 × Opt U32) :=
      λ (- A : Type) → λ (_ : A) → (toU8 1, idOpt U32 wnone)

    def outerPartial : run internal Π (- A : Type) → Π (x : A) → (U8 × Opt U32) :=
      λ (- A : Type) → λ (_ : A) → (toU8 1, applyOpt32 (idOpt U32))

    def outerZeroPartial : run internal Π (- A : Type) → Π (x : A) → (U8 × Opt U32) :=
      λ (- A : Type) → λ (_ : A) → (toU8 1, applyPolyOpt idOpt)

    def outerClosure : run internal Π (- A : Type) → Π (x : A) → (U8 × Opt U32) :=
      λ (- A : Type) → λ (_ : A) →
        (toU8 1, applyPolyOpt (λ (- A : Type) → λ (o : Opt A) → o))

    def outerBox : run internal Π (- A : Type) → Π (x : A) → (U8 × Opt U32) :=
      λ (- A : Type) → λ (_ : A) → (toU8 1, unboxOpt U32 (optBox wnone))

    def outerBoxPair : run internal Π (- A : Type) → Π (x : A) → (U8 × OptBox U32) :=
      λ (- A : Type) → λ (_ : A) → (toU8 1, optBox wnone)

    def outerOptVec : run internal Π (- A : Type) → Π (x : A) → Vec (Opt U32) 2 :=
      λ (- A : Type) → λ (_ : A) →
        vcons 1 (idOpt U32 wnone) (vcons 0 (idOpt U32 wnone) vnil)

    def testUnshadowed : run Opt U32 := idOpt U32 wnone
    def testDirect : run (U8 × Opt U32) := outerDirect U8 (toU8 7)
    def testPartial : run (U8 × Opt U32) := outerPartial U8 (toU8 7)
    def testZeroPartial : run (U8 × Opt U32) := outerZeroPartial U8 (toU8 7)
    def testClosure : run (U8 × Opt U32) := outerClosure U8 (toU8 7)
    def testBox : run (U8 × Opt U32) := outerBox U8 (toU8 7)
    def testBoxPair : run (U8 × OptBox U32) := outerBoxPair U8 (toU8 7)
    def testOptVec : run Vec (Opt U32) 2 := outerOptVec U8 (toU8 7)

    def betaShadow : run Π (x : U8) → U8 :=
      λ (x : U8) →
        ((λ (x : U8) → λ (y : U8) → addi x y) (toU8 1) x)
    """

    dir = tmp_dir()
    path = Path.join(dir, "poly_shadow.muro")
    File.write!(path, src)
    verilog = render_file!(path)

    mod = Muro.EmitVerilogTest.PolyShadowOracle
    {:ok, ex_src} = Muro.emit_file(path, mod)
    Code.eval_string(ex_src)

    net = VerilogSim.parse!(verilog)

    assert VerilogSim.eval_module!(net, "testUnshadowed", %{}) == 0
    assert apply(mod, :testUnshadowed, []) == :none
    assert module_text!(verilog, "testUnshadowed") =~ "33'h000000000"

    for m <- ~w(testDirect testPartial testZeroPartial testClosure testBox testBoxPair) do
      got = VerilogSim.eval_module!(net, m, %{})
      assert got == 0x200000000, "#{m}: expected 0x200000000, got 0x#{Integer.to_string(got, 16)}"
      refute module_text!(verilog, m) =~ "9'h000"
      assert module_text!(verilog, m) =~ "33'h000000000"
    end

    assert apply(mod, :testDirect, []) == {1, :none}
    assert apply(mod, :testPartial, []) == {1, :none}
    assert apply(mod, :testZeroPartial, []) == {1, :none}
    assert apply(mod, :testClosure, []) == {1, :none}
    assert apply(mod, :testBox, []) == {1, :none}
    assert apply(mod, :testBoxPair, []) == {1, {:optBox, :none}}

    assert VerilogSim.eval_module!(net, "testOptVec", %{}) == 0
    assert module_text!(verilog, "testOptVec") =~ "output wire [65:0] muro_out"
    assert module_text!(verilog, "testOptVec") =~ "{33'h000000000, 33'h000000000}"
    refute module_text!(verilog, "testOptVec") =~ "9'h000"

    for x <- [0, 1, 41, 255] do
      assert VerilogSim.eval_module!(net, "betaShadow", %{"x" => x}) ==
               apply(mod, :betaShadow, [x])
    end
  end

  test "non-uniform Nat-indexed data types are refused instead of truncated as Vec" do
    alt_vec = """
    data AltVec (A : Type) (B : Type) : Nat → Type where
      anil  : AltVec A B 0
      acons : Π (n : Nat) → A → AltVec B A n → AltVec A B (suc n)

    def buildAlt : run Π (x : U8) → Π (y : U32) → AltVec U8 U32 2 :=
      λ (x : U8) → λ (y : U32) → acons 1 x (acons 0 y anil)
    """

    assert {:error, msg} = render_src("alt_vec", alt_vec)
    assert msg =~ "verilog:scope: run buildAlt:"
    assert msg =~ "indexed"

    bad_vec = """
    data BadVec (A : Type) : Nat → Type where
      bnil  : BadVec A 0
      bcons : Π (n : Nat) → A → BadVec U8 n → BadVec A (suc n)

    def buildBad : run Π (x : U32) → Π (y : U8) → BadVec U32 2 :=
      λ (x : U32) → λ (y : U8) → bcons 1 x (bcons 0 y bnil)
    """

    assert {:error, msg} = render_src("bad_vec", bad_vec)
    assert msg =~ "verilog:scope: run buildBad:"
    assert msg =~ "indexed"

    bad_nil = """
    data BadNil (A : Type) : Nat → Type where
      bnil  : BadNil U8 0
      bcons : Π (n : Nat) → A → BadNil A n → BadNil A (suc n)

    def buildBadNil : run Π (x : U8) → BadNil U8 1 :=
      λ (x : U8) → bcons 0 x bnil
    """

    assert {:error, msg} = render_src("bad_nil", bad_nil)
    assert msg =~ "verilog:scope: run buildBadNil:"
    assert msg =~ "indexed"

    dep_elem = """
    data Vec (A : Type) : Nat → Type where
      vnil  : Vec A 0
      vcons : Π (n : Nat) → A → Vec A n → Vec A (suc n)

    data DepElem : Nat → Type where
      dnil  : DepElem 0
      dcons : Π (n : Nat) → Vec U8 n → DepElem n → DepElem (suc n)

    def buildDep : run Π (x : U8) → DepElem 2 :=
      λ (x : U8) → dcons 1 (vcons 0 x vnil) (dcons 0 vnil dnil)
    """

    assert {:error, msg} = render_src("dep_elem", dep_elem)
    assert msg =~ "verilog:scope: run buildDep:"
    assert msg =~ "indexed"
  end

  test "static vector lengths evaluate user and stdlib Nat definitions rather than hardcoded builtins" do
    user_minus_src = """
    data Vec (A : Type) : Nat → Type where
      vnil  : Vec A 0
      vcons : Π (n : Nat) → A → Vec A n → Vec A (suc n)

    def minus : run internal Π (a : Nat) → Π (b : Nat) → Nat :=
      λ (a : Nat) → λ (b : Nat) → suc a

    def buildTwo : run Π (x : U8) → Π (y : U8) → Vec U8 (minus 1 1) :=
      λ (x : U8) → λ (y : U8) → vcons 1 x (vcons 0 y vnil)
    """

    dir = tmp_dir()
    p1 = Path.join(dir, "user_minus.muro")
    File.write!(p1, user_minus_src)
    v1 = render_file!(p1)
    assert module_text!(v1, "buildTwo") =~ "output wire [15:0] muro_out"
    {:ok, ex1} = Muro.emit_file(p1, Muro.EmitVerilogTest.UserMinusOracle)
    Code.eval_string(ex1)

    assert_elixir_oracle(
      v1,
      Muro.EmitVerilogTest.UserMinusOracle,
      :buildTwo,
      [[0xAB, 0xCD]],
      [:u8, :u8],
      {:vec, :u8}
    )

    redef_plus_src = """
    data Vec (A : Type) : Nat → Type where
      vnil  : Vec A 0
      vcons : Π (n : Nat) → A → Vec A n → Vec A (suc n)

    def plus : run internal Π (a : Nat) → Π (b : Nat) → Nat :=
      λ (a : Nat) → λ (b : Nat) → a

    def buildOne : run Π (x : U8) → Vec U8 (plus 1 2) :=
      λ (x : U8) → vcons 0 x vnil

    def readOne : run Π (xs : Vec U8 (plus 1 2)) → U8 :=
      λ (xs : Vec U8 (plus 1 2)) →
        match xs motive (λ (k : Nat) → λ (_ : Vec U8 k) → U8)
          | vnil => toU8 0
          | vcons _ h _ => h

    def roundTrip : run Π (x : U8) → U8 :=
      λ (x : U8) → readOne (buildOne x)

    def shiftByPlus : run Π (x : U8) → U8 :=
      λ (x : U8) → shli x (plus 1 2)
    """

    p2 = Path.join(dir, "redef_plus.muro")
    File.write!(p2, redef_plus_src)
    v2 = render_file!(p2)
    assert module_text!(v2, "buildOne") =~ "output wire [7:0] muro_out"
    {:ok, ex2} = Muro.emit_file(p2, Muro.EmitVerilogTest.RedefPlusOracle)
    Code.eval_string(ex2)

    assert_elixir_oracle(
      v2,
      Muro.EmitVerilogTest.RedefPlusOracle,
      :roundTrip,
      [[0xAB], [0x01]],
      [:u8],
      :u8
    )

    assert_elixir_oracle(
      v2,
      Muro.EmitVerilogTest.RedefPlusOracle,
      :shiftByPlus,
      [[0x11], [0x80]],
      [:u8],
      :u8
    )

    redef_pred_times_src = """
    data Vec (A : Type) : Nat → Type where
      vnil  : Vec A 0
      vcons : Π (n : Nat) → A → Vec A n → Vec A (suc n)

    def pred : run internal Π (n : Nat) → Nat :=
      λ (n : Nat) → suc n

    def times : run internal Π (a : Nat) → Π (b : Nat) → Nat :=
      λ (a : Nat) → λ (b : Nat) → suc (suc 0)

    def viaPred : run Π (x : U8) → Π (y : U8) → Vec U8 (pred 1) :=
      λ (x : U8) → λ (y : U8) → vcons 1 x (vcons 0 y vnil)

    def viaTimes : run Π (x : U8) → Π (y : U8) → Vec U8 (times 3 3) :=
      λ (x : U8) → λ (y : U8) → vcons 1 x (vcons 0 y vnil)
    """

    p3 = Path.join(dir, "redef_pred_times.muro")
    File.write!(p3, redef_pred_times_src)
    v3 = render_file!(p3)
    assert module_text!(v3, "viaPred") =~ "output wire [15:0] muro_out"
    assert module_text!(v3, "viaTimes") =~ "output wire [15:0] muro_out"
    net3 = VerilogSim.parse!(v3)
    assert VerilogSim.eval_module!(net3, "viaPred", %{"x" => 0x12, "y" => 0x34}) == 0x1234
    assert VerilogSim.eval_module!(net3, "viaTimes", %{"x" => 0x56, "y" => 0x78}) == 0x5678

    stdlib_nat_src = """
    import "std:word.muro"

    data Vec (A : Type) : Nat → Type where
      vnil  : Vec A 0
      vcons : Π (n : Nat) → A → Vec A n → Vec A (suc n)

    def preludePlus : run Π (a : U8) → Π (b : U8) → Π (c : U8) → Vec U8 (plus 1 2) :=
      λ (a : U8) → λ (b : U8) → λ (c : U8) → vcons 2 a (vcons 1 b (vcons 0 c vnil))

    def stdMinus : run Π (a : U8) → Π (b : U8) → Vec U8 (minus 5 3) :=
      λ (a : U8) → λ (b : U8) → vcons 1 a (vcons 0 b vnil)

    def stdTimes : run Π (a : U8) → Π (b : U8) → Vec U8 (times 1 2) :=
      λ (a : U8) → λ (b : U8) → vcons 1 a (vcons 0 b vnil)
    """

    p4 = Path.join(dir, "stdlib_nat.muro")
    File.write!(p4, stdlib_nat_src)
    v4 = render_file!(p4)
    assert module_text!(v4, "preludePlus") =~ "output wire [23:0] muro_out"
    assert module_text!(v4, "stdMinus") =~ "output wire [15:0] muro_out"
    assert module_text!(v4, "stdTimes") =~ "output wire [15:0] muro_out"
    net4 = VerilogSim.parse!(v4)

    assert VerilogSim.eval_module!(net4, "preludePlus", %{"a" => 1, "b" => 2, "c" => 3}) ==
             0x010203

    assert VerilogSim.eval_module!(net4, "stdMinus", %{"a" => 0xAA, "b" => 0xBB}) == 0xAABB
    assert VerilogSim.eval_module!(net4, "stdTimes", %{"a" => 0xCC, "b" => 0xDD}) == 0xCCDD
  end

  test "indexed non-Vec data types (all-erased and single-constructor) are refused" do
    is_zero_src = """
    data IsZero : Nat → Type where
      iz  : IsZero 0
      inz : Π (- n : Nat) → IsZero (suc n)

    def useIsZero : run Π (p : IsZero 0) → U8 :=
      λ (p : IsZero 0) →
        match p motive (λ (k : Nat) → λ (_ : IsZero k) → U8)
          | iz => toU8 1
          | inz _ => toU32 999
    """

    assert {:error, msg} = render_src("is_zero", is_zero_src)
    assert msg =~ "verilog:scope: run useIsZero:"
    assert msg =~ "indexed"

    only_zero_src = """
    data OnlyZero : Nat → Type where
      oz : Π (x : U8) → OnlyZero 0

    def absurd : run Π (p : OnlyZero 1) → U8 :=
      λ (p : OnlyZero 1) →
        match p motive (λ (k : Nat) → λ (_ : OnlyZero k) → U8)
          | oz _ => toU32 999
    """

    assert {:error, msg} = render_src("only_zero", only_zero_src)
    assert msg =~ "verilog:scope: run absurd:"
    assert msg =~ "indexed"

    only_zero_ret_src = """
    data OnlyZero : Nat → Type where
      oz : Π (x : U8) → OnlyZero 0

    def mkOz : run Π (x : U8) → OnlyZero 0 :=
      λ (x : U8) → oz x
    """

    assert {:error, msg} = render_src("only_zero_ret", only_zero_ret_src)
    assert msg =~ "verilog:scope: run mkOz:"
    assert msg =~ "indexed"

    only_zero_mux_src = """
    data OnlyZero : Nat → Type where
      oz : Π (x : U8) → OnlyZero 0

    def pickOz : run Π (b : WBool) → Π (x : U8) → Π (y : U8) → U8 :=
      λ (b : WBool) → λ (x : U8) → λ (y : U8) →
        match (match b motive (λ _ → OnlyZero 0) | wtrue => oz x | wfalse => oz y)
          motive (λ (k : Nat) → λ (_ : OnlyZero k) → U8)
          | oz v => v
    """

    assert {:error, msg} = render_src("only_zero_mux", only_zero_mux_src)
    assert msg =~ "verilog:scope: run pickOz:"

    # Compile-time match on a closed indexed constructor skips clashing arms cleanly.
    compile_time_iz_src = """
    data IsZero : Nat → Type where
      iz  : IsZero 0
      inz : Π (- n : Nat) → IsZero (suc n)

    def mkIz : run internal IsZero 0 := iz

    def okIz : run Π (x : U8) → U8 :=
      λ (x : U8) →
        match mkIz motive (λ (k : Nat) → λ (_ : IsZero k) → U8)
          | iz => x
          | inz _ => toU32 999
    """

    v = render_src!("compile_time_iz", compile_time_iz_src)
    refute v =~ "32'h000003e7"
    net = VerilogSim.parse!(v)
    assert VerilogSim.eval_module!(net, "okIz", %{"x" => 42}) == 42
  end

  test "mutually recursive exported modules are refused by topo_order cycle detection" do
    src = """
    def ping : run Π (x : U8) → U8 := λ (x : U8) → pong x
    def pong : run Π (x : U8) → U8 := λ (x : U8) → ping x
    """

    assert {:ok, book} = Muro.Parser.parse(src)

    assert {:error, "verilog:scope: run ping: unbounded or data-dependent recursion in ping"} =
             Verilog.render(book, "cycle")

    expected_explain =
      Enum.join(
        [
          "verilog:scope: run ping: unbounded or data-dependent recursion in ping",
          "verilog:scope: run pong: unbounded or data-dependent recursion in pong"
        ],
        "\n"
      )

    assert {:error, ^expected_explain} = Verilog.render(book, "cycle", explain: true)
  end

  # ---------------------------------------------------------------------
  # Regression tests for review findings 1-6 and nit 1
  # ---------------------------------------------------------------------

  test "higher-kinded type parameters do not leak global definitions and preserve I64 signedness" do
    src = """
    data Box (A : Type) : Type where
      mkBox : Π (x : A) → Box A

    def F : spec Π (A : Type) → Type := λ (A : Type) → U64
    def G : spec Π (A : Type) → Type := λ (A : Type) → I64
    def Const : spec Π (A : Type) → Π (B : Type) → Type := λ (A : Type) → λ (B : Type) → A
    def ApplyHK : spec Π (H : Type → Type) → Type := λ (H : Type → Type) → U64

    def pickF : run internal Π (- F : Type → Type) → Π (b : WBool) → Π (x : F U8) → Π (y : F U8) → F U8 :=
      λ (- F : Type → Type) → λ (b : WBool) → λ (x : F U8) → λ (y : F U8) →
        match b motive (λ _ → F U8)
          | wtrue => x
          | wfalse => y

    def pickRenamed : run internal Π (- H : Type → Type) → Π (b : WBool) → Π (x : H U8) → Π (y : H U8) → H U8 :=
      λ (- H : Type → Type) → λ (b : WBool) → λ (x : H U8) → λ (y : H U8) →
        match b motive (λ _ → H U8)
          | wtrue => x
          | wfalse => y

    def pickOrder3 : run internal Π (- ApplyHK : (Type → Type) → Type) → Π (b : WBool) → Π (x : ApplyHK F) → Π (y : ApplyHK F) → ApplyHK F :=
      λ (- ApplyHK : (Type → Type) → Type) → λ (b : WBool) → λ (x : ApplyHK F) → λ (y : ApplyHK F) →
        match b motive (λ _ → ApplyHK F)
          | wtrue => x
          | wfalse => y

    def wrapBoxF : run internal Π (- F : Type → Type) → Π (b : WBool) → Π (x : F U8) → Π (y : F U8) → Box (F U8) :=
      λ (- F : Type → Type) → λ (b : WBool) → λ (x : F U8) → λ (y : F U8) →
        pickF (λ (A : Type) → Box (F A)) b (mkBox x) (mkBox y)

    def applyPick : run internal Π (f : WBool → I64 → I64 → I64) → Π (b : WBool) → Π (x : I64) → Π (y : I64) → I64 :=
      λ (f : WBool → I64 → I64 → I64) → λ (b : WBool) → λ (x : I64) → λ (y : I64) → f b x y

    def applyPolyPick : run internal Π (f : Π (- F : Type → Type) → WBool → F U8 → F U8 → F U8) → Π (b : WBool) → Π (x : I64) → Π (y : I64) → I64 :=
      λ (f : Π (- F : Type → Type) → WBool → F U8 → F U8 → F U8) → λ (b : WBool) → λ (x : I64) → λ (y : I64) → f G b x y

    def badShift : run Π (b : WBool) → Π (x : I64) → Π (y : I64) → I64 :=
      λ (b : WBool) → λ (x : I64) → λ (y : I64) → shri (pickF G b x y) 1

    def badLt : run Π (+ b : WBool) → Π (+ x : I64) → Π (+ y : I64) → WBool :=
      λ (+ b : WBool) → λ (+ x : I64) → λ (+ y : I64) → lti (pickF G b x y) (pickF G b y x)

    def viaLamArg : run Π (b : WBool) → Π (x : I64) → Π (y : I64) → I64 :=
      λ (b : WBool) → λ (x : I64) → λ (y : I64) → shri (pickRenamed (λ (_ : Type) → I64) b x y) 1

    def viaPartialType : run Π (b : WBool) → Π (x : I64) → Π (y : I64) → I64 :=
      λ (b : WBool) → λ (x : I64) → λ (y : I64) → shri (pickF (Const I64) b x y) 1

    def viaPartialDef : run Π (b : WBool) → Π (x : I64) → Π (y : I64) → I64 :=
      λ (b : WBool) → λ (x : I64) → λ (y : I64) → shri (applyPick (pickF G) b x y) 1

    def viaZeroPartial : run Π (b : WBool) → Π (x : I64) → Π (y : I64) → I64 :=
      λ (b : WBool) → λ (x : I64) → λ (y : I64) → shri (applyPolyPick pickF b x y) 1

    def viaNestedLam : run Π (b : WBool) → Π (x : I64) → Π (y : I64) → I64 :=
      λ (b : WBool) → λ (x : I64) → λ (y : I64) →
        match (wrapBoxF G b x y) motive (λ _ → I64)
          | mkBox v => shri v 1

    def viaOrder3 : run Π (b : WBool) → Π (x : I64) → Π (y : I64) → I64 :=
      λ (b : WBool) → λ (x : I64) → λ (y : I64) → shri (pickOrder3 (λ (_ : Type → Type) → I64) b x y) 1

    def viaDataCtor : run Π (b : WBool) → Π (x : I64) → Π (y : I64) → I64 :=
      λ (b : WBool) → λ (x : I64) → λ (y : I64) →
        match (pickF (λ (_ : Type) → Box I64) b (mkBox x) (mkBox y)) motive (λ _ → I64)
          | mkBox v => shri v 1

    def shift-proof : evidence {badShift wtrue (toI64 18446744073709551615) (toI64 0) ≡ toI64 18446744073709551615 : I64} := refl
    def shift-proof-min : evidence {badShift wfalse (toI64 0) (toI64 9223372036854775808) ≡ toI64 13835058055282163712 : I64} := refl
    def lt-proof-true : evidence {badLt wtrue (toI64 18446744073709551615) (toI64 0) ≡ wtrue : WBool} := refl
    def lt-proof-false : evidence {badLt wfalse (toI64 18446744073709551615) (toI64 0) ≡ wfalse : WBool} := refl
    def lam-proof : evidence {viaLamArg wtrue (toI64 18446744073709551615) (toI64 0) ≡ toI64 18446744073709551615 : I64} := refl
    def partial-ty-proof : evidence {viaPartialType wtrue (toI64 18446744073709551615) (toI64 0) ≡ toI64 18446744073709551615 : I64} := refl
    def partial-def-proof : evidence {viaPartialDef wtrue (toI64 18446744073709551615) (toI64 0) ≡ toI64 18446744073709551615 : I64} := refl
    def zero-partial-proof : evidence {viaZeroPartial wtrue (toI64 18446744073709551615) (toI64 0) ≡ toI64 18446744073709551615 : I64} := refl
    def nested-lam-proof : evidence {viaNestedLam wtrue (toI64 18446744073709551615) (toI64 0) ≡ toI64 18446744073709551615 : I64} := refl
    def order3-proof : evidence {viaOrder3 wtrue (toI64 18446744073709551615) (toI64 0) ≡ toI64 18446744073709551615 : I64} := refl
    def data-ctor-proof : evidence {viaDataCtor wtrue (toI64 18446744073709551615) (toI64 0) ≡ toI64 18446744073709551615 : I64} := refl
    """

    dir = tmp_dir()
    path = Path.join(dir, "hk_shadow.muro")
    File.write!(path, src)
    verilog = render_file!(path)
    net = VerilogSim.parse!(verilog)

    # Signed right shift must replicate sign bit [63], never zero-fill with 1'b0.
    refute module_text!(verilog, "badShift") =~ "{1'b0,"
    assert module_text!(verilog, "badLt") =~ "$signed("

    for fun <-
          ~w(badShift viaLamArg viaPartialType viaPartialDef viaZeroPartial viaNestedLam viaOrder3 viaDataCtor) do
      for {b, bv} <- [{true, 1}, {false, 0}],
          {x, y} <- [{@u64_max, 0}, {@i64_min, 1}, {0, @u64_max}, {@i64_max, @i64_min}] do
        got = VerilogSim.eval_module!(net, fun, %{"b" => bv, "x" => x, "y" => y})
        chosen = if b, do: x, else: y
        exp = Muro.Word.shr(:i64, chosen, 1)
        assert got == exp, "#{fun}(#{b}, #{x}, #{y}): verilog=#{got} exp=#{exp}"
      end
    end

    assert VerilogSim.eval_module!(net, "badShift", %{"b" => 1, "x" => @u64_max, "y" => 0}) ==
             @u64_max

    assert VerilogSim.eval_module!(net, "badLt", %{"b" => 1, "x" => @u64_max, "y" => 0}) == 1
    assert VerilogSim.eval_module!(net, "badLt", %{"b" => 0, "x" => @u64_max, "y" => 0}) == 0

    # Structural type mismatch on equal-width types (U64 vs I64, Opt (Vec WBool 0) vs Opt (Vec WBool 1),
    # (U8 x U32) vs (U32 x U8), Box U64 vs Box I64) must be refused instead of accepted by bit width alone.
    equal_width_mismatch_src = """
    data Vec (A : Type) : Nat → Type where
      vnil  : Vec A 0
      vcons : Π (n : Nat) → A → Vec A n → Vec A (suc n)

    data Box (A : Type) : Type where
      mkBox : Π (x : A) → Box A

    def badWord : run Π (x : U64) → I64 := λ (x : U64) → x
    def badOptVec : run Π (o : Opt (Vec WBool 0)) → Opt (Vec WBool 1) := λ (o : Opt (Vec WBool 0)) → o
    def badPair : run Π (p : (U8 × U32)) → (U32 × U8) := λ (p : (U8 × U32)) → p
    def badBox : run Π (b : Box U64) → Box I64 := λ (b : Box U64) → b
    def mkNoneU64 : run internal Opt U64 := wnone
    def badOptNone : run Opt I64 := mkNoneU64
    def badOptNoneLam : run Opt I64 := (λ (o : Opt U64) → o) wnone
    def badMuxWords : run Π (b : WBool) → Π (x : U64) → Π (y : I64) → I64 :=
      λ (b : WBool) → λ (x : U64) → λ (y : I64) →
        match b motive (λ _ → I64)
          | wtrue => x
          | wfalse => y
    def badUnappliedBox : run Π (b : Box) → U8 := λ (_ : Box) → toU8 0
    """

    assert {:ok, mismatch_book} = Muro.Parser.parse(equal_width_mismatch_src)
    assert {:error, msg} = Verilog.render(mismatch_book, "equal_width_mismatch", explain: true)
    assert msg =~ "verilog:scope: run badWord: type mismatch"
    assert msg =~ "verilog:scope: run badOptVec: type mismatch"
    assert msg =~ "verilog:scope: run badPair: type mismatch"
    assert msg =~ "verilog:scope: run badBox: type mismatch"
    assert msg =~ "verilog:scope: run badOptNone: type mismatch"
    assert msg =~ "verilog:scope: run badOptNoneLam: type mismatch in Opt"
    assert msg =~ "verilog:scope: run badMuxWords: type mismatch"

    assert msg =~
             "verilog:scope: run badUnappliedBox: parameter b type Box expects 1 type arguments"

    # Abstract erased type/nat parameters on exported runs must not leak global definitions.
    shadow_sig_src = """
    def A : spec Type := U64
    def F : spec Π (X : Type) → Type := λ (X : Type) → U64
    def n : run internal Nat := 2

    data Vec (X : Type) : Nat → Type where
      vnil  : Vec X 0
      vcons : Π (k : Nat) → X → Vec X k → Vec X (suc k)

    def polyA : run Π (- A : Type) → Π (x : A) → A := λ (- A : Type) → λ (x : A) → x
    def polyF : run Π (- F : Type → Type) → Π (x : F U8) → F U8 := λ (- F : Type → Type) → λ (x : F U8) → x
    def polyN : run Π (- n : Nat) → Π (xs : Vec U8 n) → U8 :=
      λ (- n : Nat) → λ (xs : Vec U8 n) →
        match xs motive (λ (k : Nat) → λ (_ : Vec U8 k) → U8)
          | vnil => toU8 0
          | vcons _ h _ => h
    """

    assert {:error, explain_msg} = render_src("shadow_sig", shadow_sig_src, explain: true)
    assert explain_msg =~ "verilog:scope: run polyA:"
    assert explain_msg =~ "verilog:scope: run polyF:"
    assert explain_msg =~ "verilog:scope: run polyN:"
  end

  test "data parameter arity checks prevent global name leakage in records and constructors" do
    # Repro of Bug 2 (silent signed/unsigned miscompilation via global A) plus
    # an opaque-motive variant that forces infer_val_type -> infer_record_type_opt.
    box_i64_src = """
    def A : spec Type := U64

    data Box (A : Type) : Type where
      mkBox : Π (x : A) → Box A

    def IdBox : spec Π (n : Nat) → Type :=
      λ (n : Nat) →
        match n motive (λ _ → Type)
          | 0 => Box I64
          | suc _ => U8

    def someU8 : spec Opt U8 := wsome (toU8 0)

    def OpaqueBox : spec Type :=
      match someU8 motive (λ _ → Type)
        | wsome _ => Box I64
        | wnone => U8

    def makeBox : run internal Π (x : I64) → Box I64 :=
      λ (x : I64) → mkBox x

    def badBox2 : run Π (b : WBool) → Π (x : I64) → Π (y : I64) → I64 :=
      λ (b : WBool) → λ (x : I64) → λ (y : I64) →
        match (match b motive (λ _ → IdBox 0) | wtrue => makeBox x | wfalse => makeBox y)
          motive (λ _ → I64)
          | mkBox v => shri v 1

    def badBoxOpaque : run Π (b : WBool) → Π (x : I64) → Π (y : I64) → I64 :=
      λ (b : WBool) → λ (x : I64) → λ (y : I64) →
        match (match b motive (λ _ → OpaqueBox) | wtrue => makeBox x | wfalse => makeBox y)
          motive (λ _ → I64)
          | mkBox v => shri v 1

    def box-proof : evidence {badBox2 wtrue (toI64 18446744073709551615) (toI64 0) ≡ toI64 18446744073709551615 : I64} := refl
    def box-proof-min : evidence {badBox2 wfalse (toI64 0) (toI64 9223372036854775808) ≡ toI64 13835058055282163712 : I64} := refl
    def opaque-proof : evidence {badBoxOpaque wtrue (toI64 18446744073709551615) (toI64 0) ≡ toI64 18446744073709551615 : I64} := refl
    def opaque-proof-min : evidence {badBoxOpaque wfalse (toI64 0) (toI64 9223372036854775808) ≡ toI64 13835058055282163712 : I64} := refl
    """

    dir = tmp_dir()
    p1 = Path.join(dir, "box_i64.muro")
    File.write!(p1, box_i64_src)
    v1 = render_file!(p1)
    net1 = VerilogSim.parse!(v1)

    for fun <- ~w(badBox2 badBoxOpaque) do
      refute module_text!(v1, fun) =~ "{1'b0,"

      assert VerilogSim.eval_module!(net1, fun, %{"b" => 1, "x" => @u64_max, "y" => 0}) ==
               @u64_max

      assert VerilogSim.eval_module!(net1, fun, %{"b" => 0, "x" => 0, "y" => @i64_min}) ==
               0xC000000000000000

      assert VerilogSim.eval_module!(net1, fun, %{"b" => 1, "x" => @i64_max, "y" => 0}) ==
               0x3FFFFFFFFFFFFFFF
    end

    # Wrongful refusals from Bug 2: global A = U8 with OptBox U32, and global A = (U8 x U32) with Box (U32 x U8),
    # including when expected is nil inside eval_ctor_fields (via opaque alias).
    opt_box_src = """
    def A : spec Type := U8
    def someZero : spec Opt U8 := wsome (toU8 0)

    data OptBox (A : Type) : Type where
      optBox : Π (v : Opt A) → OptBox A

    def OpaqueOptBox : spec Type :=
      match someZero motive (λ _ → Type)
        | wsome _ => OptBox U32
        | wnone => U8

    def mkOpaqueOptBox : run internal Π (x : U32) → OpaqueOptBox :=
      λ (x : U32) → optBox (wsome x)

    def badOptBox : run Π (b : WBool) → Π (x : U32) → Π (y : U32) → U32 :=
      λ (b : WBool) → λ (x : U32) → λ (y : U32) →
        match (match b motive (λ _ → OpaqueOptBox) | wtrue => mkOpaqueOptBox x | wfalse => mkOpaqueOptBox y)
          motive (λ _ → U32)
          | optBox o =>
              (match o motive (λ _ → U32)
                | wsome v => addi v (toU32 1)
                | wnone => toU32 0)

    def optbox-proof : evidence {badOptBox wtrue (toU32 41) (toU32 9) ≡ toU32 42 : U32} := refl
    """

    p2 = Path.join(dir, "opt_box_global_a.muro")
    File.write!(p2, opt_box_src)
    v2 = render_file!(p2)
    net2 = VerilogSim.parse!(v2)
    assert VerilogSim.eval_module!(net2, "badOptBox", %{"b" => 1, "x" => 41, "y" => 9}) == 42
    assert VerilogSim.eval_module!(net2, "badOptBox", %{"b" => 0, "x" => 41, "y" => 9}) == 10

    pair_box_src = """
    def A : spec Type := (U8 × U32)
    def someZero : spec Opt U8 := wsome (toU8 0)

    data Box (A : Type) : Type where
      mkBox : Π (x : A) → Box A

    def OpaquePairBox : spec Type :=
      match someZero motive (λ _ → Type)
        | wsome _ => Box (U32 × U8)
        | wnone => U8

    def mkOpaquePairBox : run internal Π (x : U32) → Π (y : U8) → OpaquePairBox :=
      λ (x : U32) → λ (y : U8) → mkBox (x, y)

    def badPairBox : run Π (b : WBool) → Π (x : U32) → Π (+ y : U8) → U32 :=
      λ (b : WBool) → λ (x : U32) → λ (+ y : U8) →
        match (match b motive (λ _ → OpaquePairBox) | wtrue => mkOpaquePairBox x y | wfalse => mkOpaquePairBox (toU32 10) y)
          motive (λ _ → U32)
          | mkBox p => let (a, c) = p in addi a (asU32 c)

    def pairbox-proof : evidence {badPairBox wtrue (toU32 100) (toU8 5) ≡ toU32 105 : U32} := refl
    """

    p3 = Path.join(dir, "pair_box_global_a.muro")
    File.write!(p3, pair_box_src)
    v3 = render_file!(p3)
    net3 = VerilogSim.parse!(v3)
    assert VerilogSim.eval_module!(net3, "badPairBox", %{"b" => 1, "x" => 100, "y" => 5}) == 105
    assert VerilogSim.eval_module!(net3, "badPairBox", %{"b" => 0, "x" => 100, "y" => 5}) == 15

    # Constructor-local dependent field binder must not leak global Nat definition.
    dep_rec_src = """
    def n : run internal Nat := 2

    data Vec (A : Type) : Nat → Type where
      vnil  : Vec A 0
      vcons : Π (k : Nat) → A → Vec A k → Vec A (suc k)

    data DepRec : Type where
      mkDep : Π (- n : Nat) → Π (xs : Vec U8 n) → DepRec

    def readDep : run Π (r : DepRec) → U8 :=
      λ (r : DepRec) →
        match r motive (λ _ → U8)
          | mkDep _ _ => toU8 0
    """

    assert {:error, msg} = render_src("dep_rec", dep_rec_src)
    assert msg =~ "verilog:scope: run readDep:"
    assert msg =~ "non-static vector length"
  end

  test "type-level mnat and nested binding forms do not capture shadowed binders" do
    # Repro of Bug 3: same-width Opt (Vec WBool 0) vs Opt (Vec WBool 1) + Vec U8 partial/direct variants
    # + nested mnat and type-level word selection.
    src = """
    data Vec (A : Type) : Nat → Type where
      vnil  : Vec A 0
      vcons : Π (k : Nat) → A → Vec A k → Vec A (suc k)

    def predLen : run internal Π (- y : Nat) → Π (o : Opt (Vec WBool (match y motive (λ _ → Nat) | 0 => 0 | suc y => y))) → Opt (Vec WBool (match y motive (λ _ → Nat) | 0 => 0 | suc y => y)) :=
      λ (- y : Nat) → λ (o : Opt (Vec WBool (match y motive (λ _ → Nat) | 0 => 0 | suc y => y))) → o

    def idShadowU8 : run internal Π (- y : Nat) → Π (o : Opt (Vec U8 (match y motive (λ _ → Nat) | 0 => 0 | suc y => y))) → Opt (Vec U8 (match y motive (λ _ → Nat) | 0 => 0 | suc y => y)) :=
      λ (- y : Nat) → λ (o : Opt (Vec U8 (match y motive (λ _ → Nat) | 0 => 0 | suc y => y))) → o

    def sub2U8 : run internal Π (- y : Nat) → Π (o : Opt (Vec U8 (match y motive (λ _ → Nat) | 0 => 0 | suc y => (match y motive (λ _ → Nat) | 0 => 0 | suc y => y)))) → Opt (Vec U8 (match y motive (λ _ → Nat) | 0 => 0 | suc y => (match y motive (λ _ → Nat) | 0 => 0 | suc y => y))) :=
      λ (- y : Nat) → λ (o : Opt (Vec U8 (match y motive (λ _ → Nat) | 0 => 0 | suc y => (match y motive (λ _ → Nat) | 0 => 0 | suc y => y)))) → o

    def applyOptU8 : run internal Π (f : Opt (Vec U8 1) → Opt (Vec U8 1)) → Opt (Vec U8 1) :=
      λ (f : Opt (Vec U8 1) → Opt (Vec U8 1)) → f wnone

    def applyOptWBool0 : run internal Π (f : Opt (Vec WBool 0) → Opt (Vec WBool 0)) → Opt (Vec WBool 0) :=
      λ (f : Opt (Vec WBool 0) → Opt (Vec WBool 0)) → f wnone

    def pickMux : run internal Π (- y : Nat) → Π (b : WBool) → Π (o : Opt (Vec WBool (match y motive (λ _ → Nat) | 0 => 0 | suc y => y))) → Opt (Vec WBool (match y motive (λ _ → Nat) | 0 => 0 | suc y => y)) :=
      λ (- y : Nat) → λ (b : WBool) → λ (o : Opt (Vec WBool (match y motive (λ _ → Nat) | 0 => 0 | suc y => y))) →
        match b motive (λ _ → Opt (Vec WBool (match y motive (λ _ → Nat) | 0 => 0 | suc y => y)))
          | wtrue => predLen y o
          | wfalse => wnone

    def badBranch : run Π (b : WBool) → Π (o : Opt (Vec WBool 0)) → U8 :=
      λ (b : WBool) → λ (o : Opt (Vec WBool 0)) →
        match (pickMux 1 b o) motive (λ _ → U8)
          | wsome xs =>
              (match xs motive (λ (k : Nat) → λ (_ : Vec WBool k) → U8)
                | vnil => toU8 11
                | vcons _ _ _ => toU8 22)
          | wnone => toU8 33

    def badBranchPartial : run Π (b : WBool) → Π (o : Opt (Vec WBool 0)) → U8 :=
      λ (b : WBool) → λ (o : Opt (Vec WBool 0)) →
        match (match b motive (λ _ → Opt (Vec WBool 0)) | wtrue => o | wfalse => applyOptWBool0 (predLen 1))
          motive (λ _ → U8)
          | wsome xs =>
              (match xs motive (λ (k : Nat) → λ (_ : Vec WBool k) → U8)
                | vnil => toU8 11
                | vcons _ _ _ => toU8 22)
          | wnone => toU8 33

    def partialU8 : run Opt (Vec U8 1) := applyOptU8 (idShadowU8 2)
    def directU8 : run Opt (Vec U8 1) := idShadowU8 2 wnone
    def nestedSub2 : run Opt (Vec U8 1) := sub2U8 3 wnone

    def branch-proof : evidence {badBranch wtrue (wsome vnil) ≡ toU8 11 : U8} := refl
    """

    dir = tmp_dir()
    path = Path.join(dir, "mnat_binder.muro")
    File.write!(path, src)
    verilog = render_file!(path)

    mod = Muro.EmitVerilogTest.MnatBinderOracle
    {:ok, ex_src} = Muro.emit_file(path, mod)
    Code.eval_string(ex_src)

    net = VerilogSim.parse!(verilog)

    # wsome vnil is packed as {1'b1, 1'b0} = 2; wnone is 0.
    assert VerilogSim.eval_module!(net, "badBranch", %{"b" => 1, "o" => 2}) == 11
    assert VerilogSim.eval_module!(net, "badBranch", %{"b" => 0, "o" => 2}) == 33
    assert VerilogSim.eval_module!(net, "badBranch", %{"b" => 1, "o" => 0}) == 33
    assert apply(mod, :badBranch, [true, {:some, :vnil}]) == 11

    assert VerilogSim.eval_module!(net, "badBranchPartial", %{"b" => 1, "o" => 2}) == 11
    assert VerilogSim.eval_module!(net, "badBranchPartial", %{"b" => 0, "o" => 2}) == 33

    for m <- ~w(partialU8 directU8 nestedSub2) do
      assert module_text!(verilog, m) =~ "output wire [8:0] muro_out"
      assert VerilogSim.eval_module!(net, m, %{}) == 0
    end

    # Type-level mnat choosing I64 vs U64 with shadowed `y` and type-level lambda shadowing `A`,
    # verified against kernel evidence refl proofs.
    mnat_word_src = """
    def PickWord : spec Π (y : Nat) → Type :=
      λ (y : Nat) →
        match y motive (λ _ → Type)
          | 0 => U64
          | suc y =>
              (match y motive (λ _ → Type)
                | 0 => I64
                | suc _ => U64)

    def shiftWord : run internal Π (- P : Nat → Type) → Π (- y : Nat) → Π (b : WBool) → Π (x : P y) → Π (z : P y) → P y :=
      λ (- P : Nat → Type) → λ (- y : Nat) → λ (b : WBool) → λ (x : P y) → λ (z : P y) →
        match b motive (λ _ → P y)
          | wtrue => x
          | wfalse => z

    def mnatWordI64 : run Π (b : WBool) → Π (x : I64) → Π (z : I64) → I64 :=
      λ (b : WBool) → λ (x : I64) → λ (z : I64) → shri (shiftWord PickWord 1 b x z) 1

    def lamShadowTy : run internal Π (- A : Type) → Π (b : WBool) → Π (x : (λ (A : Type) → A) I64) → Π (y : (λ (A : Type) → A) I64) → (λ (A : Type) → A) I64 :=
      λ (- A : Type) → λ (b : WBool) → λ (x : (λ (A : Type) → A) I64) → λ (y : (λ (A : Type) → A) I64) →
        match b motive (λ _ → (λ (A : Type) → A) I64)
          | wtrue => x
          | wfalse => y

    def lamShadowShift : run Π (b : WBool) → Π (x : I64) → Π (y : I64) → I64 :=
      λ (b : WBool) → λ (x : I64) → λ (y : I64) → shri (lamShadowTy U64 b x y) 1

    def word-proof : evidence {mnatWordI64 wtrue (toI64 18446744073709551615) (toI64 0) ≡ toI64 18446744073709551615 : I64} := refl
    def lam-proof : evidence {lamShadowShift wtrue (toI64 18446744073709551615) (toI64 0) ≡ toI64 18446744073709551615 : I64} := refl
    """

    mw_v = render_src!("mnat_word", mnat_word_src)
    refute module_text!(mw_v, "mnatWordI64") =~ "{1'b0,"
    refute module_text!(mw_v, "lamShadowShift") =~ "{1'b0,"
    mw_net = VerilogSim.parse!(mw_v)

    assert VerilogSim.eval_module!(mw_net, "mnatWordI64", %{"b" => 1, "x" => @u64_max, "z" => 0}) ==
             @u64_max

    assert VerilogSim.eval_module!(mw_net, "mnatWordI64", %{"b" => 0, "x" => 0, "z" => @i64_min}) ==
             0xC000000000000000

    assert VerilogSim.eval_module!(mw_net, "lamShadowShift", %{
             "b" => 1,
             "x" => @u64_max,
             "y" => 0
           }) == @u64_max
  end

  test "outermost motive binder mx is respected across Vec, Nat, WBool, and Opt matches" do
    src = """
    def k : run internal Nat := 1
    def x : spec Type := U64

    data Vec (A : Type) : Nat → Type where
      vnil  : Vec A 0
      vcons : Π (m : Nat) → A → Vec A m → Vec A (suc m)

    def tailMuxSilent : run internal Π (- n : Nat) → Π (b : WBool) → Π (ys : Vec WBool (suc n)) → Opt (Vec WBool n) :=
      λ (- n : Nat) → λ (b : WBool) → λ (ys : Vec WBool (suc n)) →
        match ys motive (λ (n : Nat) → λ (_ : Vec WBool n) → Opt (Vec WBool (pred n)))
          | vnil => wnone
          | vcons m _ tl =>
              (match b motive (λ _ → Opt (Vec WBool m))
                | wtrue => wsome tl
                | wfalse => wnone)

    def badMx : run Π (b : WBool) → Π (ys : Vec WBool 2) → U8 :=
      λ (b : WBool) → λ (ys : Vec WBool 2) →
        match (tailMuxSilent 1 b ys) motive (λ _ → U8)
          | wsome zs =>
              (match zs motive (λ (m : Nat) → λ (_ : Vec WBool m) → U8)
                | vnil => toU8 99
                | vcons _ _ _ => toU8 42)
          | wnone => toU8 7

    -- Wrongful refusal from Bug 4: idiomatic tailOptU8 on Vec U8 3.
    def tailOptU8 : run internal Π (- n : Nat) → Π (ys : Vec U8 (suc n)) → Opt (Vec U8 n) :=
      λ (- n : Nat) → λ (ys : Vec U8 (suc n)) →
        match ys motive (λ (n : Nat) → λ (_ : Vec U8 n) → Opt (Vec U8 (pred n)))
          | vnil => wnone
          | vcons _ _ _ => wnone

    def testTailOptU8 : run Π (ys : Vec U8 3) → Opt (Vec U8 2) :=
      λ (ys : Vec U8 3) → tailOptU8 2 ys

    -- Global `def k := 1` must not leak into motive binder `k` on Vec WBool 2.
    def globalShadowMx : run Π (b : WBool) → Π (ys : Vec WBool 2) → U8 :=
      λ (b : WBool) → λ (ys : Vec WBool 2) →
        match (match ys motive (λ (k : Nat) → λ (_ : Vec WBool k) → Opt (Vec WBool (pred k)))
                 | vnil => wnone
                 | vcons m _ tl => (match b motive (λ _ → Opt (Vec WBool m)) | wtrue => wsome tl | wfalse => wnone))
          motive (λ _ → U8)
          | wsome zs =>
              (match zs motive (λ (m : Nat) → λ (_ : Vec WBool m) → U8)
                | vnil => toU8 99
                | vcons _ _ _ => toU8 42)
          | wnone => toU8 7

    -- Eta-short motive on Vec.
    def TailMot : spec Π (j : Nat) → Vec U8 j → Type :=
      λ (j : Nat) → λ (_ : Vec U8 j) → Opt (Vec U8 (pred j))

    def etaMotiveTail : run Π (ys : Vec U8 3) → Opt (Vec U8 2) :=
      λ (ys : Vec U8 3) →
        match ys motive (λ (j : Nat) → TailMot j)
          | vnil => wnone
          | vcons _ _ tl => wsome tl

    -- WBool and Opt matches whose motive binder `x` shadows global `def x := U64`.
    def wboolShadowMx : run Π (b : WBool) → Π (a : I64) → Π (c : I64) → I64 :=
      λ (b : WBool) → λ (a : I64) → λ (c : I64) →
        shri (match b motive (λ (x : WBool) → I64) | wtrue => a | wfalse => c) 1

    def optShadowMx : run Π (o : Opt I64) → Π (d : I64) → I64 :=
      λ (o : Opt I64) → λ (d : I64) →
        shri (match o motive (λ (x : Opt I64) → I64) | wsome v => v | wnone => d) 1

    def mx-proof : evidence {badMx wtrue (vcons 1 wtrue (vcons 0 wtrue vnil)) ≡ toU8 42 : U8} := refl
    """

    dir = tmp_dir()
    path = Path.join(dir, "motive_mx.muro")
    File.write!(path, src)
    verilog = render_file!(path)

    mod = Muro.EmitVerilogTest.MotiveMxOracle
    {:ok, ex_src} = Muro.emit_file(path, mod)
    Code.eval_string(ex_src)

    net = VerilogSim.parse!(verilog)

    assert VerilogSim.eval_module!(net, "badMx", %{"b" => 1, "ys" => 0b11}) == 42
    assert VerilogSim.eval_module!(net, "badMx", %{"b" => 0, "ys" => 0b11}) == 7
    assert apply(mod, :badMx, [true, {:vcons, 1, true, {:vcons, 0, true, :vnil}}]) == 42

    assert module_text!(verilog, "testTailOptU8") =~ "output wire [16:0] muro_out"
    assert VerilogSim.eval_module!(net, "testTailOptU8", %{"ys" => 0x112233}) == 0

    assert VerilogSim.eval_module!(net, "globalShadowMx", %{"b" => 1, "ys" => 0b11}) == 42
    assert VerilogSim.eval_module!(net, "globalShadowMx", %{"b" => 0, "ys" => 0b11}) == 7

    assert VerilogSim.eval_module!(net, "etaMotiveTail", %{"ys" => 0x112233}) ==
             (1 <<< 16 ||| 0x2233)

    assert VerilogSim.eval_module!(net, "wboolShadowMx", %{"b" => 1, "a" => @u64_max, "c" => 0}) ==
             @u64_max

    assert VerilogSim.eval_module!(net, "optShadowMx", %{
             "o" => 1 <<< 64 ||| @u64_max,
             "d" => 0
           }) == @u64_max

    # Nat match whose motive depends on mx without an outer expected type.
    mnat_motive_src = """
    data Vec (A : Type) : Nat → Type where
      vnil  : Vec A 0
      vcons : Π (m : Nat) → A → Vec A m → Vec A (suc m)

    def mnatMotiveOpt : run U8 :=
      match (match 2 motive (λ (k : Nat) → Opt (Vec U8 k)) | 0 => wnone | suc _ => wnone)
        motive (λ _ → U8)
        | wsome _ => toU8 1
        | wnone => toU8 55

    def mnat-motive-proof : evidence {mnatMotiveOpt ≡ toU8 55 : U8} := refl
    """

    mm_v = render_src!("mnat_motive_opt", mnat_motive_src)
    mm_net = VerilogSim.parse!(mm_v)
    assert VerilogSim.eval_module!(mm_net, "mnatMotiveOpt", %{}) == 55
  end

  test "non-recursive nested Vec and Box types are accepted while genuinely recursive types remain refused" do
    nested_src = """
    data Vec (A : Type) : Nat → Type where
      vnil  : Vec A 0
      vcons : Π (n : Nat) → A → Vec A n → Vec A (suc n)

    data Box (A : Type) : Type where
      mkBox : Π (x : A) → Box A

    def Id : spec Π (A : Type) → Type := λ (A : Type) → A
    def Twice : spec Π (F : Type → Type) → Π (A : Type) → Type := λ (F : Type → Type) → λ (A : Type) → F (F A)

    def idMat : run Π (m : Vec (Vec U8 2) 3) → Vec (Vec U8 2) 3 :=
      λ (m : Vec (Vec U8 2) 3) → m

    def sumRow : run internal Π (r : Vec U8 2) → U8 :=
      λ (r : Vec U8 2) →
        match r motive (λ (k : Nat) → λ (_ : Vec U8 k) → U8)
          | vnil => toU8 0
          | vcons _ a t =>
              (match t motive (λ (k : Nat) → λ (_ : Vec U8 k) → U8)
                | vnil => a
                | vcons _ b _ => addi a b)

    def sumMat : run Π (m : Vec (Vec U8 2) 3) → U8 :=
      λ (m : Vec (Vec U8 2) 3) →
        match m motive (λ (k : Nat) → λ (_ : Vec (Vec U8 2) k) → U8)
          | vnil => toU8 0
          | vcons _ r0 t1 =>
              addi (sumRow r0)
                (match t1 motive (λ (k : Nat) → λ (_ : Vec (Vec U8 2) k) → U8)
                  | vnil => toU8 0
                  | vcons _ r1 t2 =>
                      addi (sumRow r1)
                        (match t2 motive (λ (k : Nat) → λ (_ : Vec (Vec U8 2) k) → U8)
                          | vnil => toU8 0
                          | vcons _ r2 _ => sumRow r2))

    def idCube : run Π (c : Vec (Vec (Vec WBool 2) 2) 2) → Vec (Vec (Vec WBool 2) 2) 2 :=
      λ (c : Vec (Vec (Vec WBool 2) 2) 2) → c

    def unbox2 : run Π (b : Box (Box U8)) → U8 :=
      λ (b : Box (Box U8)) →
        match b motive (λ _ → U8)
          | mkBox inner =>
              (match inner motive (λ _ → U8)
                | mkBox v => addi v (toU8 1))

    def unbox3I64 : run Π (b : Box (Box (Box I64))) → I64 :=
      λ (b : Box (Box (Box I64))) →
        match b motive (λ _ → I64)
          | mkBox b1 =>
              (match b1 motive (λ _ → I64)
                | mkBox b2 =>
                    (match b2 motive (λ _ → I64)
                      | mkBox v => shri v 1))

    def nestedMix : run Π (x : Vec (Box (Vec U8 2)) 2) → U8 :=
      λ (x : Vec (Box (Vec U8 2)) 2) →
        match x motive (λ (k : Nat) → λ (_ : Vec (Box (Vec U8 2)) k) → U8)
          | vnil => toU8 0
          | vcons _ b0 _ =>
              (match b0 motive (λ _ → U8)
                | mkBox r => sumRow r)

    def nestedAlias : run Π (x : Id (Id U8)) → Twice Box U8 :=
      λ (x : Id (Id U8)) → mkBox (mkBox x)
    """

    dir = tmp_dir()
    path = Path.join(dir, "nested_poly.muro")
    File.write!(path, nested_src)
    v = render_file!(path)
    net = VerilogSim.parse!(v)

    assert module_text!(v, "idMat") =~ "output wire [47:0] muro_out"
    assert VerilogSim.eval_module!(net, "idMat", %{"m" => 0x010203040506}) == 0x010203040506
    assert VerilogSim.eval_module!(net, "sumMat", %{"m" => 0x010203040506}) == 21
    assert module_text!(v, "idCube") =~ "output wire [7:0] muro_out"
    assert VerilogSim.eval_module!(net, "idCube", %{"c" => 0xA5}) == 0xA5
    assert VerilogSim.eval_module!(net, "unbox2", %{"b" => 41}) == 42
    assert VerilogSim.eval_module!(net, "unbox3I64", %{"b" => @u64_max}) == @u64_max
    assert VerilogSim.eval_module!(net, "nestedMix", %{"x" => 0x0A140000}) == 0x1E
    assert VerilogSim.eval_module!(net, "nestedAlias", %{"x" => 0x77}) == 0x77

    # Genuinely recursive Vec element types and indirectly recursive Box types stay refused.
    bad_tree = """
    data BadTree : Nat → Type where
      bnil  : BadTree 0
      bcons : Π (n : Nat) → BadTree 1 → BadTree n → BadTree (suc n)

    def takeTree : run Π (t : BadTree 1) → U8 :=
      λ (t : BadTree 1) →
        match t motive (λ (k : Nat) → λ (_ : BadTree k) → U8)
          | bnil => toU8 0
          | bcons _ _ _ => toU8 1
    """

    assert {:error, msg} = render_src("bad_tree", bad_tree)
    assert msg =~ "verilog:scope: run takeTree:"
    assert msg =~ "recursive"

    # Checked strictly positive recursive pair-wrapped record and parsed indirect Box/Vec recursion.
    bad_pair_rec = """
    data RecPair : Type where
      mkRP : Π (p : (U8 × RecPair)) → RecPair

    def useRecPair : run Π (r : RecPair) → U8 :=
      λ (r : RecPair) →
        match r motive (λ _ → U8)
          | mkRP _ => toU8 0
    """

    assert {:error, msg} = render_src("bad_pair_rec", bad_pair_rec)
    assert msg =~ "verilog:scope: run useRecPair:"
    assert msg =~ "recursive"

    bad_indirect_box = """
    data Box (A : Type) : Type where
      mkBox : Π (x : A) → Box A

    data BadBox (A : Type) : Type where
      mkBad : Π (x : Box (BadBox A)) → BadBox A

    def useBadBox : run Π (b : BadBox U8) → U8 :=
      λ (b : BadBox U8) →
        match b motive (λ _ → U8)
          | mkBad _ => toU8 0
    """

    assert {:ok, bad_box_book} = Muro.Parser.parse(bad_indirect_box)
    assert {:error, msg} = Verilog.render(bad_box_book, "bad_indirect_box")
    assert msg =~ "verilog:scope: run useBadBox:"
    assert msg =~ "recursive"

    bad_self_vec = """
    data Box (A : Type) : Type where
      mkBox : Π (x : A) → Box A

    data SelfVec (A : Type) : Nat → Type where
      snil  : SelfVec A 0
      scons : Π (n : Nat) → Box (SelfVec A 1) → SelfVec A n → SelfVec A (suc n)

    def useSelfVec : run Π (v : SelfVec U8 1) → U8 :=
      λ (v : SelfVec U8 1) →
        match v motive (λ (k : Nat) → λ (_ : SelfVec U8 k) → U8)
          | snil => toU8 0
          | scons _ _ _ => toU8 1
    """

    assert {:ok, self_vec_book} = Muro.Parser.parse(bad_self_vec)
    assert {:error, msg} = Verilog.render(self_vec_book, "bad_self_vec")
    assert msg =~ "verilog:scope: run useSelfVec:"
    assert msg =~ "recursive"
  end

  test "eta-short exported runs with erased or live parameters shadowing the callee name succeed" do
    src = """
    def g : run internal Π (- k : Nat) → Π (x : U8) → U8 :=
      λ (- k : Nat) → λ (x : U8) → addi x (toU8 1)

    def g2 : run internal Π (- a : Nat) → Π (- b : Type) → Π (x : U8) → U8 :=
      λ (- a : Nat) → λ (- b : Type) → λ (x : U8) → addi x (toU8 2)

    def expG : run Π (- k : Nat) → Π (x : U8) → U8 :=
      λ (- k : Nat) → λ (x : U8) → addi x (toU8 3)

    def f : run Π (- g : Nat) → Π (x : U8) → U8 := g

    def fTwo : run Π (- g2 : Nat) → Π (- x : Type) → Π (x : U8) → U8 := g2

    def fInst : run Π (- expG : Nat) → Π (x : U8) → U8 := expG

    def fLive : run Π (expG : U8) → U8 := expG 0
    """

    dir = tmp_dir()
    path = Path.join(dir, "eta_shadow.muro")
    File.write!(path, src)
    v = render_file!(path)

    mod = Muro.EmitVerilogTest.EtaShadowOracle
    {:ok, ex_src} = Muro.emit_file(path, mod)
    Code.eval_string(ex_src)

    net = VerilogSim.parse!(v)

    assert module_text!(v, "fInst") =~ "expG muro__u0"
    assert module_text!(v, "fLive") =~ "input  wire [7:0] expG_2"

    for x <- [0, 1, 41, 255] do
      assert VerilogSim.eval_module!(net, "f", %{"x" => x}) == apply(mod, :f, [x])
      assert VerilogSim.eval_module!(net, "fTwo", %{"x" => x}) == apply(mod, :fTwo, [x])
      assert VerilogSim.eval_module!(net, "fInst", %{"x" => x}) == apply(mod, :fInst, [x])
      assert VerilogSim.eval_module!(net, "fLive", %{"expG_2" => x}) == apply(mod, :fLive, [x])
    end
  end

  test "unshadowed prelude and stdlib Nat definitions work consistently in term-level closed Nat positions" do
    src = """
    import "std:word.muro"

    def shiftBy : run internal Π (n : Nat) → Π (x : U8) → U8 :=
      λ (n : Nat) → λ (x : U8) → shli x n

    def shlPrelude : run Π (x : U8) → U8 := λ (x : U8) → shli x (plus 1 2)
    def shrPrelude : run Π (x : I64) → I64 := λ (x : I64) → shri x (plus 1 2)
    def toU8Prelude : run U8 := toU8 (plus 1 2)
    def toU32Large : run U32 := toU32 (plus 1000 2000)
    def toI64Pred : run I64 := toI64 (pred (plus 4 1))
    def viaHelper : run Π (x : U8) → U8 := λ (x : U8) → shiftBy (plus 1 2) x
    def shlTimes : run Π (x : U8) → U8 := λ (x : U8) → shli x (times 2 3)
    def toU8Minus : run U8 := toU8 (minus 10 3)
    def toU8Quot : run U8 := toU8 (quot 10 3)
    def toU8Rem : run U8 := toU8 (rem 10 3)
    """

    {verilog, ir_funs} = compile_for_oracle!("term_closed_nat", src)

    assert_oracle(verilog, ir_funs, "shlPrelude", [[{:word, :u8, 0x11}], [{:word, :u8, 0xFF}]])

    assert_oracle(verilog, ir_funs, "shrPrelude", [
      [{:word, :i64, @i64_min}],
      [{:word, :i64, @u64_max}],
      [{:word, :i64, 64}]
    ])

    assert_oracle(verilog, ir_funs, "toU8Prelude", [[]])
    assert_oracle(verilog, ir_funs, "toU32Large", [[]])
    assert_oracle(verilog, ir_funs, "toI64Pred", [[]])
    assert_oracle(verilog, ir_funs, "viaHelper", [[{:word, :u8, 0x05}], [{:word, :u8, 0xA0}]])
    assert_oracle(verilog, ir_funs, "shlTimes", [[{:word, :u8, 0x03}], [{:word, :u8, 0xFF}]])
    assert_oracle(verilog, ir_funs, "toU8Minus", [[]])
    assert_oracle(verilog, ir_funs, "toU8Quot", [[]])
    assert_oracle(verilog, ir_funs, "toU8Rem", [[]])

    # Runtime toNat inside prelude plus must still be refused.
    runtime_plus_src = """
    def badShift : run Π (x : U8) → Π (n : U8) → U8 :=
      λ (x : U8) → λ (n : U8) → shli x (plus (toNat n) 1)
    """

    assert {:error, msg} = render_src("runtime_plus", runtime_plus_src)
    assert msg =~ "verilog:scope: run badShift:"
    assert msg =~ "toNat"
  end

  test "nested polymorphic records under opaque aliases and value-driven inference accept finite nesting and refuse genuinely recursive types" do
    # Reported Bug 2 examples plus variants: Box (Box U8), Box (Box I64) with global A = U64,
    # Box (Box (Box I64)), Box (Opt (Box U8)), (Box (Box U8) x U8), Box (Vec (Box U8) 2),
    # Vec (Box (Box U8)) 2, multi-field self-nested PairBox, erased-field TagBox,
    # SizedBox over NestBox n, and spec-data opaque aliases (non-Opt opaque).
    src = """
    def A : spec Type := U64
    def someZero : spec Opt U8 := wsome (toU8 0)

    data OpaqueTag : Type where
      otA : OpaqueTag
      otB : OpaqueTag

    def tagVal : spec OpaqueTag := otA

    data Vec (A : Type) : Nat → Type where
      vnil  : Vec A 0
      vcons : Π (n : Nat) → A → Vec A n → Vec A (suc n)

    data Box (A : Type) : Type where
      mkBox : Π (x : A) → Box A

    data PairBox (A : Type) (B : Type) : Type where
      mkPB : Π (a : A) → Π (b : B) → PairBox A B

    data TagBox (A : Type) : Type where
      mkTB : Π (- tag : Nat) → Π (x : A) → TagBox A

    def NestBox : spec Π (n : Nat) → Type :=
      λ (n : Nat) →
        match n motive (λ _ → Type)
          | 0 => U8
          | suc m => Box (NestBox m)

    data WrapNest (A : Type) : Type where
      mkWN : Π (x : A) → Π (y : NestBox 2) → WrapNest A

    def OpaqueBox2 : spec Type :=
      match someZero motive (λ _ → Type)
        | wsome _ => Box (Box U8)
        | wnone => U8

    def OpaqueBox2Tag : spec Type :=
      match tagVal motive (λ _ → Type)
        | otA => Box (Box U8)
        | otB => U8

    def OpaqueBox2I64 : spec Type :=
      match someZero motive (λ _ → Type)
        | wsome _ => Box (Box I64)
        | wnone => U8

    def OpaqueBox3I64 : spec Type :=
      match tagVal motive (λ _ → Type)
        | otA => Box (Box (Box I64))
        | otB => U8

    def OpaqueBoxOptBox : spec Type :=
      match someZero motive (λ _ → Type)
        | wsome _ => Box (Opt (Box U8))
        | wnone => U8

    def OpaquePairBox2 : spec Type :=
      match someZero motive (λ _ → Type)
        | wsome _ => (Box (Box U8) × U8)
        | wnone => U8

    def OpaqueBoxVecBox : spec Type :=
      match tagVal motive (λ _ → Type)
        | otA => Box (Vec (Box U8) 2)
        | otB => U8

    def OpaqueVecBox2 : spec Type :=
      match tagVal motive (λ _ → Type)
        | otA => Vec (Box (Box U8)) 2
        | otB => U8

    def OpaqueMultiRec : spec Type :=
      match tagVal motive (λ _ → Type)
        | otA => PairBox (Box U8) (PairBox U8 U32)
        | otB => U8

    def OpaqueTagBox2 : spec Type :=
      match tagVal motive (λ _ → Type)
        | otA => TagBox (TagBox I64)
        | otB => U8

    def OpaqueWrapNest : spec Type :=
      match tagVal motive (λ _ → Type)
        | otA => WrapNest U8
        | otB => U8

    def mkBoxOptSome : run internal Π (x : U8) → Box (Opt (Box U8)) :=
      λ (x : U8) → mkBox (wsome (mkBox x))

    def mkBoxOptNone : run internal Box (Opt (Box U8)) :=
      mkBox wnone

    def muxBox2Opaque : run Π (b : WBool) → Π (x : U8) → Π (y : U8) → U8 :=
      λ (b : WBool) → λ (x : U8) → λ (y : U8) →
        match (match b motive (λ _ → OpaqueBox2) | wtrue => mkBox (mkBox x) | wfalse => mkBox (mkBox y))
          motive (λ _ → U8)
          | mkBox inner => (match inner motive (λ _ → U8) | mkBox v => addi v (toU8 1))

    def muxBox2TagOpaque : run Π (b : WBool) → Π (x : U8) → Π (y : U8) → U8 :=
      λ (b : WBool) → λ (x : U8) → λ (y : U8) →
        match (match b motive (λ _ → OpaqueBox2Tag) | wtrue => mkBox (mkBox x) | wfalse => mkBox (mkBox y))
          motive (λ _ → U8)
          | mkBox inner => (match inner motive (λ _ → U8) | mkBox v => addi v (toU8 2))

    def muxBox2I64 : run Π (b : WBool) → Π (x : I64) → Π (y : I64) → I64 :=
      λ (b : WBool) → λ (x : I64) → λ (y : I64) →
        match (match b motive (λ _ → OpaqueBox2I64) | wtrue => mkBox (mkBox x) | wfalse => mkBox (mkBox y))
          motive (λ _ → I64)
          | mkBox inner => (match inner motive (λ _ → I64) | mkBox v => shri v 1)

    def muxBox3I64 : run Π (b : WBool) → Π (x : I64) → Π (y : I64) → I64 :=
      λ (b : WBool) → λ (x : I64) → λ (y : I64) →
        match (match b motive (λ _ → OpaqueBox3I64) | wtrue => mkBox (mkBox (mkBox x)) | wfalse => mkBox (mkBox (mkBox y)))
          motive (λ _ → I64)
          | mkBox b1 =>
              (match b1 motive (λ _ → I64)
                | mkBox b2 => (match b2 motive (λ _ → I64) | mkBox v => shri v 1))

    def muxBoxOptBox : run Π (b : WBool) → Π (x : U8) → U8 :=
      λ (b : WBool) → λ (x : U8) →
        match (match b motive (λ _ → OpaqueBoxOptBox) | wtrue => mkBoxOptSome x | wfalse => mkBoxOptNone)
          motive (λ _ → U8)
          | mkBox o =>
              (match o motive (λ _ → U8)
                | wsome inner => (match inner motive (λ _ → U8) | mkBox v => addi v (toU8 3))
                | wnone => toU8 99)

    def muxPairBox2 : run Π (b : WBool) → Π (x : U8) → Π (y : U8) → U8 :=
      λ (b : WBool) → λ (x : U8) → λ (y : U8) →
        let (bx, z) =
          (match b motive (λ _ → OpaquePairBox2)
            | wtrue => (mkBox (mkBox x), toU8 10)
            | wfalse => (mkBox (mkBox y), toU8 20)) in
          match bx motive (λ _ → U8)
            | mkBox inner => (match inner motive (λ _ → U8) | mkBox v => addi v z)

    def muxBoxVecBox : run Π (b : WBool) → Π (+ x : U8) → Π (+ y : U8) → U8 :=
      λ (b : WBool) → λ (+ x : U8) → λ (+ y : U8) →
        match (match b motive (λ _ → OpaqueBoxVecBox)
                | wtrue => mkBox (vcons 1 (mkBox x) (vcons 0 (mkBox y) vnil))
                | wfalse => mkBox (vcons 1 (mkBox y) (vcons 0 (mkBox x) vnil)))
          motive (λ _ → U8)
          | mkBox xs =>
              (match xs motive (λ (k : Nat) → λ (_ : Vec (Box U8) k) → U8)
                | vnil => toU8 0
                | vcons _ h t =>
                    (match h motive (λ _ → U8)
                      | mkBox v0 =>
                          (match t motive (λ (k : Nat) → λ (_ : Vec (Box U8) k) → U8)
                            | vnil => v0
                            | vcons _ h1 _ =>
                                (match h1 motive (λ _ → U8) | mkBox v1 => addi (shli v0 1) v1))))

    def muxVecBox2 : run Π (b : WBool) → Π (+ x : U8) → Π (+ y : U8) → U8 :=
      λ (b : WBool) → λ (+ x : U8) → λ (+ y : U8) →
        match (match b motive (λ _ → OpaqueVecBox2)
                | wtrue => vcons 1 (mkBox (mkBox x)) (vcons 0 (mkBox (mkBox y)) vnil)
                | wfalse => vcons 1 (mkBox (mkBox y)) (vcons 0 (mkBox (mkBox x)) vnil))
          motive (λ (k : Nat) → λ (_ : Vec (Box (Box U8)) k) → U8)
          | vnil => toU8 0
          | vcons _ h _ =>
              (match h motive (λ _ → U8)
                | mkBox inner => (match inner motive (λ _ → U8) | mkBox v => v))

    def muxMultiRec : run Π (b : WBool) → Π (x : U8) → Π (y : U8) → Π (z : U32) → U32 :=
      λ (b : WBool) → λ (x : U8) → λ (y : U8) → λ (z : U32) →
        match (match b motive (λ _ → OpaqueMultiRec)
                | wtrue => mkPB (mkBox x) (mkPB y z)
                | wfalse => mkPB (mkBox (toU8 5)) (mkPB (toU8 6) (toU32 7)))
          motive (λ _ → U32)
          | mkPB bx p =>
              (match bx motive (λ _ → U32)
                | mkBox v0 =>
                    (match p motive (λ _ → U32)
                      | mkPB v1 v2 => addi (addi (asU32 v0) (asU32 v1)) v2))

    def muxTagBox2 : run Π (b : WBool) → Π (x : I64) → Π (y : I64) → I64 :=
      λ (b : WBool) → λ (x : I64) → λ (y : I64) →
        match (match b motive (λ _ → OpaqueTagBox2)
                | wtrue => mkTB 1 (mkTB 2 x)
                | wfalse => mkTB 3 (mkTB 4 y))
          motive (λ _ → I64)
          | mkTB _ inner => (match inner motive (λ _ → I64) | mkTB _ v => shri v 1)

    def muxWrapNest : run Π (b : WBool) → Π (x : U8) → Π (y : U8) → U8 :=
      λ (b : WBool) → λ (x : U8) → λ (y : U8) →
        match (match b motive (λ _ → OpaqueWrapNest)
                | wtrue => mkWN x (mkBox (mkBox (toU8 4)))
                | wfalse => mkWN y (mkBox (mkBox (toU8 5))))
          motive (λ _ → U8)
          | mkWN v0 nb =>
              (match nb motive (λ _ → U8)
                | mkBox inner => (match inner motive (λ _ → U8) | mkBox v1 => addi v0 v1))

    def p-box2-t : evidence {muxBox2Opaque wtrue (toU8 41) (toU8 9) ≡ toU8 42 : U8} := refl
    def p-box2-f : evidence {muxBox2Opaque wfalse (toU8 41) (toU8 9) ≡ toU8 10 : U8} := refl
    def p-box2-tag-t : evidence {muxBox2TagOpaque wtrue (toU8 41) (toU8 9) ≡ toU8 43 : U8} := refl
    def p-box2-tag-f : evidence {muxBox2TagOpaque wfalse (toU8 41) (toU8 9) ≡ toU8 11 : U8} := refl
    def p-box2-i64-t : evidence {muxBox2I64 wtrue (toI64 18446744073709551615) (toI64 0) ≡ toI64 18446744073709551615 : I64} := refl
    def p-box2-i64-f : evidence {muxBox2I64 wfalse (toI64 0) (toI64 9223372036854775808) ≡ toI64 13835058055282163712 : I64} := refl
    def p-box3-i64-t : evidence {muxBox3I64 wtrue (toI64 18446744073709551615) (toI64 0) ≡ toI64 18446744073709551615 : I64} := refl
    def p-box3-i64-f : evidence {muxBox3I64 wfalse (toI64 0) (toI64 9223372036854775808) ≡ toI64 13835058055282163712 : I64} := refl
    def p-box-opt-t : evidence {muxBoxOptBox wtrue (toU8 10) ≡ toU8 13 : U8} := refl
    def p-box-opt-f : evidence {muxBoxOptBox wfalse (toU8 10) ≡ toU8 99 : U8} := refl
    def p-pair-box2-t : evidence {muxPairBox2 wtrue (toU8 1) (toU8 7) ≡ toU8 11 : U8} := refl
    def p-pair-box2-f : evidence {muxPairBox2 wfalse (toU8 1) (toU8 7) ≡ toU8 27 : U8} := refl
    def p-vec-box-t : evidence {muxBoxVecBox wtrue (toU8 3) (toU8 5) ≡ toU8 11 : U8} := refl
    def p-vec-box-f : evidence {muxBoxVecBox wfalse (toU8 3) (toU8 5) ≡ toU8 13 : U8} := refl
    def p-vec-box2-t : evidence {muxVecBox2 wtrue (toU8 3) (toU8 5) ≡ toU8 3 : U8} := refl
    def p-vec-box2-f : evidence {muxVecBox2 wfalse (toU8 3) (toU8 5) ≡ toU8 5 : U8} := refl
    def p-multi-t : evidence {muxMultiRec wtrue (toU8 1) (toU8 2) (toU32 100) ≡ toU32 103 : U32} := refl
    def p-multi-f : evidence {muxMultiRec wfalse (toU8 1) (toU8 2) (toU32 100) ≡ toU32 18 : U32} := refl
    def p-tag2-t : evidence {muxTagBox2 wtrue (toI64 18446744073709551615) (toI64 0) ≡ toI64 18446744073709551615 : I64} := refl
    def p-tag2-f : evidence {muxTagBox2 wfalse (toI64 0) (toI64 9223372036854775808) ≡ toI64 13835058055282163712 : I64} := refl
    def p-wrapn-t : evidence {muxWrapNest wtrue (toU8 10) (toU8 20) ≡ toU8 14 : U8} := refl
    def p-wrapn-f : evidence {muxWrapNest wfalse (toU8 10) (toU8 20) ≡ toU8 25 : U8} := refl
    """

    dir = tmp_dir()
    path = Path.join(dir, "nested_opaque_records.muro")
    File.write!(path, src)
    assert :ok = Muro.check_file(path)
    v = render_file!(path)
    net = VerilogSim.parse!(v)

    for signed_fun <- ~w(muxBox2I64 muxBox3I64 muxTagBox2) do
      refute module_text!(v, signed_fun) =~ "{1'b0,"
    end

    assert VerilogSim.eval_module!(net, "muxBox2Opaque", %{"b" => 1, "x" => 41, "y" => 9}) == 42
    assert VerilogSim.eval_module!(net, "muxBox2Opaque", %{"b" => 0, "x" => 41, "y" => 9}) == 10

    assert VerilogSim.eval_module!(net, "muxBox2TagOpaque", %{"b" => 1, "x" => 41, "y" => 9}) ==
             43

    assert VerilogSim.eval_module!(net, "muxBox2TagOpaque", %{"b" => 0, "x" => 41, "y" => 9}) ==
             11

    for signed_fun <- ~w(muxBox2I64 muxBox3I64 muxTagBox2) do
      assert VerilogSim.eval_module!(net, signed_fun, %{"b" => 1, "x" => @u64_max, "y" => 0}) ==
               @u64_max

      assert VerilogSim.eval_module!(net, signed_fun, %{"b" => 0, "x" => 0, "y" => @i64_min}) ==
               0xC000000000000000

      assert VerilogSim.eval_module!(net, signed_fun, %{"b" => 1, "x" => @i64_max, "y" => 0}) ==
               0x3FFFFFFFFFFFFFFF
    end

    assert VerilogSim.eval_module!(net, "muxBoxOptBox", %{"b" => 1, "x" => 10}) == 13
    assert VerilogSim.eval_module!(net, "muxBoxOptBox", %{"b" => 0, "x" => 10}) == 99
    assert VerilogSim.eval_module!(net, "muxPairBox2", %{"b" => 1, "x" => 1, "y" => 7}) == 11
    assert VerilogSim.eval_module!(net, "muxPairBox2", %{"b" => 0, "x" => 1, "y" => 7}) == 27
    assert VerilogSim.eval_module!(net, "muxBoxVecBox", %{"b" => 1, "x" => 3, "y" => 5}) == 11
    assert VerilogSim.eval_module!(net, "muxBoxVecBox", %{"b" => 0, "x" => 3, "y" => 5}) == 13
    assert VerilogSim.eval_module!(net, "muxVecBox2", %{"b" => 1, "x" => 3, "y" => 5}) == 3
    assert VerilogSim.eval_module!(net, "muxVecBox2", %{"b" => 0, "x" => 3, "y" => 5}) == 5

    assert VerilogSim.eval_module!(net, "muxMultiRec", %{
             "b" => 1,
             "x" => 1,
             "y" => 2,
             "z" => 100
           }) == 103

    assert VerilogSim.eval_module!(net, "muxMultiRec", %{
             "b" => 0,
             "x" => 1,
             "y" => 2,
             "z" => 100
           }) == 18

    assert VerilogSim.eval_module!(net, "muxWrapNest", %{"b" => 1, "x" => 10, "y" => 20}) == 14
    assert VerilogSim.eval_module!(net, "muxWrapNest", %{"b" => 0, "x" => 10, "y" => 20}) == 25

    # Negative: finite values of genuinely recursive (direct, indirect via spec alias,
    # and mutually recursive) polymorphic records must remain refused even under opaque aliases.
    bad_vec_rec_src = """
    def someZero : spec Opt U8 := wsome (toU8 0)

    data Vec (A : Type) : Nat → Type where
      vnil  : Vec A 0
      vcons : Π (n : Nat) → A → Vec A n → Vec A (suc n)

    data BadVecRec (A : Type) : Type where
      mkBVR : Π (xs : Vec (BadVecRec A) 0) → BadVecRec A

    def OpaqueBVR : spec Type :=
      match someZero motive (λ _ → Type)
        | wsome _ => BadVecRec U8
        | wnone => U8

    def useBVR : run Π (b : WBool) → U8 :=
      λ (b : WBool) →
        match (match b motive (λ _ → OpaqueBVR) | wtrue => mkBVR vnil | wfalse => mkBVR vnil)
          motive (λ _ → U8)
          | mkBVR _ => toU8 0
    """

    assert {:ok, bvr_book} = Muro.Parser.parse(bad_vec_rec_src)
    assert {:error, msg} = Verilog.render(bvr_book, "bad_vec_rec")
    assert msg =~ "verilog:scope: run useBVR:"

    bad_alias_rec_src = """
    def AliasBad : spec Π (A : Type) → Type := λ (A : Type) → BadAliasRec A

    data BadAliasRec (A : Type) : Type where
      mkBAR : Π (x : Opt (AliasBad A)) → BadAliasRec A

    def useBAR : run Π (r : BadAliasRec U8) → U8 :=
      λ (r : BadAliasRec U8) →
        match r motive (λ _ → U8)
          | mkBAR _ => toU8 0
    """

    assert {:ok, bar_book} = Muro.Parser.parse(bad_alias_rec_src)
    assert {:error, msg} = Verilog.render(bar_book, "bad_alias_rec")
    assert msg =~ "verilog:scope: run useBAR:"
    assert msg =~ "recursive"

    bad_mutual_rec_src = """
    def someZero : spec Opt U8 := wsome (toU8 0)

    data Vec (A : Type) : Nat → Type where
      vnil  : Vec A 0
      vcons : Π (n : Nat) → A → Vec A n → Vec A (suc n)

    data MutA (T : Type) : Type where
      mkA : Π (x : Vec (MutB T) 0) → MutA T

    data MutB (T : Type) : Type where
      mkB : Π (x : Vec (MutA T) 0) → MutB T

    def OpaqueMutA : spec Type :=
      match someZero motive (λ _ → Type)
        | wsome _ => MutA U8
        | wnone => U8

    def portMutA : run Π (a : MutA U8) → U8 :=
      λ (a : MutA U8) →
        match a motive (λ _ → U8)
          | mkA _ => toU8 0

    def opaqueMutA : run Π (b : WBool) → U8 :=
      λ (b : WBool) →
        match (match b motive (λ _ → OpaqueMutA) | wtrue => mkA vnil | wfalse => mkA vnil)
          motive (λ _ → U8)
          | mkA _ => toU8 0
    """

    assert {:ok, mut_book} = Muro.Parser.parse(bad_mutual_rec_src)
    assert {:error, msg} = Verilog.render(mut_book, "bad_mutual_rec", explain: true)
    assert msg =~ "verilog:scope: run portMutA:"
    assert msg =~ "recursive"
    assert msg =~ "verilog:scope: run opaqueMutA:"

    # Negative: incompatible types under an opaque alias (Box (Box U64) vs Box (Box I64)) are refused.
    bad_mismatch_src = """
    def someZero : spec Opt U8 := wsome (toU8 0)

    data Box (A : Type) : Type where
      mkBox : Π (x : A) → Box A

    def OpaqueBad : spec Type :=
      match someZero motive (λ _ → Type)
        | wsome _ => Box (Box U64)
        | wnone => U8

    def mismatchBox2 : run Π (b : WBool) → Π (x : U64) → Π (y : I64) → U64 :=
      λ (b : WBool) → λ (x : U64) → λ (y : I64) →
        match (match b motive (λ _ → OpaqueBad) | wtrue => mkBox (mkBox x) | wfalse => mkBox (mkBox y))
          motive (λ _ → U64)
          | mkBox inner => (match inner motive (λ _ → U64) | mkBox v => v)
    """

    assert {:ok, mm_book} = Muro.Parser.parse(bad_mismatch_src)
    assert {:error, msg} = Verilog.render(mm_book, "bad_mismatch_box2")
    assert msg =~ "verilog:scope: run mismatchBox2:"
    assert msg =~ "type mismatch"
  end

  test "live Nat function parameters accept closures, partial applications, and eta-short definitions in static vector lengths" do
    # Reported Bug 3 examples (lambda, plus 1, pred) plus user-defined partial apps,
    # eta-short wrappers, composed pdefs, std:word partial apps, WBool/U8-curried Nat
    # functions, non-empty static vectors, and term-level shift counts.
    src = """
    import "std:word.muro"

    data Vec (A : Type) : Nat → Type where
      vnil  : Vec A 0
      vcons : Π (n : Nat) → A → Vec A n → Vec A (suc n)

    def mkEmptyOptVec : run internal Π (f : Nat → Nat) → Opt (Vec U8 (f 1)) :=
      λ (f : Nat → Nat) → wnone

    def add3 : run internal Π (a : Nat) → Π (b : Nat) → Π (c : Nat) → Nat :=
      λ (a : Nat) → λ (b : Nat) → λ (c : Nat) → plus a (plus b c)

    def addOneEta : run internal Π (n : Nat) → Nat := plus 1

    def composeNat : run internal Π (f : Nat → Nat) → Π (g : Nat → Nat) → Π (n : Nat) → Nat :=
      λ (f : Nat → Nat) → λ (g : Nat → Nat) → λ (n : Nat) → f (g n)

    def applyTwice : run internal Π (+ f : Nat → Nat) → Π (n : Nat) → Nat :=
      λ (+ f : Nat → Nat) → λ (n : Nat) → f (f n)

    def pickLen : run internal Π (b : WBool) → Π (n : Nat) → Nat :=
      λ (b : WBool) → λ (n : Nat) →
        match b motive (λ _ → Nat)
          | wtrue => plus n 2
          | wfalse => n

    def addU8Nat : run internal Π (x : U8) → Π (n : Nat) → Nat :=
      λ (x : U8) → λ (n : Nat) → plus (toNat x) n

    def mkEmptyOptVec2 : run internal Π (f : Nat → Nat → Nat) → Opt (Vec U8 (f 1 2)) :=
      λ (f : Nat → Nat → Nat) → wnone

    def shiftByFn : run internal Π (f : Nat → Nat) → Π (x : U8) → U8 :=
      λ (f : Nat → Nat) → λ (x : U8) → shli x (f 1)

    def vecLenFn : run internal Π (f : Nat → Nat) → Π (xs : Vec U8 (f 1)) → U8 :=
      λ (f : Nat → Nat) → λ (xs : Vec U8 (f 1)) →
        match xs motive (λ (k : Nat) → λ (_ : Vec U8 k) → U8)
          | vnil => toU8 0
          | vcons _ h _ => h

    def optVecLam : run Opt (Vec U8 2) := mkEmptyOptVec (λ (n : Nat) → plus 1 n)
    def optVecPlus : run Opt (Vec U8 2) := mkEmptyOptVec (plus 1)
    def optVecPred : run Opt (Vec U8 0) := mkEmptyOptVec pred
    def optVecAdd3 : run Opt (Vec U8 4) := mkEmptyOptVec2 (add3 1)
    def optVecEta : run Opt (Vec U8 2) := mkEmptyOptVec addOneEta
    def optVecCompose : run Opt (Vec U8 1) := mkEmptyOptVec (composeNat (plus 1) pred)
    def optVecTwice : run Opt (Vec U8 3) := mkEmptyOptVec (applyTwice (plus 1))
    def optVecTimes : run Opt (Vec U8 2) := mkEmptyOptVec (times 2)
    def optVecPickT : run Opt (Vec U8 3) := mkEmptyOptVec (pickLen wtrue)
    def optVecPickF : run Opt (Vec U8 1) := mkEmptyOptVec (pickLen wfalse)
    def optVecAddU8 : run Opt (Vec U8 3) := mkEmptyOptVec (addU8Nat (toU8 2))
    def headPlus1 : run Π (xs : Vec U8 2) → U8 := λ (xs : Vec U8 2) → vecLenFn (plus 1) xs
    def shlPlus1 : run Π (x : U8) → U8 := λ (x : U8) → shiftByFn (plus 1) x
    def shlPred : run Π (x : U8) → U8 := λ (x : U8) → shiftByFn pred x

    def p-lam : evidence {optVecLam ≡ wnone : Opt (Vec U8 2)} := refl
    def p-plus : evidence {optVecPlus ≡ wnone : Opt (Vec U8 2)} := refl
    def p-pred : evidence {optVecPred ≡ wnone : Opt (Vec U8 0)} := refl
    def p-add3 : evidence {optVecAdd3 ≡ wnone : Opt (Vec U8 4)} := refl
    def p-eta : evidence {optVecEta ≡ wnone : Opt (Vec U8 2)} := refl
    def p-comp : evidence {optVecCompose ≡ wnone : Opt (Vec U8 1)} := refl
    def p-twice : evidence {optVecTwice ≡ wnone : Opt (Vec U8 3)} := refl
    def p-times : evidence {optVecTimes ≡ wnone : Opt (Vec U8 2)} := refl
    def p-pickt : evidence {optVecPickT ≡ wnone : Opt (Vec U8 3)} := refl
    def p-pickf : evidence {optVecPickF ≡ wnone : Opt (Vec U8 1)} := refl
    def p-addu8 : evidence {optVecAddU8 ≡ wnone : Opt (Vec U8 3)} := refl
    def p-head : evidence {headPlus1 (vcons 1 (toU8 42) (vcons 0 (toU8 9) vnil)) ≡ toU8 42 : U8} := refl
    def p-shlp : evidence {shlPlus1 (toU8 3) ≡ toU8 12 : U8} := refl
    def p-shlr : evidence {shlPred (toU8 3) ≡ toU8 3 : U8} := refl
    """

    dir = tmp_dir()
    path = Path.join(dir, "pdef_nat_fn.muro")
    File.write!(path, src)
    assert :ok = Muro.check_file(path)
    v = render_file!(path)

    mod = Muro.EmitVerilogTest.PdefNatFnOracle
    {:ok, ex_src} = Muro.emit_file(path, mod)
    Code.eval_string(ex_src)
    net = VerilogSim.parse!(v)

    expected_widths = [
      {"optVecLam", 17},
      {"optVecPlus", 17},
      {"optVecPred", 2},
      {"optVecAdd3", 33},
      {"optVecEta", 17},
      {"optVecCompose", 9},
      {"optVecTwice", 25},
      {"optVecTimes", 17},
      {"optVecPickT", 25},
      {"optVecPickF", 9},
      {"optVecAddU8", 25}
    ]

    for {m, w} <- expected_widths do
      assert module_text!(v, m) =~ "output wire [#{w - 1}:0] muro_out"
      assert VerilogSim.eval_module!(net, m, %{}) == 0
    end

    assert VerilogSim.eval_module!(net, "headPlus1", %{"xs" => 0x2A09}) ==
             apply(mod, :headPlus1, [vec_ex([0x2A, 0x09])])

    for x <- [0, 3, 0x55, 0xFF] do
      assert VerilogSim.eval_module!(net, "shlPlus1", %{"x" => x}) == apply(mod, :shlPlus1, [x])
      assert VerilogSim.eval_module!(net, "shlPred", %{"x" => x}) == apply(mod, :shlPred, [x])
    end

    # Negative: currying a runtime wire into a Nat -> Nat function used for static length is refused.
    runtime_pdef_src = """
    data Vec (A : Type) : Nat → Type where
      vnil  : Vec A 0
      vcons : Π (n : Nat) → A → Vec A n → Vec A (suc n)

    def addU8Nat : run internal Π (x : U8) → Π (n : Nat) → Nat :=
      λ (x : U8) → λ (n : Nat) → plus (toNat x) n

    def mkEmptyOptVec : run internal Π (f : Nat → Nat) → Opt (Vec U8 (f 1)) :=
      λ (f : Nat → Nat) → wnone

    def badRuntimeLen : run Π (x : U8) → U8 :=
      λ (x : U8) →
        match (mkEmptyOptVec (addU8Nat x)) motive (λ _ → U8)
          | wsome _ => toU8 1
          | wnone => toU8 0
    """

    assert {:error, msg} = render_src("runtime_pdef_len", runtime_pdef_src)
    assert msg =~ "verilog:scope: run badRuntimeLen:"
  end

  test "constant dependent WBool, Opt, and Enum matches isolate untaken arm expected types while still validating untaken arms" do
    # Reported Bug 4 examples (depOpaque, depOptConst) plus symmetric wfalse, wnone,
    # untaken wnone with resolvable dependent motive, constant dependent Enum match,
    # and non-dependent opaque motive preserving expected type on untaken wnone.
    src = """
    def someZero : spec Opt U8 := wsome (toU8 0)

    data Color : Type where
      red   : Color
      green : Color
      blue  : Color

    def OpaqueU8 : spec Type :=
      match someZero motive (λ _ → Type)
        | wsome _ => U8
        | wnone => U32

    def OpaqueU32 : spec Type :=
      match someZero motive (λ _ → Type)
        | wsome _ => U32
        | wnone => U8

    def OpaqueOptU8 : spec Type :=
      match someZero motive (λ _ → Type)
        | wsome _ => Opt U8
        | wnone => U8

    def depOpaque : run Π (b : WBool) → Π (x : U32) → U32 :=
      λ (b : WBool) → λ (x : U32) →
        match wtrue motive (λ (c : WBool) → match c motive (λ _ → Type) | wtrue => U32 | wfalse => OpaqueU8)
          | wtrue => x
          | wfalse => (match b motive (λ _ → OpaqueU8) | wtrue => toU8 1 | wfalse => toU8 2)

    def depOpaqueFalse : run Π (b : WBool) → Π (x : U32) → U32 :=
      λ (b : WBool) → λ (x : U32) →
        match wfalse motive (λ (c : WBool) → match c motive (λ _ → Type) | wtrue => OpaqueU8 | wfalse => U32)
          | wtrue => (match b motive (λ _ → OpaqueU8) | wtrue => toU8 1 | wfalse => toU8 2)
          | wfalse => x

    def depWBoolUntakenNone : run Π (x : U32) → U32 :=
      λ (x : U32) →
        match wtrue motive (λ (c : WBool) → match c motive (λ _ → Type) | wtrue => U32 | wfalse => Opt U8)
          | wtrue => x
          | wfalse => wnone

    def depOptConst : run Π (b : WBool) → Π (x : U32) → U32 :=
      λ (b : WBool) → λ (x : U32) →
        match (wsome (toU8 1)) motive (λ (o : Opt U8) → match o motive (λ _ → Type) | wsome _ => U32 | wnone => U8)
          | wsome _ => x
          | wnone => (match b motive (λ _ → U8) | wtrue => toU8 1 | wfalse => toU8 2)

    def depOptOpaqueUntaken : run Π (b : WBool) → Π (x : U32) → U32 :=
      λ (b : WBool) → λ (x : U32) →
        match (wsome (toU8 1)) motive (λ (o : Opt U8) → match o motive (λ _ → Type) | wsome _ => U32 | wnone => OpaqueU8)
          | wsome _ => x
          | wnone => (match b motive (λ _ → OpaqueU8) | wtrue => toU8 1 | wfalse => toU8 2)

    def noneU8 : run internal Opt U8 := wnone

    def depOptNoneConst : run Π (b : WBool) → Π (x : U8) → U8 :=
      λ (b : WBool) → λ (x : U8) →
        match noneU8 motive (λ (o : Opt U8) → match o motive (λ _ → Type) | wsome _ => U32 | wnone => U8)
          | wsome _ => (match b motive (λ _ → U32) | wtrue => toU32 10 | wfalse => toU32 20)
          | wnone => x

    def depOptNoneUntakenOpt : run Π (x : U8) → U8 :=
      λ (x : U8) →
        match noneU8 motive (λ (o : Opt U8) → match o motive (λ _ → Type) | wsome _ => Opt U32 | wnone => U8)
          | wsome _ => wnone
          | wnone => x

    def depOptNoneOpaqueUntaken : run Π (b : WBool) → Π (x : U8) → U8 :=
      λ (b : WBool) → λ (x : U8) →
        match noneU8 motive (λ (o : Opt U8) → match o motive (λ _ → Type) | wsome _ => OpaqueU32 | wnone => U8)
          | wsome _ => (match b motive (λ _ → OpaqueU32) | wtrue => toU32 10 | wfalse => toU32 20)
          | wnone => x

    def depEnumConst : run Π (b : WBool) → Π (x : U32) → U32 :=
      λ (b : WBool) → λ (x : U32) →
        match red motive (λ (c : Color) → match c motive (λ _ → Type) | red => U32 | green => U8 | blue => OpaqueU8)
          | red => x
          | green => (match b motive (λ _ → U8) | wtrue => toU8 1 | wfalse => toU8 2)
          | blue => (match b motive (λ _ → OpaqueU8) | wtrue => toU8 3 | wfalse => toU8 4)

    def depEnumGreen : run Π (x : U8) → U8 :=
      λ (x : U8) →
        match green motive (λ (c : Color) → match c motive (λ _ → Type) | red => Opt U32 | green => U8 | blue => U64)
          | red => wnone
          | green => x
          | blue => toU64 7

    def nonDepOpaqueUntakenNone : run Π (x : U8) → Opt U8 :=
      λ (x : U8) →
        match wtrue motive (λ _ → OpaqueOptU8)
          | wtrue => wsome x
          | wfalse => wnone

    def nonDepOptOpaqueUntakenNone : run Π (x : U8) → Opt U8 :=
      λ (x : U8) →
        match (wsome x) motive (λ _ → OpaqueOptU8)
          | wsome v => wsome v
          | wnone => wnone

    def nonDepEnumOpaqueUntakenNone : run Π (x : U8) → Opt U8 :=
      λ (x : U8) →
        match red motive (λ _ → OpaqueOptU8)
          | red => wsome x
          | green => wnone
          | blue => wnone

    def p-dep-op-t : evidence {depOpaque wtrue (toU32 77) ≡ toU32 77 : U32} := refl
    def p-dep-op-f : evidence {depOpaque wfalse (toU32 77) ≡ toU32 77 : U32} := refl
    def p-dep-opf-t : evidence {depOpaqueFalse wtrue (toU32 88) ≡ toU32 88 : U32} := refl
    def p-dep-opf-f : evidence {depOpaqueFalse wfalse (toU32 88) ≡ toU32 88 : U32} := refl
    def p-dep-wn : evidence {depWBoolUntakenNone (toU32 55) ≡ toU32 55 : U32} := refl
    def p-dep-opt-t : evidence {depOptConst wtrue (toU32 99) ≡ toU32 99 : U32} := refl
    def p-dep-opt-f : evidence {depOptConst wfalse (toU32 99) ≡ toU32 99 : U32} := refl
    def p-dep-opt-op-t : evidence {depOptOpaqueUntaken wtrue (toU32 66) ≡ toU32 66 : U32} := refl
    def p-dep-opt-op-f : evidence {depOptOpaqueUntaken wfalse (toU32 66) ≡ toU32 66 : U32} := refl
    def p-dep-opt-n-t : evidence {depOptNoneConst wtrue (toU8 12) ≡ toU8 12 : U8} := refl
    def p-dep-opt-n-f : evidence {depOptNoneConst wfalse (toU8 12) ≡ toU8 12 : U8} := refl
    def p-dep-opt-no : evidence {depOptNoneUntakenOpt (toU8 34) ≡ toU8 34 : U8} := refl
    def p-dep-opt-nop-t : evidence {depOptNoneOpaqueUntaken wtrue (toU8 56) ≡ toU8 56 : U8} := refl
    def p-dep-opt-nop-f : evidence {depOptNoneOpaqueUntaken wfalse (toU8 56) ≡ toU8 56 : U8} := refl
    def p-dep-enum-t : evidence {depEnumConst wtrue (toU32 123) ≡ toU32 123 : U32} := refl
    def p-dep-enum-f : evidence {depEnumConst wfalse (toU32 123) ≡ toU32 123 : U32} := refl
    def p-dep-enum-g : evidence {depEnumGreen (toU8 45) ≡ toU8 45 : U8} := refl
    def p-nd-wbool : evidence {nonDepOpaqueUntakenNone (toU8 9) ≡ wsome (toU8 9) : Opt U8} := refl
    def p-nd-opt : evidence {nonDepOptOpaqueUntakenNone (toU8 9) ≡ wsome (toU8 9) : Opt U8} := refl
    def p-nd-enum : evidence {nonDepEnumOpaqueUntakenNone (toU8 9) ≡ wsome (toU8 9) : Opt U8} := refl
    """

    dir = tmp_dir()
    path = Path.join(dir, "dep_const_match.muro")
    File.write!(path, src)
    assert :ok = Muro.check_file(path)
    v = render_file!(path)
    net = VerilogSim.parse!(v)

    for bi <- [1, 0] do
      assert VerilogSim.eval_module!(net, "depOpaque", %{"b" => bi, "x" => 0x12345678}) ==
               0x12345678

      assert VerilogSim.eval_module!(net, "depOpaqueFalse", %{"b" => bi, "x" => 0x87654321}) ==
               0x87654321

      assert VerilogSim.eval_module!(net, "depOptConst", %{"b" => bi, "x" => 0xAABBCCDD}) ==
               0xAABBCCDD

      assert VerilogSim.eval_module!(net, "depOptOpaqueUntaken", %{"b" => bi, "x" => 0x11223344}) ==
               0x11223344

      assert VerilogSim.eval_module!(net, "depOptNoneConst", %{"b" => bi, "x" => 0x5A}) == 0x5A

      assert VerilogSim.eval_module!(net, "depOptNoneOpaqueUntaken", %{"b" => bi, "x" => 0xA5}) ==
               0xA5

      assert VerilogSim.eval_module!(net, "depEnumConst", %{"b" => bi, "x" => 0xCAFEBABE}) ==
               0xCAFEBABE
    end

    assert VerilogSim.eval_module!(net, "depWBoolUntakenNone", %{"x" => 55}) == 55
    assert VerilogSim.eval_module!(net, "depOptNoneUntakenOpt", %{"x" => 34}) == 34
    assert VerilogSim.eval_module!(net, "depEnumGreen", %{"x" => 45}) == 45

    for f <- ~w(nonDepOpaqueUntakenNone nonDepOptOpaqueUntakenNone nonDepEnumOpaqueUntakenNone) do
      assert VerilogSim.eval_module!(net, f, %{"x" => 9}) == (1 <<< 8 ||| 9)
    end

    # Negative: out-of-fragment terms hidden in untaken arms of constant dependent
    # WBool, Opt, and Enum matches must still be refused.
    bad_untaken_src = """
    data Color : Type where
      red   : Color
      green : Color

    def badWBoolUntaken : run Π (x : U32) → U32 :=
      λ (x : U32) →
        match wtrue motive (λ (c : WBool) → match c motive (λ _ → Type) | wtrue => U32 | wfalse => String)
          | wtrue => x
          | wfalse => "secret"

    def badOptUntaken : run Π (x : U32) → Π (a : U8) → Π (b : U8) → U32 :=
      λ (x : U32) → λ (a : U8) → λ (b : U8) →
        match (wsome (toU8 1)) motive (λ (o : Opt U8) → match o motive (λ _ → Type) | wsome _ => U32 | wnone => Opt U8)
          | wsome _ => x
          | wnone => divi a b

    def badEnumUntaken : run Π (x : U32) → U32 :=
      λ (x : U32) →
        match red motive (λ (c : Color) → match c motive (λ _ → Type) | red => U32 | green => F32)
          | red => x
          | green => f32 1.0
    """

    assert {:error, msg} = render_src("bad_untaken_dep", bad_untaken_src, explain: true)
    assert msg =~ "verilog:scope: run badWBoolUntaken:"
    assert msg =~ "String"
    assert msg =~ "verilog:scope: run badOptUntaken:"
    assert msg =~ "division"
    assert msg =~ "verilog:scope: run badEnumUntaken:"
    assert msg =~ "F32"
  end

  test "structurally recursive Nat-indexed type families unfold within bounds while non-decreasing and cyclic aliases stay refused" do
    # Nit 1: NestBox 0/1/2/3, NestBoxI64 preserving signedness, NestVec, NestOpt,
    # NestPair, accumulator-style WrapN, and mutually recursive EvenBox/OddBox.
    src = """
    data Vec (A : Type) : Nat → Type where
      vnil  : Vec A 0
      vcons : Π (n : Nat) → A → Vec A n → Vec A (suc n)

    data Box (A : Type) : Type where
      mkBox : Π (x : A) → Box A

    def NestBox : spec Π (n : Nat) → Type :=
      λ (n : Nat) →
        match n motive (λ _ → Type)
          | 0 => U8
          | suc m => Box (NestBox m)

    def NestBoxI64 : spec Π (n : Nat) → Type :=
      λ (n : Nat) →
        match n motive (λ _ → Type)
          | 0 => I64
          | suc m => Box (NestBoxI64 m)

    def NestVec : spec Π (n : Nat) → Type :=
      λ (n : Nat) →
        match n motive (λ _ → Type)
          | 0 => U8
          | suc m => Vec (NestVec m) 2

    def NestOpt : spec Π (n : Nat) → Type :=
      λ (n : Nat) →
        match n motive (λ _ → Type)
          | 0 => U8
          | suc m => Opt (NestOpt m)

    def NestPair : spec Π (n : Nat) → Type :=
      λ (n : Nat) →
        match n motive (λ _ → Type)
          | 0 => U8
          | suc m => (NestPair m × NestPair m)

    def WrapN : spec Π (n : Nat) → Π (A : Type) → Type :=
      λ (n : Nat) → λ (A : Type) →
        match n motive (λ _ → Type)
          | 0 => A
          | suc m => WrapN m (Box A)

    def unboxNest0 : run Π (x : NestBox 0) → U8 := λ (x : NestBox 0) → addi x (toU8 1)

    def unboxNest2 : run Π (b : NestBox 2) → U8 :=
      λ (b : NestBox 2) →
        match b motive (λ _ → U8)
          | mkBox b1 => (match b1 motive (λ _ → U8) | mkBox v => addi v (toU8 1))

    def unboxNestPlus : run Π (b : NestBox (plus 1 1)) → U8 :=
      λ (b : NestBox (plus 1 1)) →
        match b motive (λ _ → U8)
          | mkBox b1 => (match b1 motive (λ _ → U8) | mkBox v => addi v (toU8 2))

    def unboxNestI64 : run Π (b : NestBoxI64 2) → I64 :=
      λ (b : NestBoxI64 2) →
        match b motive (λ _ → I64)
          | mkBox b1 => (match b1 motive (λ _ → I64) | mkBox v => shri v 1)

    def idNestVec2 : run Π (v : NestVec 2) → NestVec 2 := λ (v : NestVec 2) → v
    def idNestOpt2 : run Π (o : NestOpt 2) → NestOpt 2 := λ (o : NestOpt 2) → o

    def sumNestPair2 : run Π (p : NestPair 2) → U8 :=
      λ (p : NestPair 2) →
        let (l, r) = p in
          let (a, b) = l in
            let (c, d) = r in
              addi (addi a b) (addi c d)

    def unboxWrapN : run Π (w : WrapN 2 U8) → U8 :=
      λ (w : WrapN 2 U8) →
        match w motive (λ _ → U8)
          | mkBox b1 => (match b1 motive (λ _ → U8) | mkBox v => addi v (toU8 5))

    def p-nb2 : evidence {unboxNest2 (mkBox (mkBox (toU8 41))) ≡ toU8 42 : U8} := refl
    def p-nbp : evidence {unboxNestPlus (mkBox (mkBox (toU8 40))) ≡ toU8 42 : U8} := refl
    def p-nbi-neg1 : evidence {unboxNestI64 (mkBox (mkBox (toI64 18446744073709551615))) ≡ toI64 18446744073709551615 : I64} := refl
    def p-nbi-min : evidence {unboxNestI64 (mkBox (mkBox (toI64 9223372036854775808))) ≡ toI64 13835058055282163712 : I64} := refl
    def p-nbi-max : evidence {unboxNestI64 (mkBox (mkBox (toI64 9223372036854775807))) ≡ toI64 4611686018427387903 : I64} := refl
    def p-np2 : evidence {sumNestPair2 ((toU8 1, toU8 2), (toU8 3, toU8 4)) ≡ toU8 10 : U8} := refl
    def p-wn2 : evidence {unboxWrapN (mkBox (mkBox (toU8 10))) ≡ toU8 15 : U8} := refl
    """

    dir = tmp_dir()
    path = Path.join(dir, "rec_nat_type_family.muro")
    File.write!(path, src)
    assert :ok = Muro.check_file(path)
    v = render_file!(path)
    net = VerilogSim.parse!(v)

    refute module_text!(v, "unboxNestI64") =~ "{1'b0,"
    assert module_text!(v, "idNestVec2") =~ "output wire [31:0] muro_out"
    assert module_text!(v, "idNestOpt2") =~ "output wire [9:0] muro_out"

    assert VerilogSim.eval_module!(net, "unboxNest0", %{"x" => 41}) == 42
    assert VerilogSim.eval_module!(net, "unboxNest2", %{"b" => 41}) == 42
    assert VerilogSim.eval_module!(net, "unboxNestPlus", %{"b" => 40}) == 42
    assert VerilogSim.eval_module!(net, "unboxNestI64", %{"b" => @u64_max}) == @u64_max
    assert VerilogSim.eval_module!(net, "unboxNestI64", %{"b" => @i64_min}) == 0xC000000000000000
    assert VerilogSim.eval_module!(net, "unboxNestI64", %{"b" => @i64_max}) == 0x3FFFFFFFFFFFFFFF
    assert VerilogSim.eval_module!(net, "idNestVec2", %{"v" => 0x01020304}) == 0x01020304
    assert VerilogSim.eval_module!(net, "idNestOpt2", %{"o" => 0x3AB}) == 0x3AB
    assert VerilogSim.eval_module!(net, "sumNestPair2", %{"p" => 0x01020304}) == 10
    assert VerilogSim.eval_module!(net, "unboxWrapN", %{"w" => 10}) == 15

    # Negative: non-decreasing, increasing, 0-arg cyclic, mutually cyclic,
    # recursive-data-via-family, and fuel-exceeding type aliases must all be refused cleanly.
    bad_families_src = """
    data Box (A : Type) : Type where
      mkBox : Π (x : A) → Box A

    def NonDec : spec Π (n : Nat) → Type :=
      λ (n : Nat) → Box (NonDec n)

    def Growing : spec Π (n : Nat) → Type :=
      λ (n : Nat) → Box (Growing (suc n))

    def ZeroLoop : spec Type := Box ZeroLoop

    def Ping : spec Type := Box Pong
    def Pong : spec Type := Box Ping

    def NestBox : spec Π (n : Nat) → Type :=
      λ (n : Nat) →
        match n motive (λ _ → Type)
          | 0 => U8
          | suc m => Box (NestBox m)

    def NestBad : spec Π (n : Nat) → Type :=
      λ (n : Nat) →
        match n motive (λ _ → Type)
          | 0 => BadViaFam
          | suc m => Box (NestBad m)

    data BadViaFam : Type where
      mkBVF : Π (x : NestBad 1) → BadViaFam

    def useNonDec : run Π (x : NonDec 2) → U8 := λ (_ : NonDec 2) → toU8 0
    def useGrowing : run Π (x : Growing 1) → U8 := λ (_ : Growing 1) → toU8 0
    def useZeroLoop : run Π (x : ZeroLoop) → U8 := λ (_ : ZeroLoop) → toU8 0
    def usePing : run Π (x : Ping) → U8 := λ (_ : Ping) → toU8 0
    def useBadViaFam : run Π (x : BadViaFam) → U8 := λ (_ : BadViaFam) → toU8 0
    def useTooDeep : run Π (x : NestBox 2000) → U8 := λ (_ : NestBox 2000) → toU8 0
    """

    assert {:ok, bf_book} = Muro.Parser.parse(bad_families_src)
    assert {:error, msg} = Verilog.render(bf_book, "bad_families", explain: true)
    assert msg =~ "verilog:scope: run useNonDec:"
    assert msg =~ "verilog:scope: run useGrowing:"
    assert msg =~ "verilog:scope: run useZeroLoop:"
    assert msg =~ "verilog:scope: run usePing:"
    assert msg =~ "verilog:scope: run useBadViaFam:"
    assert msg =~ "recursive"
    assert msg =~ "verilog:scope: run useTooDeep:"
    assert msg =~ "exceeded type resolution limit"
  end

  # ---------------------------------------------------------------------
  # External simulator oracle.
  # CI sets MURO_REQUIRE_VERILOG and installs iverilog, vvp, verilator,
  # and yosys, so a missing tool fails this test. Without that variable
  # each tool runs only when it is on PATH.
  # ---------------------------------------------------------------------

  test "external Verilog simulator and Yosys synthesis check when installed" do
    iverilog = System.find_executable("iverilog")
    vvp = System.find_executable("vvp")
    verilator = System.find_executable("verilator")
    yosys = System.find_executable("yosys")

    if System.get_env("MURO_REQUIRE_VERILOG") == "1" do
      missing =
        [{"iverilog", iverilog}, {"vvp", vvp}, {"verilator", verilator}, {"yosys", yosys}]
        |> Enum.filter(fn {_name, bin} -> is_nil(bin) end)
        |> Enum.map_join(", ", &elem(&1, 0))

      if missing != "" do
        flunk("MURO_REQUIRE_VERILOG=1 but missing on PATH: #{missing}")
      end
    end

    if iverilog && vvp do
      {alu_v, alu_ir} =
        compile_file_for_oracle!("examples/verilog_alu.muro", closures: true, type_params: true)

      run_iverilog_alu_oracle!(iverilog, vvp, alu_v, alu_ir)

      gpu_v = render_file!("test/fixtures/verilog/gpu_fold.muro")

      {:ok, gpu_ex} =
        Muro.emit_file(
          "test/fixtures/verilog/gpu_fold.muro",
          Muro.EmitVerilogTest.GpuFoldIverilogOracle
        )

      Code.eval_string(gpu_ex)
      run_iverilog_gpu_oracle!(iverilog, vvp, gpu_v, Muro.EmitVerilogTest.GpuFoldIverilogOracle)

      {ext_v, ext_ir} = compile_extended_rtl_book!()
      run_iverilog_extended_oracle!(iverilog, vvp, ext_v, ext_ir)

      reg_v = compile_regression_rtl_book!()
      run_iverilog_regression_oracle!(iverilog, vvp, reg_v)
    end

    if verilator do
      {ext_v, _ext_ir} = compile_extended_rtl_book!()
      reg_v = compile_regression_rtl_book!()

      # One book is one file of several top-level modules. DECLFILENAME and
      # MULTITOP are fatal on that shape. Other -Wall warnings stay fatal.
      # `regression_rtl.v` intentionally exercises constant shifts (`shri x 1`,
      # `shli x 3`) and vector tail/empty projections whose discarded bits are unused.
      rtl_files = [
        {"verilog_alu.v", render_file!("examples/verilog_alu.muro"), []},
        {"gpu_fold.v", render_file!("test/fixtures/verilog/gpu_fold.muro"), []},
        {"extended_rtl.v", ext_v, []},
        {"regression_rtl.v", reg_v, ["-Wno-UNUSEDSIGNAL"]}
      ]

      for {fname, src, extra_flags} <- rtl_files do
        dir = tmp_dir()
        vfile = Path.join(dir, fname)
        File.write!(vfile, src)

        {out, status} =
          System.cmd(
            verilator,
            ["--lint-only", "-Wall", "-Wno-DECLFILENAME", "-Wno-MULTITOP"] ++
              extra_flags ++ [vfile],
            stderr_to_stdout: true
          )

        assert status == 0, "verilator lint failed on #{fname}:\n#{out}"
      end
    end

    if yosys do
      {ext_v, _ext_ir} = compile_extended_rtl_book!()
      reg_v = compile_regression_rtl_book!()

      # Full `synth` on `verilog_alu.v` and `gpu_fold.v`; `synth -noabc` on
      # `extended_rtl.v` so 128-bit `cmulI` and 64-bit `cmul64` run full
      # techmap and `check -assert` without spending minutes inside `abc`.
      yosys_jobs = [
        {"verilog_alu.v", render_file!("examples/verilog_alu.muro"),
         "hierarchy -check; proc; synth"},
        {"gpu_fold.v", render_file!("test/fixtures/verilog/gpu_fold.muro"),
         "hierarchy -check; proc; synth"},
        {"extended_rtl.v", ext_v, "hierarchy -check; proc; synth -noabc; check -assert"},
        {"regression_rtl.v", reg_v, "hierarchy -check; proc; synth; check -assert"}
      ]

      for {fname, src, script} <- yosys_jobs do
        dir = tmp_dir()
        vfile = Path.join(dir, fname)
        File.write!(vfile, src)

        {out, status} =
          System.cmd(
            yosys,
            ["-q", "-p", "read_verilog #{vfile}; #{script}"],
            stderr_to_stdout: true
          )

        assert status == 0, "yosys synth failed on #{fname}:\n#{out}"
        refute out =~ ~r/latch/i, "yosys inferred a latch on #{fname}:\n#{out}"
      end
    end
  end

  # ---------------------------------------------------------------------
  # Named refusals for everything outside Slice 1
  # ---------------------------------------------------------------------

  test "F32 and Tensor are refused by name" do
    assert {:error, msg} =
             render_src("f32_ty", "def f : run Π (x : F32) → F32 := λ (x : F32) → x\n")

    assert msg =~ "verilog:scope: run f:"
    assert msg =~ "F32"

    assert {:error, msg} =
             render_src(
               "f32_op",
               "def f : run Π (x : U32) → WBool := λ (_ : U32) → flt (f32 1.0) (f32 2.0)\n"
             )

    assert msg =~ "verilog:scope: run f:"
    assert msg =~ "F32"

    assert {:error, msg} =
             render_src(
               "tensor",
               "def t : run Tensor I64 (toI64 2) := packI (toI64 1) (toI64 2)\n"
             )

    assert msg =~ "verilog:scope: run t:"
    assert msg =~ "Tensor"
  end

  test "String, Bytes, and Slice are refused by name" do
    assert {:error, msg} = render_src("str_ty", ~s|def s : run String := "hi"\n|)
    assert msg =~ "verilog:scope: run s:"
    assert msg =~ "String"

    assert {:error, msg} = render_src("str_eq", ~s|def s : run WBool := strEq "a" "b"\n|)
    assert msg =~ "verilog:scope: run s:"
    assert msg =~ "String"

    assert {:error, msg} = render_src("byt_ty", ~s|def b : run Bytes := b"abc"\n|)
    assert msg =~ "verilog:scope: run b:"
    assert msg =~ "Bytes"

    assert {:error, msg} =
             render_src(
               "slc_ty",
               "def n : run Π (s : Slice) → U64 := λ (s : Slice) → sliceLen s\n"
             )

    assert msg =~ "verilog:scope: run n:"
    assert msg =~ "Slice"

    assert {:error, msg} =
             render_src("bcat", ~s|def n : run U64 := bytesLen (bytesCat b"a" b"b")\n|)

    assert msg =~ "verilog:scope: run n:"
    assert msg =~ "Bytes/Slice"
  end

  test "Nat, Unit, Atom, Stream, and open toNat are refused by name" do
    assert {:error, msg} =
             render_src("nat_p", "def n : run Π (x : Nat) → U8 := λ (_ : Nat) → toU8 0\n")

    assert msg =~ "verilog:scope: run n:"
    assert msg =~ "Nat"

    assert {:error, msg} = render_src("unit_r", "def u : run Unit := tt\n")
    assert msg =~ "verilog:scope: run u:"
    assert msg =~ "Unit"

    assert {:error, msg} = render_src("atom_r", "def a : run Atom := :ok\n")
    assert msg =~ "verilog:scope: run a:"
    assert msg =~ "Atom"

    assert {:error, msg} =
             render_src(
               "stream_r",
               "def s : run Stream U8 := unfold (toU8 0) (λ (+ x : U8) → (x, x))\n"
             )

    assert msg =~ "verilog:scope: run s:"
    assert msg =~ "Stream"

    assert {:error, msg} =
             render_src(
               "open_tonat",
               """
               def bit : run Π (x : U8) → U8 :=
                 λ (x : U8) →
                   match (toNat x) motive (λ _ → U8)
                     | 0 => toU8 0
                     | suc _ => toU8 1
               """
             )

    assert msg =~ "verilog:scope: run bit:"
    assert msg =~ "toNat"
  end

  test "heap allocation (recursive data and multi-constructor payload data) is refused by name" do
    assert {:error, msg} =
             render_src(
               "rec_data",
               """
               data Chain : Type where
                 link : Π (n : U8) → Π (next : Chain) → Chain

               def head : run Π (c : Chain) → U8 :=
                 λ (c : Chain) →
                   match c motive (λ _ → U8)
                     | link n _ => n
               """
             )

    assert msg =~ "verilog:scope: run head:"
    assert msg =~ "recursive"
    assert msg =~ "heap allocation"

    assert {:error, msg} =
             render_src(
               "list_data",
               """
               import "std:list.muro"

               def isEmpty : run Π (xs : List U8) → WBool :=
                 λ (xs : List U8) →
                   match xs motive (λ _ → WBool)
                     | nil => wtrue
                     | cons _ _ => wfalse
               """
             )

    assert msg =~ "verilog:scope: run isEmpty:"
    assert msg =~ "recursive"
    assert msg =~ "heap allocation"

    assert {:error, msg} =
             render_src(
               "sum_data",
               """
               data Msg : Type where
                 ping : Π (n : U8) → Msg
                 pong : Π (n : U32) → Msg

               def tag : run Π (m : Msg) → U8 :=
                 λ (m : Msg) →
                   match m motive (λ _ → U8)
                     | ping n => n
                     | pong _ => toU8 0
               """
             )

    assert msg =~ "verilog:scope: run tag:"
    assert msg =~ "2 constructors with fields"
    assert msg =~ "heap allocation"
  end

  test "closures are refused by name" do
    assert {:error, msg} =
             render_src(
               "ho_param",
               """
               def apply : run Π (f : U8 → U8) → Π (x : U8) → U8 :=
                 λ (f : U8 → U8) → λ (x : U8) → f x
               """
             )

    assert msg =~ "verilog:scope: run apply:"
    assert msg =~ "closures"

    assert {:error, msg} =
             render_src(
               "ho_pair",
               """
               def makeAdderPair : run Π (+ x : U8) → (U8 × (U8 → U8)) :=
                 λ (+ x : U8) → (x, λ (y : U8) → addi x y)
               """
             )

    assert msg =~ "verilog:scope: run makeAdderPair:"
    assert msg =~ "closures"

    assert {:error, msg} =
             render_src(
               "ho_branch",
               """
               def pickFn : run Π (b : WBool) → Π (x : U8) → U8 :=
                 λ (b : WBool) → λ (x : U8) →
                   (match b motive (λ _ → U8 → U8)
                     | wtrue => λ (y : U8) → addi y (toU8 1)
                     | wfalse => λ (y : U8) → subi y (toU8 1)) x
               """
             )

    assert msg =~ "verilog:scope: run pickFn:"
    assert msg =~ "closures"
  end

  test "unbounded or data-dependent recursion is refused by name" do
    assert {:error, msg} =
             render_src(
               "data_rec",
               """
               def down : run internal Π (n : Nat) → U8 :=
                 λ (n : Nat) →
                   match n motive (λ _ → U8)
                     | 0 => toU8 0
                     | suc m => addi (toU8 1) (down m)

               def loop : run Π (x : U8) → U8 :=
                 λ (x : U8) → down (toNat x)
               """
             )

    assert msg =~ "verilog:scope: run loop:"
    assert msg =~ "toNat"

    assert {:error, msg} =
             render_src(
               "nonstatic_vec",
               """
               data Vec (A : Type) : Nat → Type where
                 vnil  : Vec A 0
                 vcons : Π (n : Nat) → A → Vec A n → Vec A (suc n)

               def openSum : run Π (- n : Nat) → Π (xs : Vec U32 n) → U32 :=
                 λ (- n : Nat) → λ (xs : Vec U32 n) →
                   match xs motive (λ (k : Nat) → λ (_ : Vec U32 k) → U32)
                     | vnil => toU32 0
                     | vcons m x xs1 => addi x (openSum m xs1)
               """
             )

    assert msg =~ "verilog:scope: run openSum:"
    assert msg =~ "non-static vector length"
  end

  test "variable division and remainder are refused by name" do
    assert {:error, msg} =
             render_src(
               "div_var",
               "def d : run Π (x : U32) → Π (y : U32) → Opt U32 := λ (x : U32) → λ (y : U32) → divi x y\n"
             )

    assert msg ==
             "verilog:scope: run d: variable U32 division (divi) is outside the Verilog fragment"

    assert {:error, msg} =
             render_src(
               "rem_var",
               "def r : run Π (x : I64) → Π (y : I64) → Opt I64 := λ (x : I64) → λ (y : I64) → remi x y\n"
             )

    assert msg ==
             "verilog:scope: run r: variable I64 remainder (remi) is outside the Verilog fragment"

    assert {:error, msg} =
             render_src(
               "div_const",
               "def d : run Π (x : U32) → Opt U32 := λ (x : U32) → divi x (toU32 3)\n"
             )

    assert msg == "verilog:scope: run d: U32 division (divi) is outside the Verilog fragment"

    assert {:error, msg} =
             render_src(
               "rem_const",
               "def r : run Π (x : U8) → Opt U8 := λ (x : U8) → remi x (toU8 3)\n"
             )

    assert msg == "verilog:scope: run r: U8 remainder (remi) is outside the Verilog fragment"
  end

  test "closed divi and remi fold to Opt constants, and INT64_MIN / -1 is wnone" do
    src = """
    def q32 : run Opt U32 := divi (toU32 10) (toU32 3)
    def r32 : run Opt U32 := remi (toU32 10) (toU32 3)
    def qz : run Opt U8 := divi (toU8 7) (toU8 0)
    def rz : run Opt U8 := remi (toU8 7) (toU8 0)
    def qmin : run Opt I64 := divi (toI64 9223372036854775808) (toI64 18446744073709551615)
    def rmin : run Opt I64 := remi (toI64 9223372036854775808) (toI64 18446744073709551615)
    def qok : run Opt I64 := divi (toI64 10) (toI64 3)
    def rok : run Opt I64 := remi (toI64 10) (toI64 3)
    def qneg : run Opt I64 := divi (toI64 18446744073709551613) (toI64 2)
    def rneg : run Opt I64 := remi (toI64 18446744073709551613) (toI64 2)
    """

    {verilog, ir_funs} = compile_for_oracle!("closed_div", src)

    for name <- ~w(q32 r32 qz rz qmin rmin qok rok qneg rneg) do
      assert_oracle(verilog, ir_funs, name, [[]])
      refute module_text!(verilog, name) =~ ~r{[/%]}
    end

    # 10 / 3 = 3 and 10 rem 3 = 1, each a wsome constant. No divider is emitted.
    assert module_text!(verilog, "q32") =~ "assign muro__w0 = {1'b1, 32'h00000003};"
    assert module_text!(verilog, "r32") =~ "assign muro__w0 = {1'b1, 32'h00000001};"
    assert module_text!(verilog, "qz") =~ "assign muro_out = 9'h000;"
    assert module_text!(verilog, "rz") =~ "assign muro_out = 9'h000;"
    # INT64_MIN / -1 and the matching remainder are wnone (all zeros).
    assert module_text!(verilog, "qmin") =~ "assign muro_out = 65'h00000000000000000;"
    assert module_text!(verilog, "rmin") =~ "assign muro_out = 65'h00000000000000000;"
    assert module_text!(verilog, "qok") =~ "assign muro__w0 = {1'b1, 64'h0000000000000003};"
    assert module_text!(verilog, "rok") =~ "assign muro__w0 = {1'b1, 64'h0000000000000001};"
    # -3 / 2 truncates toward zero to -1, and the remainder is -1.
    assert module_text!(verilog, "qneg") =~ "assign muro__w0 = {1'b1, 64'hffffffffffffffff};"
    assert module_text!(verilog, "rneg") =~ "assign muro__w0 = {1'b1, 64'hffffffffffffffff};"

    assert {:ok, :none} = IR.Eval.call(ir_funs, "qmin", [])
    assert {:ok, :none} = IR.Eval.call(ir_funs, "rmin", [])
  end

  test "books with no exported runs or with may fail are refused" do
    assert {:error, msg} =
             render_src(
               "internal_only",
               "def helper : run internal Π (x : U8) → U8 := λ (x : U8) → x\n"
             )

    assert msg == "verilog:scope: internal_only.muro has no exported run to emit"

    assert {:error, msg} = render_file("examples/may-fail-free.muro")
    assert msg =~ "c:mayfail"
  end

  # ---------------------------------------------------------------------
  # CLI, Mix task, and --explain
  # ---------------------------------------------------------------------

  test "--explain lists every refused run in book order and writes no file" do
    dir = tmp_dir()
    path = Path.join(dir, "mixed.muro")

    File.write!(path, """
    def okRun : run Π (x : U8) → U8 := λ (x : U8) → addi x (toU8 1)
    def badF32 : run Π (x : F32) → F32 := λ (x : F32) → x
    def badStr : run String := "hello"
    def badDiv : run Π (x : U32) → Π (y : U32) → Opt U32 := λ (x : U32) → λ (y : U32) → divi x y
    """)

    first_only =
      "verilog:scope: run badF32: parameter x uses F32, which is outside the Verilog fragment"

    all_three =
      Enum.join(
        [
          first_only,
          "verilog:scope: run badStr: result uses String, which is outside the Verilog fragment",
          "verilog:scope: run badDiv: variable U32 division (divi) is outside the Verilog fragment"
        ],
        "\n"
      )

    assert {:error, ^first_only} = Muro.emit_verilog(path)
    refute File.exists?(Path.join(dir, "mixed.v"))

    assert {:error, ^all_three} = Muro.emit_verilog(path, explain: true)
    refute File.exists?(Path.join(dir, "mixed.v"))

    assert {:raise, "", ^all_three} =
             Muro.CLI.Emit.run([path, "--backend", "verilog", "--explain"])

    assert_raise Mix.Error, all_three, fn ->
      Mix.Tasks.Muro.Emit.run([path, "--backend", "verilog", "--explain"])
    end

    refute File.exists?(Path.join(dir, "mixed.v"))
  end

  test "CLI and mix muro.emit --backend verilog write <stem>.v and --explain emits identical bytes on accepted books" do
    dir = tmp_dir()
    path = Path.join(dir, "alu.muro")
    File.cp!("examples/verilog_alu.muro", path)

    assert {:ok, out, ""} = Muro.CLI.Emit.run([path, "--backend", "verilog"])
    vfile = Path.join(dir, "alu.v")
    assert out == vfile <> "\n"
    plain = File.read!(vfile)
    assert plain =~ "module alu32 ("

    assert {:ok, out2, ""} = Muro.CLI.Emit.run([path, "--backend", "verilog", "--explain"])
    assert out2 == vfile <> "\n"
    assert File.read!(vfile) == plain

    File.rm!(vfile)

    mix_out =
      capture_io(fn ->
        Mix.Tasks.Muro.Emit.run([path, "--backend", "verilog"])
      end)

    assert mix_out == vfile <> "\n"
    assert File.read!(vfile) == plain
  end

  # ---------------------------------------------------------------------
  # Helpers and independent Verilog-2001 combinational netlist evaluator
  # ---------------------------------------------------------------------

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_verilog_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end

  defp render_file!(path) do
    assert {:ok, src} = render_file(path)
    src
  end

  defp render_file(path, opts \\ []) do
    with {:ok, book} <- Load.file(path, []) do
      erased = book |> Prelude.for_emit() |> Grade.erase_book()
      stem = Path.basename(path, ".muro")
      Verilog.render(erased, stem, Keyword.put(opts, :entry, path))
    end
  end

  defp module_text!(src, mod) do
    case Regex.run(~r/module #{mod} \(.*?endmodule/s, src) do
      [text] -> text
      _ -> flunk("missing module #{mod}")
    end
  end

  defp render_src!(stem, src, opts \\ []) do
    assert {:ok, out} = render_src(stem, src, opts)
    out
  end

  defp render_src(stem, src, opts \\ []) do
    dir = tmp_dir()
    path = Path.join(dir, stem <> ".muro")
    File.write!(path, src)
    render_file(path, opts)
  end

  defp compile_for_oracle!(stem, src, ir_opts \\ []) do
    dir = tmp_dir()
    path = Path.join(dir, stem <> ".muro")
    File.write!(path, src)
    compile_file_for_oracle!(path, ir_opts)
  end

  defp compile_file_for_oracle!(path, ir_opts) do
    assert {:ok, book} = Load.file(path, [])
    erased = book |> Prelude.for_emit() |> Grade.erase_book()
    stem = Path.basename(path, ".muro")
    assert {:ok, verilog} = Verilog.render(erased, stem, entry: path)
    assert {:ok, ir_funs} = IR.elaborate(erased, ir_opts)
    {verilog, ir_funs}
  end

  defp vec_ex(vals) do
    vals
    |> Enum.reverse()
    |> Enum.with_index()
    |> Enum.reduce(:vnil, fn {x, tail_len}, tail ->
      {:vcons, tail_len, x, tail}
    end)
  end

  defp assert_elixir_oracle(verilog, ex_mod, fun, arg_cases, arg_specs, ret_spec) do
    netlist = VerilogSim.parse!(verilog)
    mod_name = Atom.to_string(fun)
    mod = Map.fetch!(netlist, mod_name)

    for args <- arg_cases do
      ex_val = apply(ex_mod, fun, args)

      in_map =
        mod.inputs
        |> Enum.zip(Enum.zip(args, arg_specs))
        |> Map.new(fn {{pname, _pw}, {val, spec}} ->
          {pname, pack_ex_val(val, spec)}
        end)

      got_bits = VerilogSim.eval_module!(netlist, mod_name, in_map)
      exp_bits = pack_ex_val(ex_val, ret_spec)

      assert got_bits == exp_bits,
             "mismatch in #{mod_name} on args #{inspect(args)}: verilog=0x#{Integer.to_string(got_bits, 16)} elixir=0x#{Integer.to_string(exp_bits, 16)}"
    end
  end

  defp pack_ex_val(n, :u8), do: n &&& 0xFF
  defp pack_ex_val(n, :u32), do: n &&& 0xFFFFFFFF
  defp pack_ex_val(:vnil, {:vec, _}), do: 0

  defp pack_ex_val({:vcons, _n, x, tail}, {:vec, elem_spec}) do
    elems = flatten_ex_vec({:vcons, 0, x, tail})
    ew = if elem_spec == :u8, do: 8, else: 32

    Enum.reduce(elems, 0, fn e, acc ->
      acc <<< ew ||| pack_ex_val(e, elem_spec)
    end)
  end

  defp flatten_ex_vec(:vnil), do: []
  defp flatten_ex_vec({:vcons, _n, x, tail}), do: [x | flatten_ex_vec(tail)]

  defp vec_ir(vals, kind) do
    vals
    |> Enum.reverse()
    |> Enum.with_index()
    |> Enum.reduce({:con, "Vec", "vnil", []}, fn {x, tail_len}, tail ->
      {:con, "Vec", "vcons", [{:nat, tail_len}, {:word, kind, x}, tail]}
    end)
  end

  # Compare Muro.IR.Eval against the parsed Verilog netlist on every input tuple.
  defp assert_oracle(verilog, ir_funs, fun_name, arg_cases, mod_name \\ nil) do
    mod_name = mod_name || fun_name
    netlist = VerilogSim.parse!(verilog)
    mod = Map.fetch!(netlist, mod_name)

    for args <- arg_cases do
      assert {:ok, ir_val} = IR.Eval.call(ir_funs, fun_name, args)

      in_map =
        mod.inputs
        |> Enum.zip(args)
        |> Map.new(fn {{pname, pwidth}, val} ->
          packed = pack_ir_val(val, pwidth, netlist)
          {pname, packed}
        end)

      got_bits = VerilogSim.eval_module!(netlist, mod_name, in_map)
      exp_bits = pack_ir_val(ir_val, mod.out_width, netlist)

      assert got_bits == exp_bits,
             "mismatch in #{fun_name} on args #{inspect(args)}: verilog=0x#{Integer.to_string(got_bits, 16)} ir=0x#{Integer.to_string(exp_bits, 16)}"
    end
  end

  defp pack_ir_val(true, 1, _), do: 1
  defp pack_ir_val(false, 1, _), do: 0
  defp pack_ir_val({:word, _k, n}, w, _), do: n &&& (1 <<< w) - 1
  defp pack_ir_val(:none, w, _), do: 0 &&& (1 <<< w) - 1

  defp pack_ir_val({:some, inner}, w, netlist) do
    pw = w - 1
    1 <<< pw ||| pack_ir_val(inner, pw, netlist)
  end

  defp pack_ir_val({:pair, a, b}, w, netlist) do
    wa = infer_ir_width(a)
    wb = w - wa
    pack_ir_val(a, wa, netlist) <<< wb ||| pack_ir_val(b, wb, netlist)
  end

  defp pack_ir_val({:con, "AluOp", c, []}, _w, _) do
    Enum.find_index(~w(opAdd opSub opAnd opXor opShl opShr), &(&1 == c))
  end

  defp pack_ir_val({:con, "Color", c, []}, _w, _) do
    Enum.find_index(~w(red green blue), &(&1 == c))
  end

  defp pack_ir_val({:con, "Solo", "only", []}, 1, _), do: 0

  defp pack_ir_val({:con, "Vec", "vnil", []}, 1, _), do: 0

  defp pack_ir_val({:con, "Vec", "vcons", _} = v, w, netlist) do
    elems = flatten_vec(v)
    ew = div(w, length(elems))
    Enum.reduce(elems, 0, fn e, acc -> acc <<< ew ||| pack_ir_val(e, ew, netlist) end)
  end

  defp pack_ir_val({:con, "EVec", "enil", []}, 1, _), do: 0

  defp pack_ir_val({:con, "EVec", "econs", _} = v, w, netlist) do
    elems = flatten_evec(v)
    ew = div(w, length(elems))
    Enum.reduce(elems, 0, fn e, acc -> acc <<< ew ||| pack_ir_val(e, ew, netlist) end)
  end

  defp pack_ir_val({:con, _data, _ctor, fields}, _w, netlist) do
    Enum.reduce(fields, 0, fn f, acc ->
      fw = infer_ir_width(f)
      acc <<< fw ||| pack_ir_val(f, fw, netlist)
    end)
  end

  defp infer_ir_width(true), do: 1
  defp infer_ir_width(false), do: 1
  defp infer_ir_width({:word, :u8, _}), do: 8
  defp infer_ir_width({:word, :u32, _}), do: 32
  defp infer_ir_width({:word, :u64, _}), do: 64
  defp infer_ir_width({:word, :i64, _}), do: 64
  defp infer_ir_width({:con, "Color", _, []}), do: 2
  defp infer_ir_width({:con, "AluOp", _, []}), do: 3
  defp infer_ir_width({:con, "Solo", _, []}), do: 1
  defp infer_ir_width({:pair, a, b}), do: infer_ir_width(a) + infer_ir_width(b)

  defp flatten_vec({:con, "Vec", "vnil", []}), do: []
  defp flatten_vec({:con, "Vec", "vcons", [_n, x, tl]}), do: [x | flatten_vec(tl)]

  defp flatten_evec({:con, "EVec", "enil", []}), do: []
  defp flatten_evec({:con, "EVec", "econs", [x, tl]}), do: [x | flatten_evec(tl)]

  defp compile_extended_rtl_book! do
    src = """
    data Vec (A : Type) : Nat → Type where
      vnil  : Vec A 0
      vcons : Π (n : Nat) → A → Vec A n → Vec A (suc n)

    def caddI  : run Π (a : I64) → Π (b : I64) → Opt I64 := λ (a : I64) → λ (b : I64) → addc a b
    def csubI  : run Π (a : I64) → Π (b : I64) → Opt I64 := λ (a : I64) → λ (b : I64) → subc a b
    def cmulI  : run Π (a : I64) → Π (b : I64) → Opt I64 := λ (a : I64) → λ (b : I64) → mulc a b
    def cadd64 : run Π (a : U64) → Π (b : U64) → Opt U64 := λ (a : U64) → λ (b : U64) → addc a b
    def csub64 : run Π (a : U64) → Π (b : U64) → Opt U64 := λ (a : U64) → λ (b : U64) → subc a b
    def cmul64 : run Π (a : U64) → Π (b : U64) → Opt U64 := λ (a : U64) → λ (b : U64) → mulc a b
    def ltI    : run Π (a : I64) → Π (b : I64) → WBool := λ (a : I64) → λ (b : I64) → lti a b
    def leI    : run Π (a : I64) → Π (b : I64) → WBool := λ (a : I64) → λ (b : I64) → lei a b
    def eqI    : run Π (a : I64) → Π (b : I64) → WBool := λ (a : I64) → λ (b : I64) → eqi a b

    def q32  : run Opt U32 := divi (toU32 10) (toU32 3)
    def r32  : run Opt U32 := remi (toU32 10) (toU32 3)
    def qz   : run Opt U8 := divi (toU8 7) (toU8 0)
    def qmin : run Opt I64 := divi (toI64 9223372036854775808) (toI64 18446744073709551615)
    def rmin : run Opt I64 := remi (toI64 9223372036854775808) (toI64 18446744073709551615)
    def qneg : run Opt I64 := divi (toI64 18446744073709551613) (toI64 2)
    def rneg : run Opt I64 := remi (toI64 18446744073709551613) (toI64 2)

    def module : run Π (wire : U8) → Π (muro_out : U8) → U8 :=
      λ (wire : U8) → λ (muro_out : U8) → addi wire muro_out

    def add-one : run Π (reg : U8) → U8 :=
      λ (reg : U8) → module reg (toU8 1)

    def idOpt : run internal Π (- A : Type) → Π (o : Opt A) → Opt A :=
      λ (- A : Type) → λ (o : Opt A) → o

    def outerPair : run internal Π (- A : Type) → Π (x : A) → (U8 × Opt U32) :=
      λ (- A : Type) → λ (_ : A) → (toU8 1, idOpt U32 wnone)

    def outerVec : run internal Π (- A : Type) → Π (x : A) → Vec (Opt U32) 2 :=
      λ (- A : Type) → λ (_ : A) →
        vcons 1 (idOpt U32 wnone) (vcons 0 (wsome (toU32 42)) vnil)

    def shadowOptPair : run (U8 × Opt U32) := outerPair U8 (toU8 7)
    def shadowOptVec  : run Vec (Opt U32) 2 := outerVec U8 (toU8 7)
    """

    compile_for_oracle!("extended_rtl", src, closures: true, type_params: true)
  end

  defp compile_regression_rtl_book! do
    src = """
    data Vec (A : Type) : Nat → Type where
      vnil  : Vec A 0
      vcons : Π (n : Nat) → A → Vec A n → Vec A (suc n)

    data Box (A : Type) : Type where
      mkBox : Π (x : A) → Box A

    def F : spec Π (A : Type) → Type := λ (A : Type) → U64
    def G : spec Π (A : Type) → Type := λ (A : Type) → I64
    def A : spec Type := U64

    def pickF : run internal Π (- F : Type → Type) → Π (b : WBool) → Π (x : F U8) → Π (y : F U8) → F U8 :=
      λ (- F : Type → Type) → λ (b : WBool) → λ (x : F U8) → λ (y : F U8) →
        match b motive (λ _ → F U8)
          | wtrue => x
          | wfalse => y

    def hkShift : run Π (b : WBool) → Π (x : I64) → Π (y : I64) → I64 :=
      λ (b : WBool) → λ (x : I64) → λ (y : I64) → shri (pickF G b x y) 1

    def hkLt : run Π (+ b : WBool) → Π (+ x : I64) → Π (+ y : I64) → WBool :=
      λ (+ b : WBool) → λ (+ x : I64) → λ (+ y : I64) → lti (pickF G b x y) (pickF G b y x)

    def boxShift : run Π (b : WBool) → Π (x : I64) → Π (y : I64) → I64 :=
      λ (b : WBool) → λ (x : I64) → λ (y : I64) →
        match (match b motive (λ _ → Box I64) | wtrue => mkBox x | wfalse => mkBox y)
          motive (λ _ → I64)
          | mkBox v => shri v 1

    def predLen : run internal Π (- y : Nat) → Π (o : Opt (Vec WBool (match y motive (λ _ → Nat) | 0 => 0 | suc y => y))) → Opt (Vec WBool (match y motive (λ _ → Nat) | 0 => 0 | suc y => y)) :=
      λ (- y : Nat) → λ (o : Opt (Vec WBool (match y motive (λ _ → Nat) | 0 => 0 | suc y => y))) → o

    def mnatBranch : run Π (b : WBool) → Π (o : Opt (Vec WBool 0)) → U8 :=
      λ (b : WBool) → λ (o : Opt (Vec WBool 0)) →
        match (match b motive (λ _ → Opt (Vec WBool 0)) | wtrue => predLen 1 o | wfalse => wnone)
          motive (λ _ → U8)
          | wsome xs =>
              (match xs motive (λ (k : Nat) → λ (_ : Vec WBool k) → U8)
                | vnil => toU8 11
                | vcons _ _ _ => toU8 22)
          | wnone => toU8 33

    def tailMux : run internal Π (- n : Nat) → Π (b : WBool) → Π (ys : Vec WBool (suc n)) → Opt (Vec WBool n) :=
      λ (- n : Nat) → λ (b : WBool) → λ (ys : Vec WBool (suc n)) →
        match ys motive (λ (n : Nat) → λ (_ : Vec WBool n) → Opt (Vec WBool (pred n)))
          | vnil => wnone
          | vcons m _ tl =>
              (match b motive (λ _ → Opt (Vec WBool m))
                | wtrue => wsome tl
                | wfalse => wnone)

    def mxBranch : run Π (b : WBool) → Π (ys : Vec WBool 2) → U8 :=
      λ (b : WBool) → λ (ys : Vec WBool 2) →
        match (tailMux 1 b ys) motive (λ _ → U8)
          | wsome zs =>
              (match zs motive (λ (m : Nat) → λ (_ : Vec WBool m) → U8)
                | vnil => toU8 99
                | vcons _ _ _ => toU8 42)
          | wnone => toU8 7

    def idMat : run Π (m : Vec (Vec U8 2) 3) → Vec (Vec U8 2) 3 :=
      λ (m : Vec (Vec U8 2) 3) → m

    def unbox2 : run Π (b : Box (Box U8)) → U8 :=
      λ (b : Box (Box U8)) →
        match b motive (λ _ → U8)
          | mkBox inner => (match inner motive (λ _ → U8) | mkBox v => addi v (toU8 1))

    def etaHelper : run internal Π (- k : Nat) → Π (x : U8) → U8 :=
      λ (- k : Nat) → λ (x : U8) → addi x (toU8 1)

    def etaShadow : run Π (- etaHelper : Nat) → Π (x : U8) → U8 := etaHelper

    def shlPreludePlus : run Π (x : U8) → U8 :=
      λ (x : U8) → shli x (plus 1 2)

    def someZero : spec Opt U8 := wsome (toU8 0)

    data Color : Type where
      red   : Color
      green : Color

    def OpaqueBox2 : spec Type :=
      match someZero motive (λ _ → Type)
        | wsome _ => Box (Box U8)
        | wnone => U8

    def OpaqueBox2I64 : spec Type :=
      match someZero motive (λ _ → Type)
        | wsome _ => Box (Box I64)
        | wnone => U8

    def OpaqueBoxOptBox : spec Type :=
      match someZero motive (λ _ → Type)
        | wsome _ => Box (Opt (Box U8))
        | wnone => U8

    def OpaqueU8 : spec Type :=
      match someZero motive (λ _ → Type)
        | wsome _ => U8
        | wnone => U32

    def NestBox : spec Π (n : Nat) → Type :=
      λ (n : Nat) →
        match n motive (λ _ → Type)
          | 0 => U8
          | suc m => Box (NestBox m)

    def mkBoxOptSome : run internal Π (x : U8) → Box (Opt (Box U8)) :=
      λ (x : U8) → mkBox (wsome (mkBox x))

    def mkBoxOptNone : run internal Box (Opt (Box U8)) := mkBox wnone

    def muxBox2Opaque : run Π (b : WBool) → Π (x : U8) → Π (y : U8) → U8 :=
      λ (b : WBool) → λ (x : U8) → λ (y : U8) →
        match (match b motive (λ _ → OpaqueBox2) | wtrue => mkBox (mkBox x) | wfalse => mkBox (mkBox y))
          motive (λ _ → U8)
          | mkBox inner => (match inner motive (λ _ → U8) | mkBox v => addi v (toU8 1))

    def muxBox2I64 : run Π (b : WBool) → Π (x : I64) → Π (y : I64) → I64 :=
      λ (b : WBool) → λ (x : I64) → λ (y : I64) →
        match (match b motive (λ _ → OpaqueBox2I64) | wtrue => mkBox (mkBox x) | wfalse => mkBox (mkBox y))
          motive (λ _ → I64)
          | mkBox inner => (match inner motive (λ _ → I64) | mkBox v => shri v 1)

    def muxBoxOptBox : run Π (b : WBool) → Π (x : U8) → U8 :=
      λ (b : WBool) → λ (x : U8) →
        match (match b motive (λ _ → OpaqueBoxOptBox) | wtrue => mkBoxOptSome x | wfalse => mkBoxOptNone)
          motive (λ _ → U8)
          | mkBox o =>
              (match o motive (λ _ → U8)
                | wsome inner => (match inner motive (λ _ → U8) | mkBox v => addi v (toU8 3))
                | wnone => toU8 99)

    def mkEmptyOptVec : run internal Π (f : Nat → Nat) → Opt (Vec U8 (f 1)) :=
      λ (f : Nat → Nat) → wnone

    def pdefPlusOptVec : run Opt (Vec U8 2) := mkEmptyOptVec (plus 1)
    def pdefPredOptVec : run Opt (Vec U8 0) := mkEmptyOptVec pred

    def depOpaque : run Π (b : WBool) → Π (x : U32) → U32 :=
      λ (b : WBool) → λ (x : U32) →
        match wtrue motive (λ (c : WBool) → match c motive (λ _ → Type) | wtrue => U32 | wfalse => OpaqueU8)
          | wtrue => x
          | wfalse => (match b motive (λ _ → OpaqueU8) | wtrue => toU8 1 | wfalse => toU8 2)

    def depOptConst : run Π (b : WBool) → Π (x : U32) → U32 :=
      λ (b : WBool) → λ (x : U32) →
        match (wsome (toU8 1)) motive (λ (o : Opt U8) → match o motive (λ _ → Type) | wsome _ => U32 | wnone => U8)
          | wsome _ => x
          | wnone => (match b motive (λ _ → U8) | wtrue => toU8 1 | wfalse => toU8 2)

    def depEnumConst : run Π (b : WBool) → Π (x : U32) → U32 :=
      λ (b : WBool) → λ (x : U32) →
        match red motive (λ (c : Color) → match c motive (λ _ → Type) | red => U32 | green => OpaqueU8)
          | red => x
          | green => (match b motive (λ _ → OpaqueU8) | wtrue => toU8 1 | wfalse => toU8 2)

    def unboxNest2 : run Π (b : NestBox 2) → U8 :=
      λ (b : NestBox 2) →
        match b motive (λ _ → U8)
          | mkBox inner => (match inner motive (λ _ → U8) | mkBox v => addi v (toU8 1))
    """

    render_src!("regression_rtl", src)
  end

  defp run_iverilog_alu_oracle!(iverilog, vvp, verilog, ir_funs) do
    netlist = VerilogSim.parse!(verilog)

    alu_vecs =
      for {op_idx, a, b} <- [
            {0, 0xFFFFFFFF, 1},
            {1, 0, 1},
            {2, 0xF0F000FF, 0x0FF0FF00},
            {3, 0xAAAAAAAA, 0x55555555},
            {4, 1, 31},
            {4, 1, 32},
            {4, 1, 40},
            {5, 0xFFFFFFFF, 31},
            {5, 0xFFFFFFFF, 32}
          ] do
        op_con = {:con, "AluOp", Enum.at(~w(opAdd opSub opAnd opXor opShl opShr), op_idx), []}
        [op_con, {:word, :u32, a}, {:word, :u32, b}]
      end

    shift_vecs =
      for x <- [0, 1, @i64_min, @i64_max, @u64_max], a <- [0, 1, 63, 64, 99] do
        [{:word, :i64, x}, {:word, :u8, a}]
      end

    safe_add_vecs = [
      [{:word, :u32, 10}, {:word, :u32, 20}],
      [{:word, :u32, 0xFFFFFFFF}, {:word, :u32, 0}],
      [{:word, :u32, 0xFFFFFFFF}, {:word, :u32, 1}]
    ]

    unwrap_vecs = [
      [:none, {:word, :u32, 0xDEADBEEF}],
      [{:some, {:word, :u32, 0x12345678}}, {:word, :u32, 0xDEADBEEF}]
    ]

    swap_vecs = [
      [{:pair, {:word, :u8, 0xAB}, {:word, :u32, 0x12345678}}],
      [{:pair, {:word, :u8, 0x00}, {:word, :u32, 0xFFFFFFFF}}]
    ]

    sum4_vecs = [
      [vec_ir([0, 0, 0, 0], :u32)],
      [vec_ir([10, 20, 30, 40], :u32)],
      [vec_ir([0xFFFFFFFF, 1, 0xFFFFFFFF, 2], :u32)]
    ]

    cases =
      [
        {"alu32", "alu32", alu_vecs},
        {"aluTagged", "aluTagged", Enum.take(alu_vecs, 4)},
        {"signedShift", "signedShift", shift_vecs},
        {"safeAdd32", "safeAdd32", safe_add_vecs},
        {"unwrapOr", "unwrapOr", unwrap_vecs},
        {"swapPair", "swapPair", swap_vecs},
        {"sum4", "sum4", sum4_vecs}
      ]
      |> Enum.map(fn {fun_name, mod_name, arg_list} ->
        {mod_name, ir_vectors_to_bits(netlist, ir_funs, fun_name, mod_name, arg_list)}
      end)

    run_iverilog_testbench!(iverilog, vvp, verilog, netlist, cases)
  end

  defp run_iverilog_gpu_oracle!(iverilog, vvp, verilog, ex_mod) do
    netlist = VerilogSim.parse!(verilog)

    to_bits = fn mod_name, fun, arg_cases, arg_specs, ret_spec ->
      vecs =
        Enum.map(arg_cases, fn args ->
          ex_val = apply(ex_mod, fun, args)
          in_bits = Enum.zip_with(args, arg_specs, &pack_ex_val/2)
          {in_bits, pack_ex_val(ex_val, ret_spec)}
        end)

      {mod_name, vecs}
    end

    cases = [
      to_bits.(
        "sum4",
        :sum4,
        [[vec_ex([1, 2, 3, 4])], [vec_ex([0xFFFFFFFF, 2, 3, 4])]],
        [{:vec, :u32}],
        :u32
      ),
      to_bits.(
        "scale4",
        :scale4,
        [[3, vec_ex([1, 2, 0x80000000, 0xFFFFFFFF])]],
        [:u32, {:vec, :u32}],
        {:vec, :u32}
      ),
      to_bits.(
        "dot4",
        :dot4,
        [
          [vec_ex([1, 2, 3, 4]), vec_ex([10, 20, 30, 40])],
          [vec_ex([0xFFFFFFFF, 2, 0, 1]), vec_ex([2, 0xFFFFFFFF, 99, 5])]
        ],
        [{:vec, :u32}, {:vec, :u32}],
        :u32
      ),
      to_bits.(
        "scan4",
        :scan4,
        [[vec_ex([1, 2, 3, 4])], [vec_ex([200, 100, 50, 255])]],
        [{:vec, :u8}],
        {:vec, :u8}
      )
    ]

    run_iverilog_testbench!(iverilog, vvp, verilog, netlist, cases)
  end

  defp run_iverilog_extended_oracle!(iverilog, vvp, verilog, ir_funs) do
    netlist = VerilogSim.parse!(verilog)

    i64_pairs = [
      [{:word, :i64, 0}, {:word, :i64, 0}],
      [{:word, :i64, 7}, {:word, :i64, @u64_max}],
      [{:word, :i64, @i64_min}, {:word, :i64, @u64_max}],
      [{:word, :i64, @i64_min}, {:word, :i64, 1}],
      [{:word, :i64, @i64_min}, {:word, :i64, 2}],
      [{:word, :i64, @i64_max}, {:word, :i64, 2}],
      [{:word, :i64, 0x4000000000000000}, {:word, :i64, 2}],
      [{:word, :i64, 0xC000000000000000}, {:word, :i64, 2}],
      [{:word, :i64, @u64_max}, {:word, :i64, @u64_max}],
      [{:word, :i64, @i64_max}, {:word, :i64, @i64_min}]
    ]

    u64_pairs = [
      [{:word, :u64, 0}, {:word, :u64, 1}],
      [{:word, :u64, @u64_max}, {:word, :u64, 0}],
      [{:word, :u64, @u64_max}, {:word, :u64, 1}],
      [{:word, :u64, @u64_max}, {:word, :u64, 2}],
      [{:word, :u64, @i64_min}, {:word, :u64, @i64_min}],
      [{:word, :u64, 0x100000000}, {:word, :u64, 0x100000000}]
    ]

    ir_cases =
      [
        {"caddI", "caddI", i64_pairs},
        {"csubI", "csubI", i64_pairs},
        {"cmulI", "cmulI", i64_pairs},
        {"cadd64", "cadd64", u64_pairs},
        {"csub64", "csub64", u64_pairs},
        {"cmul64", "cmul64", u64_pairs},
        {"ltI", "ltI", i64_pairs},
        {"leI", "leI", i64_pairs},
        {"eqI", "eqI", i64_pairs},
        {"q32", "q32", [[]]},
        {"r32", "r32", [[]]},
        {"qz", "qz", [[]]},
        {"qmin", "qmin", [[]]},
        {"rmin", "rmin", [[]]},
        {"qneg", "qneg", [[]]},
        {"rneg", "rneg", [[]]},
        {"module", "module_k", [[{:word, :u8, 5}, {:word, :u8, 252}]]},
        {"add-one", "add_one", [[{:word, :u8, 255}], [{:word, :u8, 10}]]}
      ]
      |> Enum.map(fn {fun_name, mod_name, arg_list} ->
        {mod_name, ir_vectors_to_bits(netlist, ir_funs, fun_name, mod_name, arg_list)}
      end)

    extra_cases = [
      {"shadowOptPair", [{[], 0x200000000}]},
      {"shadowOptVec", [{[], 1 <<< 32 ||| 42}]}
    ]

    run_iverilog_testbench!(iverilog, vvp, verilog, netlist, ir_cases ++ extra_cases)
  end

  defp run_iverilog_regression_oracle!(iverilog, vvp, verilog) do
    netlist = VerilogSim.parse!(verilog)

    cases = [
      {"hkShift", [{[1, @u64_max, 0], @u64_max}, {[0, 0, @i64_min], 0xC000000000000000}]},
      {"hkLt", [{[1, @u64_max, 0], 1}, {[0, @u64_max, 0], 0}]},
      {"boxShift", [{[1, @u64_max, 0], @u64_max}, {[0, 0, @i64_min], 0xC000000000000000}]},
      {"mnatBranch", [{[1, 2], 11}, {[0, 2], 33}, {[1, 0], 33}]},
      {"mxBranch", [{[1, 0b11], 42}, {[0, 0b11], 7}]},
      {"idMat", [{[0x010203040506], 0x010203040506}]},
      {"unbox2", [{[41], 42}, {[255], 0}]},
      {"etaShadow", [{[41], 42}, {[255], 0}]},
      {"shlPreludePlus", [{[0x11], 0x88}, {[0xFF], 0xF8}]},
      {"muxBox2Opaque", [{[1, 41, 9], 42}, {[0, 41, 9], 10}]},
      {"muxBox2I64", [{[1, @u64_max, 0], @u64_max}, {[0, 0, @i64_min], 0xC000000000000000}]},
      {"muxBoxOptBox", [{[1, 10], 13}, {[0, 10], 99}]},
      {"pdefPlusOptVec", [{[], 0}]},
      {"pdefPredOptVec", [{[], 0}]},
      {"depOpaque", [{[1, 0x12345678], 0x12345678}, {[0, 0xAABBCCDD], 0xAABBCCDD}]},
      {"depOptConst", [{[1, 0x11223344], 0x11223344}, {[0, 0x55667788], 0x55667788}]},
      {"depEnumConst", [{[1, 0xCAFEBABE], 0xCAFEBABE}, {[0, 0xDEADBEEF], 0xDEADBEEF}]},
      {"unboxNest2", [{[41], 42}, {[255], 0}]}
    ]

    run_iverilog_testbench!(iverilog, vvp, verilog, netlist, cases)
  end

  defp ir_vectors_to_bits(netlist, ir_funs, fun_name, mod_name, arg_list) do
    mod = Map.fetch!(netlist, mod_name)

    Enum.map(arg_list, fn args ->
      assert {:ok, ir_val} = IR.Eval.call(ir_funs, fun_name, args)

      in_bits =
        mod.inputs
        |> Enum.zip(args)
        |> Enum.map(fn {{_pname, pw}, val} -> pack_ir_val(val, pw, netlist) end)

      exp_bits = pack_ir_val(ir_val, mod.out_width, netlist)
      {in_bits, exp_bits}
    end)
  end

  defp run_iverilog_testbench!(iverilog, vvp, verilog, netlist, cases) do
    dir = tmp_dir()
    dut = Path.join(dir, "dut.v")
    tb = Path.join(dir, "tb.v")
    sim = Path.join(dir, "sim.vvp")
    File.write!(dut, verilog)

    {decls, insts, checks} =
      cases
      |> Enum.with_index()
      |> Enum.reduce({[], [], []}, fn {{mod_name, vecs}, m_idx}, {dacc, iacc, cacc} ->
        mod = Map.fetch!(netlist, mod_name)
        pfx = "m#{m_idx}"

        in_decls =
          mod.inputs
          |> Enum.with_index()
          |> Enum.map(fn {{_pname, pw}, p_idx} ->
            "  reg #{tb_range(pw)}#{pfx}_in_#{p_idx};"
          end)

        out_w = mod.out_width
        out_wire = "#{pfx}_out"
        out_decl = "  wire #{tb_range(out_w)}#{out_wire};"

        conns =
          (mod.inputs
           |> Enum.with_index()
           |> Enum.map(fn {{pname, _pw}, p_idx} -> ".#{pname}(#{pfx}_in_#{p_idx})" end)) ++
            [".muro_out(#{out_wire})"]

        inst = "  #{mod_name} u_#{pfx} (#{Enum.join(conns, ", ")});"

        mod_checks =
          vecs
          |> Enum.with_index()
          |> Enum.map(fn {{in_bits, exp_bits}, v_idx} ->
            assigns =
              mod.inputs
              |> Enum.with_index()
              |> Enum.zip(in_bits)
              |> Enum.map_join(" ", fn {{{_pname, pw}, p_idx}, val} ->
                "#{pfx}_in_#{p_idx} = #{tb_lit(pw, val)};"
              end)

            exp_lit = tb_lit(out_w, exp_bits)

            """
                #{assigns} #1;
                if (#{out_wire} !== #{exp_lit}) begin
                  $display("FAIL #{mod_name}[#{v_idx}]: got=%h exp=#{exp_lit}", #{out_wire});
                  $finish(1);
                end
            """
          end)

        {dacc ++ in_decls ++ [out_decl], iacc ++ [inst], cacc ++ mod_checks}
      end)

    tb_src = """
    module tb;
    #{Enum.join(decls, "\n")}
    #{Enum.join(insts, "\n")}
      initial begin
    #{Enum.join(checks, "\n")}
        $display("PASS");
        $finish(0);
      end
    endmodule
    """

    File.write!(tb, tb_src)

    {out_c, st_c} =
      System.cmd(iverilog, ["-g2005", "-Wall", "-o", sim, dut, tb], stderr_to_stdout: true)

    assert st_c == 0, "iverilog failed:\n#{out_c}"
    {out_r, st_r} = System.cmd(vvp, [sim], stderr_to_stdout: true)
    assert st_r == 0 and out_r =~ "PASS", "vvp failed:\n#{out_r}"
  end

  defp tb_range(1), do: ""
  defp tb_range(w), do: "[#{w - 1}:0] "

  defp tb_lit(1, 0), do: "1'b0"
  defp tb_lit(1, 1), do: "1'b1"

  defp tb_lit(w, n) do
    digits = div(w + 3, 4)
    hex = n |> Integer.to_string(16) |> String.downcase() |> String.pad_leading(digits, "0")
    "#{w}'h#{hex}"
  end

  # Independent combinational Verilog-2001 parser and bit-exact evaluator used
  # inside tests to check generated wire widths, slices, signedness, and
  # module instantiations against Muro.IR.Eval.
  defmodule VerilogSim do
    import Bitwise

    def parse!(src) when is_binary(src) do
      Regex.scan(~r/module\s+([A-Za-z_][A-Za-z0-9_]*)\s*\((.*?)\);\s*(.*?)\bendmodule\b/s, src)
      |> Map.new(fn [_, name, ports_str, body_str] ->
        {inputs, out_w} = parse_ports!(ports_str)
        {wires, assigns, insts} = parse_body!(body_str, inputs, out_w)

        {name,
         %{
           name: name,
           inputs: inputs,
           out_width: out_w,
           wires: wires,
           assigns: assigns,
           insts: insts
         }}
      end)
    end

    def eval_module!(netlist, mod_name, in_map) do
      mod = Map.fetch!(netlist, mod_name)

      env =
        Enum.reduce(mod.inputs, %{}, fn {pname, pw}, acc ->
          val = Map.fetch!(in_map, pname)
          Map.put(acc, pname, {val &&& mask(pw), pw, false})
        end)

      # Evaluate statements in topological/appearance order.
      env =
        Enum.reduce(mod.assigns, env, fn
          {:assign, lhs, rhs}, acc ->
            {lw, lsigned} = Map.fetch!(mod.wires, lhs)
            {v, _rw, _rs} = eval_expr!(rhs, acc)
            Map.put(acc, lhs, {v &&& mask(lw), lw, lsigned})

          {:inst, callee, conns}, acc ->
            {in_conns, out_wire} =
              Enum.reduce(conns, {%{}, nil}, fn
                {"muro_out", w}, {imap, _} ->
                  {imap, w}

                {pname, expr}, {imap, ow} ->
                  {v, _, _} = eval_expr!(expr, acc)
                  {Map.put(imap, pname, v), ow}
              end)

            res = eval_module!(netlist, callee, in_conns)
            {ow, osigned} = Map.fetch!(mod.wires, out_wire)
            Map.put(acc, out_wire, {res &&& mask(ow), ow, osigned})
        end)

      {out_val, out_w, _} = Map.fetch!(env, "muro_out")
      out_val &&& mask(out_w)
    end

    defp parse_ports!(str) do
      lines = str |> String.split(",") |> Enum.map(&String.trim/1) |> Enum.reject(&(&1 == ""))

      Enum.reduce(lines, {[], nil}, fn line, {ins, out_w} ->
        cond do
          Regex.match?(~r/^input\s+wire\s+(?:\[(\d+):0\]\s+)?([A-Za-z_][A-Za-z0-9_]*)$/, line) ->
            [_, hi, pname] =
              Regex.run(~r/^input\s+wire\s+(?:\[(\d+):0\]\s+)?([A-Za-z_][A-Za-z0-9_]*)$/, line)

            w = if hi == "", do: 1, else: String.to_integer(hi) + 1
            {ins ++ [{pname, w}], out_w}

          Regex.match?(~r/^output\s+wire\s+(?:\[(\d+):0\]\s+)?muro_out$/, line) ->
            w =
              case Regex.run(~r/^output\s+wire\s+(?:\[(\d+):0\]\s+)?muro_out$/, line) do
                [_, hi] when hi != "" -> String.to_integer(hi) + 1
                _ -> 1
              end

            {ins, w}

          true ->
            raise "unexpected port declaration: #{inspect(line)}"
        end
      end)
    end

    defp parse_body!(body_str, inputs, out_w) do
      wires0 =
        inputs
        |> Map.new(fn {n, w} -> {n, {w, false}} end)
        |> Map.put("muro_out", {out_w, false})

      # Tokenize statements by `;`
      stmts =
        body_str
        |> String.split(";")
        |> Enum.map(&String.trim/1)
        |> Enum.reject(&(&1 == ""))

      Enum.reduce(stmts, {wires0, [], []}, fn stmt, {wires, items, insts} ->
        cond do
          Regex.match?(~r/^wire\s+(signed\s+)?(?:\[(\d+):0\]\s+)?([A-Za-z_][A-Za-z0-9_]*)$/, stmt) ->
            [_, sgn, hi, wname] =
              Regex.run(
                ~r/^wire\s+(signed\s+)?(?:\[(\d+):0\]\s+)?([A-Za-z_][A-Za-z0-9_]*)$/,
                stmt
              )

            w = if hi == "", do: 1, else: String.to_integer(hi) + 1
            {Map.put(wires, wname, {w, sgn != ""}), items, insts}

          Regex.match?(~r/^assign\s+([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.+)$/s, stmt) ->
            [_, lhs, rhs] = Regex.run(~r/^assign\s+([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.+)$/s, stmt)
            unless Map.has_key?(wires, lhs), do: raise("undeclared wire #{lhs}")
            {wires, items ++ [{:assign, lhs, String.trim(rhs)}], insts}

          Regex.match?(
            ~r/^([A-Za-z_][A-Za-z0-9_]*)\s+([A-Za-z_][A-Za-z0-9_]*)\s*\((.*)\)$/s,
            stmt
          ) ->
            [_, callee, _iname, conns_str] =
              Regex.run(
                ~r/^([A-Za-z_][A-Za-z0-9_]*)\s+([A-Za-z_][A-Za-z0-9_]*)\s*\((.*)\)$/s,
                stmt
              )

            conns =
              Regex.scan(~r/\.([A-Za-z_][A-Za-z0-9_]*)\(([^)]+)\)/, conns_str)
              |> Enum.map(fn [_, p, expr] -> {p, String.trim(expr)} end)

            {wires, items ++ [{:inst, callee, conns}], insts}

          true ->
            raise "unrecognized Verilog statement: #{inspect(stmt)}"
        end
      end)
    end

    defp eval_expr!(str, env) do
      str = strip_outer_parens(String.trim(str))

      case split_ternary(str) do
        {:ok, cond_s, t_s, f_s} ->
          {cv, _, _} = eval_expr!(cond_s, env)
          if cv != 0, do: eval_expr!(t_s, env), else: eval_expr!(f_s, env)

        :no ->
          eval_no_ternary!(str, env)
      end
    end

    defp eval_no_ternary!(str, env) do
      cond do
        # Binary operators in precedence order (lowest first)
        match?({:ok, _, _}, split_bin(str, "&&")) ->
          {:ok, l, r} = split_bin(str, "&&")
          {lv, _, _} = eval_expr!(l, env)
          {rv, _, _} = eval_expr!(r, env)
          {if(lv != 0 and rv != 0, do: 1, else: 0), 1, false}

        match?({:ok, _, _}, split_bin(str, "==")) ->
          {:ok, l, r} = split_bin(str, "==")
          {lv, _, _} = eval_expr!(l, env)
          {rv, _, _} = eval_expr!(r, env)
          {if(lv == rv, do: 1, else: 0), 1, false}

        match?({:ok, _, _}, split_bin(str, "!=")) ->
          {:ok, l, r} = split_bin(str, "!=")
          {lv, _, _} = eval_expr!(l, env)
          {rv, _, _} = eval_expr!(r, env)
          {if(lv != rv, do: 1, else: 0), 1, false}

        match?({:ok, _, _}, split_bin(str, "<=")) ->
          {:ok, l, r} = split_bin(str, "<=")
          eval_cmp!(l, r, :le, env)

        match?({:ok, _, _}, split_bin(str, ">=")) ->
          {:ok, l, r} = split_bin(str, ">=")
          eval_cmp!(l, r, :ge, env)

        match?({:ok, _, _}, split_bin(str, "<")) ->
          {:ok, l, r} = split_bin(str, "<")
          eval_cmp!(l, r, :lt, env)

        match?({:ok, _, _}, split_bin(str, ">>>")) ->
          {:ok, l, r} = split_bin(str, ">>>")
          {lv, lw, ls} = eval_expr!(l, env)
          {rv, _, _} = eval_expr!(r, env)

          if ls do
            sv = to_signed(lv, lw)
            {sv >>> rv &&& mask(lw), lw, true}
          else
            {lv >>> rv &&& mask(lw), lw, false}
          end

        match?({:ok, _, _}, split_bin(str, ">>")) ->
          {:ok, l, r} = split_bin(str, ">>")
          {lv, lw, _} = eval_expr!(l, env)
          {rv, _, _} = eval_expr!(r, env)
          {lv >>> rv &&& mask(lw), lw, false}

        match?({:ok, _, _}, split_bin(str, "<<")) ->
          {:ok, l, r} = split_bin(str, "<<")
          {lv, lw, _} = eval_expr!(l, env)
          {rv, _, _} = eval_expr!(r, env)
          {lv <<< rv &&& mask(lw), lw, false}

        match?({:ok, _, _}, split_bin(str, "|")) ->
          {:ok, l, r} = split_bin(str, "|")
          {lv, lw, _} = eval_expr!(l, env)
          {rv, rw, _} = eval_expr!(r, env)
          w = max(lw, rw)
          {(lv ||| rv) &&& mask(w), w, false}

        match?({:ok, _, _}, split_bin(str, "^")) ->
          {:ok, l, r} = split_bin(str, "^")
          {lv, lw, _} = eval_expr!(l, env)
          {rv, rw, _} = eval_expr!(r, env)
          w = max(lw, rw)
          {bxor(lv, rv) &&& mask(w), w, false}

        match?({:ok, _, _}, split_bin(str, "&")) ->
          {:ok, l, r} = split_bin(str, "&")
          {lv, lw, _} = eval_expr!(l, env)
          {rv, rw, _} = eval_expr!(r, env)
          w = max(lw, rw)
          {lv &&& rv &&& mask(w), w, false}

        match?({:ok, _, _}, split_bin(str, "+")) ->
          {:ok, l, r} = split_bin(str, "+")
          {lv, lw, _} = eval_expr!(l, env)
          {rv, rw, _} = eval_expr!(r, env)
          w = max(lw, rw)
          {lv + rv &&& mask(w), w, false}

        match?({:ok, _, _}, split_bin(str, "-")) ->
          {:ok, l, r} = split_bin(str, "-")
          {lv, lw, _} = eval_expr!(l, env)
          {rv, rw, _} = eval_expr!(r, env)
          w = max(lw, rw)
          {lv - rv &&& mask(w), w, false}

        match?({:ok, _, _}, split_bin(str, "*")) ->
          {:ok, l, r} = split_bin(str, "*")
          {lv, lw, ls} = eval_expr!(l, env)
          {rv, rw, rs} = eval_expr!(r, env)
          w = max(lw, rw)

          if ls and rs do
            {to_signed(lv, lw) * to_signed(rv, rw) &&& mask(w), w, true}
          else
            {lv * rv &&& mask(w), w, false}
          end

        String.starts_with?(str, "~") ->
          {v, w, _} = eval_expr!(String.slice(str, 1..-1//1), env)
          {bnot(v) &&& mask(w), w, false}

        String.starts_with?(str, "$signed(") and String.ends_with?(str, ")") ->
          inner = String.slice(str, 8..-2//1)
          {v, w, _} = eval_expr!(inner, env)
          {v, w, true}

        String.starts_with?(str, "$unsigned(") and String.ends_with?(str, ")") ->
          inner = String.slice(str, 10..-2//1)
          {v, w, _} = eval_expr!(inner, env)
          {v, w, false}

        String.starts_with?(str, "{") and String.ends_with?(str, "}") ->
          eval_concat!(String.slice(str, 1..-2//1), env)

        Regex.match?(~r/^(\d+)'([bdh])([0-9a-fA-F_]+)$/, str) ->
          [_, ws, base, digits] = Regex.run(~r/^(\d+)'([bdh])([0-9a-fA-F_]+)$/, str)
          w = String.to_integer(ws)

          radix =
            case base do
              "b" -> 2
              "d" -> 10
              "h" -> 16
            end

          v = digits |> String.replace("_", "") |> String.to_integer(radix)
          {v &&& mask(w), w, false}

        Regex.match?(~r/^([A-Za-z_][A-Za-z0-9_]*)\[(\d+):(\d+)\]$/, str) ->
          [_, wname, his, los] = Regex.run(~r/^([A-Za-z_][A-Za-z0-9_]*)\[(\d+):(\d+)\]$/, str)
          {v, vw, _} = Map.fetch!(env, wname)
          hi = String.to_integer(his)
          lo = String.to_integer(los)
          if vw == 1, do: raise("illegal part-select on 1-bit scalar #{wname}")

          if hi >= vw or lo > hi,
            do: raise("out of range slice [#{hi}:#{lo}] on #{wname}[#{vw - 1}:0]")

          sw = hi - lo + 1
          {v >>> lo &&& mask(sw), sw, false}

        Regex.match?(~r/^([A-Za-z_][A-Za-z0-9_]*)\[(\d+)\]$/, str) ->
          [_, wname, bs] = Regex.run(~r/^([A-Za-z_][A-Za-z0-9_]*)\[(\d+)\]$/, str)
          {v, vw, _} = Map.fetch!(env, wname)
          b = String.to_integer(bs)
          if vw == 1, do: raise("illegal bit-select on 1-bit scalar #{wname}")
          if b >= vw, do: raise("out of range bit-select [#{b}] on #{wname}[#{vw - 1}:0]")
          {v >>> b &&& 1, 1, false}

        Regex.match?(~r/^[A-Za-z_][A-Za-z0-9_]*$/, str) ->
          Map.fetch!(env, str)

        true ->
          raise "cannot evaluate Verilog expression: #{inspect(str)}"
      end
    end

    defp eval_cmp!(l, r, op, env) do
      {lv, lw, ls} = eval_expr!(l, env)
      {rv, rw, rs} = eval_expr!(r, env)
      {a, b} = if ls and rs, do: {to_signed(lv, lw), to_signed(rv, rw)}, else: {lv, rv}

      res =
        case op do
          :lt -> a < b
          :le -> a <= b
          :ge -> a >= b
        end

      {if(res, do: 1, else: 0), 1, false}
    end

    defp eval_concat!(inner, env) do
      # Check replication `{N{expr}}`
      case Regex.run(~r/^(\d+)\s*\{(.*)\}$/s, String.trim(inner)) do
        [_, ns, elem_s] ->
          n = String.to_integer(ns)
          {ev, ew, _} = eval_expr!(elem_s, env)
          v = Enum.reduce(1..n, 0, fn _, acc -> acc <<< ew ||| ev end)
          {v, n * ew, false}

        nil ->
          parts = split_top_commas(inner)

          Enum.reduce(parts, {0, 0, false}, fn part, {acc_v, acc_w, _} ->
            {pv, pw, _} = eval_expr!(part, env)
            {acc_v <<< pw ||| pv, acc_w + pw, false}
          end)
      end
    end

    defp split_top_commas(str) do
      {parts, cur, _p, _b} =
        str
        |> String.graphemes()
        |> Enum.reduce({[], [], 0, 0}, fn
          ",", {parts, cur, 0, 0} ->
            {parts ++ [cur |> Enum.reverse() |> Enum.join() |> String.trim()], [], 0, 0}

          "(", {parts, cur, p, b} ->
            {parts, ["(" | cur], p + 1, b}

          ")", {parts, cur, p, b} ->
            {parts, [")" | cur], p - 1, b}

          "{", {parts, cur, p, b} ->
            {parts, ["{" | cur], p, b + 1}

          "}", {parts, cur, p, b} ->
            {parts, ["}" | cur], p, b - 1}

          ch, {parts, cur, p, b} ->
            {parts, [ch | cur], p, b}
        end)

      parts ++ [cur |> Enum.reverse() |> Enum.join() |> String.trim()]
    end

    defp strip_outer_parens(str) do
      if String.starts_with?(str, "(") and String.ends_with?(str, ")") and
           matching_outer_paren?(str) do
        str |> String.slice(1..-2//1) |> String.trim() |> strip_outer_parens()
      else
        str
      end
    end

    defp matching_outer_paren?(str) do
      chars = String.graphemes(str)
      len = length(chars)

      chars
      |> Enum.with_index()
      |> Enum.reduce_while(0, fn
        {"(", _}, d -> {:cont, d + 1}
        {")", i}, 1 -> if i == len - 1, do: {:halt, :match}, else: {:halt, :no}
        {")", _}, d -> {:cont, d - 1}
        _, d -> {:cont, d}
      end) == :match
    end

    defp split_ternary(str) do
      chars = String.graphemes(str)

      case find_top(chars, "?", 0, 0, 0) do
        nil ->
          :no

        q_idx ->
          rest = Enum.drop(chars, q_idx + 1)

          case find_matching_colon(rest, 0, 0, 0, 0) do
            nil ->
              :no

            c_rel ->
              c_idx = q_idx + 1 + c_rel
              cond_s = chars |> Enum.take(q_idx) |> Enum.join() |> String.trim()
              t_s = chars |> Enum.slice((q_idx + 1)..(c_idx - 1)) |> Enum.join() |> String.trim()
              f_s = chars |> Enum.drop(c_idx + 1) |> Enum.join() |> String.trim()
              {:ok, cond_s, t_s, f_s}
          end
      end
    end

    defp find_top([], _target, _p, _b, _i), do: nil
    defp find_top([ch | _], ch, 0, 0, i), do: i
    defp find_top(["(" | t], target, p, b, i), do: find_top(t, target, p + 1, b, i + 1)
    defp find_top([")" | t], target, p, b, i), do: find_top(t, target, p - 1, b, i + 1)
    defp find_top(["{" | t], target, p, b, i), do: find_top(t, target, p, b + 1, i + 1)
    defp find_top(["}" | t], target, p, b, i), do: find_top(t, target, p, b - 1, i + 1)
    defp find_top([_ | t], target, p, b, i), do: find_top(t, target, p, b, i + 1)

    defp find_matching_colon([], _p, _b, _q, _i), do: nil
    defp find_matching_colon([":" | _], 0, 0, 0, i), do: i

    defp find_matching_colon(["?" | t], 0, 0, q, i),
      do: find_matching_colon(t, 0, 0, q + 1, i + 1)

    defp find_matching_colon([":" | t], 0, 0, q, i) when q > 0,
      do: find_matching_colon(t, 0, 0, q - 1, i + 1)

    defp find_matching_colon(["(" | t], p, b, q, i),
      do: find_matching_colon(t, p + 1, b, q, i + 1)

    defp find_matching_colon([")" | t], p, b, q, i),
      do: find_matching_colon(t, p - 1, b, q, i + 1)

    defp find_matching_colon(["{" | t], p, b, q, i),
      do: find_matching_colon(t, p, b + 1, q, i + 1)

    defp find_matching_colon(["}" | t], p, b, q, i),
      do: find_matching_colon(t, p, b - 1, q, i + 1)

    defp find_matching_colon([_ | t], p, b, q, i), do: find_matching_colon(t, p, b, q, i + 1)

    defp split_bin(str, op) do
      op_len = String.length(op)
      bytes = String.length(str)

      res =
        scan_bin(str, op, op_len, bytes, 0, 0, 0, 0, nil)

      case res do
        nil ->
          :no

        idx ->
          l = str |> String.slice(0, idx) |> String.trim()
          r = str |> String.slice((idx + op_len)..-1//1) |> String.trim()
          if l != "" and r != "", do: {:ok, l, r}, else: :no
      end
    end

    defp scan_bin(_str, _op, _op_len, total, idx, _p, _b, _br, hit) when idx >= total, do: hit

    defp scan_bin(str, op, op_len, total, idx, p, b, br, hit) do
      ch = String.at(str, idx)

      cond do
        ch == "(" ->
          scan_bin(str, op, op_len, total, idx + 1, p + 1, b, br, hit)

        ch == ")" ->
          scan_bin(str, op, op_len, total, idx + 1, p - 1, b, br, hit)

        ch == "{" ->
          scan_bin(str, op, op_len, total, idx + 1, p, b + 1, br, hit)

        ch == "}" ->
          scan_bin(str, op, op_len, total, idx + 1, p, b - 1, br, hit)

        ch == "[" ->
          scan_bin(str, op, op_len, total, idx + 1, p, b, br + 1, hit)

        ch == "]" ->
          scan_bin(str, op, op_len, total, idx + 1, p, b, br - 1, hit)

        p == 0 and b == 0 and br == 0 and op_at?(str, idx, op, op_len) ->
          scan_bin(str, op, op_len, total, idx + op_len, p, b, br, idx)

        true ->
          scan_bin(str, op, op_len, total, idx + 1, p, b, br, hit)
      end
    end

    defp op_at?(str, idx, op, op_len) do
      String.slice(str, idx, op_len) == op and not longer_op?(str, idx, op)
    end

    defp longer_op?(str, idx, "&"),
      do: String.slice(str, idx, 2) == "&&" or (idx > 0 and String.at(str, idx - 1) == "&")

    defp longer_op?(str, idx, "<"),
      do:
        String.slice(str, idx, 2) in ["<<", "<="] or
          (idx > 0 and String.at(str, idx - 1) == "<")

    defp longer_op?(str, idx, ">>"),
      do:
        String.slice(str, idx, 3) == ">>>" or
          (idx > 0 and String.at(str, idx - 1) == ">")

    defp longer_op?(_, _, _), do: false

    defp mask(w), do: (1 <<< w) - 1

    defp to_signed(v, w) do
      sign = 1 <<< (w - 1)
      if (v &&& sign) != 0, do: v - (1 <<< w), else: v
    end
  end
end
