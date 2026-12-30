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
    end

    if verilator do
      {ext_v, _ext_ir} = compile_extended_rtl_book!()

      rtl_files = [
        {"verilog_alu.v", render_file!("examples/verilog_alu.muro")},
        {"gpu_fold.v", render_file!("test/fixtures/verilog/gpu_fold.muro")},
        {"extended_rtl.v", ext_v}
      ]

      for {fname, src} <- rtl_files do
        dir = tmp_dir()
        vfile = Path.join(dir, fname)
        File.write!(vfile, src)

        # One book is one file of several top-level modules. DECLFILENAME and
        # MULTITOP are fatal on that shape. Other -Wall warnings stay fatal.
        {out, status} =
          System.cmd(
            verilator,
            ["--lint-only", "-Wall", "-Wno-DECLFILENAME", "-Wno-MULTITOP", vfile],
            stderr_to_stdout: true
          )

        assert status == 0, "verilator lint failed on #{fname}:\n#{out}"
      end
    end

    if yosys do
      {ext_v, _ext_ir} = compile_extended_rtl_book!()

      # Full `synth` on `verilog_alu.v` and `gpu_fold.v`; `synth -noabc` on
      # `extended_rtl.v` so 128-bit `cmulI` and 64-bit `cmul64` run full
      # techmap and `check -assert` without spending minutes inside `abc`.
      yosys_jobs = [
        {"verilog_alu.v", render_file!("examples/verilog_alu.muro"),
         "hierarchy -check; proc; synth"},
        {"gpu_fold.v", render_file!("test/fixtures/verilog/gpu_fold.muro"),
         "hierarchy -check; proc; synth"},
        {"extended_rtl.v", ext_v, "hierarchy -check; proc; synth -noabc; check -assert"}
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
