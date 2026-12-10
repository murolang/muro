defmodule Muro.F32Test do
  use ExUnit.Case, async: true

  alias Muro.{Check, F32, IR, Parser, Print}

  # Binary32 division through binary64 stays correctly rounded: the wider
  # format has at least twice the precision (Figueroa; Roux, including
  # underflow). These pins are the integer significand path. The decimal
  # below is the case an f64 parse then float-32 gets wrong.

  @one 0x3F800000
  @half 0x3F000000
  @tenth 0x3DCCCCCD
  @fifth 0x3E4CCCCD
  @three_tenths 0x3E99999A
  @third 0x3EAAAAAB
  @neg_zero 0x80000000
  @pos_inf 0x7F800000
  @neg_inf 0xFF800000
  @nan 0x7FC00000
  @max_finite 0x7F7FFFFF

  test "literals store round-to-nearest-even bits" do
    assert lit("f32 0.0") == {:f32, {:flit, 0}, []}
    assert lit("f32 0") == {:f32, {:flit, 0}, []}
    assert lit("f32 0.5") == {:f32, {:flit, @half}, []}
    assert lit("f32 1.0") == {:f32, {:flit, @one}, []}
    assert lit("f32 0.1") == {:f32, {:flit, @tenth}, []}
    assert lit("f32 -0.0") == {:f32, {:flit, @neg_zero}, []}
    refute lit("f32 -0.0") == lit("f32 0.0")

    long = "f32 0.1000000000000000055511151231257827021181583404541015625"
    assert lit(long) == lit("f32 0.1")
  end

  test "a decimal just above the midpoint does not take the f64 rounding" do
    # 1 + 2^-24 is the exact midpoint of 1 and the next binary32.
    # The integer path ties that to even. One digit above rounds away.
    tie = "1.000000059604644775390625"
    above = "1.000000059604644775390626"
    below = "1.000000059604644775390624"

    assert bits_of(tie) == @one
    assert bits_of(below) == @one
    assert bits_of(above) == @one + 1

    {f, ""} = Float.parse(above)
    <<f64_path::32>> = <<f::float-32>>
    assert f64_path == @one
    refute f64_path == bits_of(above)
  end

  test "a bare name f32 is an identifier" do
    assert {:ok, [_]} =
             Parser.parse("def t : run Π (f32 : Nat) → Nat := λ (f32 : Nat) → f32\n")
  end

  test "rejected literals" do
    assert parse_err("f32 nan") =~ "f32 nan"
    assert parse_err("f32 NaN") =~ "f32 nan"
    assert parse_err("f32 inf") =~ "f32 inf"
    assert parse_err("f32 -inf") =~ "f32 inf"
    assert parse_err("f32 infinity") =~ "f32 inf"
    assert parse_err("f32 1e39") =~ "f32 literal is not finite"
    assert parse_err("f32 -1e39") =~ "f32 literal is not finite"
    assert parse_err("f32 0x1") =~ "f32 hex literal"
    assert parse_err("f32 0X1.0p1") =~ "f32 hex literal"
    assert parse_err("f32 1.0x") =~ "trailing junk"
    assert parse_err("f32 1.0.2") =~ "trailing junk"
    assert parse_err("f32 1-2") =~ "trailing junk"
    assert parse_err("f32 .5") =~ "expected a decimal"
    assert parse_err("f32 5.") =~ "expected a decimal"
    assert parse_err("f32 1e") =~ "expected a decimal"
    assert parse_err("f32 1e1000000000") =~ "f32 exponent overflow"
    assert parse_err("f32 1e10001") =~ "f32 exponent overflow"
  end

  test "print then parse keeps the bits, including minus zero" do
    for src <- ["f32 0.0", "f32 -0.0", "f32 0.1", "f32 0.5", "f32 1.0", "f32 -1.0"] do
      body = lit(src)
      printed = Print.term(body)
      assert lit(printed) == body
    end

    assert Print.term(lit("f32 -0.0")) == "f32 -0.0"
    assert Print.term(lit("f32 0.0")) == "f32 0.0"
  end

  test "format then parse covers the finite grid" do
    for exp <- [0, 1, 23, 127, 254],
        frac <- [0, 1, 0x400000, 0x7FFFFF],
        sign <- [0, 1] do
      bits = bor_sign(sign, exp, frac)

      if F32.finite?(bits) do
        {:ok, again, ""} = F32.take_literal(F32.format(bits))
        assert again == bits
      end
    end
  end

  test "a run fadd checks, and so does a comparison" do
    assert check("""
           def add : run Π (x : F32) → Π (y : F32) → F32 :=
             λ (x : F32) → λ (y : F32) → fadd x y
           """) == :ok

    assert check("""
           def neg : run Π (x : F32) → F32 :=
             λ (x : F32) → fneg x
           """) == :ok

    assert check("""
           def cmp : run Π (x : F32) → Π (y : F32) → WBool :=
             λ (x : F32) → λ (y : F32) → flt x y
           """) == :ok

    assert check("""
           def specAdd : spec F32 := fadd (f32 1.0) (f32 0.5)
           """) == :ok
  end

  test "fadd on U32 is rejected" do
    assert {:error, msg} =
             check("""
             def bad : run Π (x : U32) → Π (y : U32) → F32 :=
               λ (x : U32) → λ (y : U32) → fadd x y
             """)

    assert msg =~ "bad"
    refute msg =~ "out of fuel"
  end

  test "a bad arity is a check failure" do
    assert {:ok, [d]} =
             Parser.parse("""
             def add : run Π (x : F32) → F32 :=
               λ (x : F32) → fneg x
             """)

    {:lam, q, a, x, {:f32, :fneg, [arg]}} = d.body

    one = %{d | body: {:lam, q, a, x, {:f32, :fadd, [arg]}}}
    assert {:error, msg} = Check.check_sig([one])
    assert msg =~ "f32 operator takes two arguments"

    three = %{d | body: {:lam, q, a, x, {:f32, :fadd, [arg, arg, arg]}}}
    assert {:error, msg} = Check.check_sig([three])
    assert msg =~ "f32 operator takes two arguments"

    extra = %{d | body: {:lam, q, a, x, {:f32, {:flit, 0}, [arg]}}}
    assert {:error, msg} = Check.check_sig([extra])
    assert msg =~ "f32 literal takes no arguments"

    inf = %{d | body: {:lam, q, a, x, {:f32, {:flit, @pos_inf}, []}}}
    assert {:error, msg} = Check.check_sig([inf])
    assert msg =~ "f32 literal is not finite"
  end

  # Identity at F32 is refused by floatIdOk, including refl of a term with
  # itself. Conversion of the operator is the function type around it:
  # refl is checked at that Π, and the bodies are compared pointwise.
  test "beta at F32 converts, and swapped fadd does not" do
    assert check("""
           def same : spec Π (a : F32) →
             {(λ (x : F32) → fadd ((λ (z : F32) → z) x) a) ≡ (λ (x : F32) → fadd x a) : Π (x : F32) → F32} :=
             λ (a : F32) → refl
           """) == :ok

    assert {:error, msg} =
             check("""
             def swap : spec Π (a : F32) → Π (b : F32) →
               {(λ (_ : Unit) → fadd a b) ≡ (λ (_ : Unit) → fadd b a) : Π (_ : Unit) → F32} :=
               λ (a : F32) → λ (b : F32) → refl
             """)

    assert msg =~ "cannot convert"
  end

  test "F32 in run mode is still not promoted" do
    assert {:error, msg} =
             check("""
             def bad : run F32 := F32
             """)

    assert msg =~ "no promotion: F32 is an erased term"
  end

  test "rounding boundary, signed zero, overflow, and division" do
    assert F32.add(@tenth, @fifth) == @three_tenths
    assert F32.add(0, 0) == 0
    assert F32.add(@neg_zero, 0) == 0
    assert F32.add(@neg_zero, @neg_zero) == @neg_zero
    assert F32.sub(@neg_zero, 0) == @neg_zero
    assert F32.neg(0) == @neg_zero
    assert F32.neg(@neg_zero) == 0
    assert F32.min(@neg_zero, 0) == @neg_zero
    assert F32.max(@neg_zero, 0) == 0
    assert F32.min(@tenth, @fifth) == @tenth
    assert F32.max(@tenth, @fifth) == @fifth

    assert F32.add(@max_finite, @max_finite) == @pos_inf
    assert F32.mul(@max_finite, @max_finite) == @pos_inf

    assert F32.div(@one, 0) == @pos_inf
    assert F32.div(F32.neg(@one), 0) == @neg_inf
    assert F32.div(0, F32.neg(@one)) == @neg_zero
    assert F32.div(0, 0) == @nan
    refute F32.finite?(@nan)
    refute F32.finite?(@pos_inf)

    assert F32.div(@one, bits_of("3.0")) == @third
    assert F32.div(@one, bits_of("10.0")) == @tenth
    assert F32.finite?(F32.div(@one, bits_of("3.0")))

    assert F32.rsqrt(@one) == @one
    assert F32.rsqrt(bits_of("4.0")) == @half
    assert F32.rsqrt(0) == @pos_inf
    assert F32.rsqrt(@neg_zero) == @neg_inf
    assert F32.rsqrt(F32.neg(@one)) == @nan

    assert F32.lt(@neg_zero, 0) == false
    assert F32.le(@neg_zero, 0) == true
    assert F32.lt(@nan, @one) == false
    assert F32.le(@nan, @one) == false
    assert F32.lt(@tenth, @fifth) == true
    assert F32.le(@one, @one) == true
  end

  test "the evaluator runs the same bits" do
    funs =
      image("""
      def add : run Π (x : F32) → Π (y : F32) → F32 :=
        λ (x : F32) → λ (y : F32) → fadd x y

      def sub : run Π (x : F32) → Π (y : F32) → F32 :=
        λ (x : F32) → λ (y : F32) → fsub x y

      def mul : run Π (x : F32) → Π (y : F32) → F32 :=
        λ (x : F32) → λ (y : F32) → fmul x y

      def div : run Π (x : F32) → Π (y : F32) → F32 :=
        λ (x : F32) → λ (y : F32) → fdiv x y

      def neg : run Π (x : F32) → F32 :=
        λ (x : F32) → fneg x

      def mn : run Π (x : F32) → Π (y : F32) → F32 :=
        λ (x : F32) → λ (y : F32) → fmin x y

      def mx : run Π (x : F32) → Π (y : F32) → F32 :=
        λ (x : F32) → λ (y : F32) → fmax x y

      def rs : run Π (x : F32) → F32 :=
        λ (x : F32) → frsqrt x

      def lt : run Π (x : F32) → Π (y : F32) → WBool :=
        λ (x : F32) → λ (y : F32) → flt x y

      def le : run Π (x : F32) → Π (y : F32) → WBool :=
        λ (x : F32) → λ (y : F32) → fle x y

      def sum : run F32 := fadd (f32 0.1) (f32 0.2)
      def quot : run F32 := fdiv (f32 1.0) (f32 3.0)
      def zero : run F32 := fdiv (f32 0.0) (f32 0.0)
      def over : run F32 := fdiv (f32 1.0) (f32 0.0)
      def nzero : run F32 := fdiv (f32 0.0) (f32 -1.0)
      def mz : run F32 := f32 -0.0
      """)

    assert IR.Check.check(funs) == :ok
    shared = IR.Share.funs(funs)
    anfed = IR.Anf.funs(funs)

    for image <- [funs, shared, anfed] do
      assert IR.Eval.call(image, "sum", []) == {:ok, {:f32, @three_tenths}}
      assert IR.Eval.call(image, "quot", []) == {:ok, {:f32, @third}}
      assert IR.Eval.call(image, "zero", []) == {:ok, {:f32, @nan}}
      assert IR.Eval.call(image, "over", []) == {:ok, {:f32, @pos_inf}}
      assert IR.Eval.call(image, "nzero", []) == {:ok, {:f32, @neg_zero}}
      assert IR.Eval.call(image, "mz", []) == {:ok, {:f32, @neg_zero}}
    end

    a = {:f32, @tenth}
    b = {:f32, @fifth}
    z = {:f32, 0}
    nz = {:f32, @neg_zero}

    assert IR.Eval.call(funs, "add", [a, b]) == {:ok, {:f32, @three_tenths}}
    assert IR.Eval.call(funs, "sub", [{:f32, @one}, {:f32, @half}]) == {:ok, {:f32, @half}}
    assert IR.Eval.call(funs, "mul", [{:f32, @one}, a]) == {:ok, {:f32, @tenth}}

    assert IR.Eval.call(funs, "div", [{:f32, @one}, {:f32, bits_of("3.0")}]) ==
             {:ok, {:f32, @third}}

    assert IR.Eval.call(funs, "div", [{:f32, @one}, z]) == {:ok, {:f32, @pos_inf}}
    assert IR.Eval.call(funs, "div", [z, z]) == {:ok, {:f32, @nan}}
    assert IR.Eval.call(funs, "neg", [z]) == {:ok, {:f32, @neg_zero}}
    assert IR.Eval.call(funs, "mn", [nz, z]) == {:ok, {:f32, @neg_zero}}
    assert IR.Eval.call(funs, "mx", [nz, z]) == {:ok, {:f32, 0}}
    assert IR.Eval.call(funs, "rs", [{:f32, @one}]) == {:ok, {:f32, @one}}
    assert IR.Eval.call(funs, "rs", [{:f32, bits_of("4.0")}]) == {:ok, {:f32, @half}}
    assert IR.Eval.call(funs, "lt", [a, b]) == {:ok, true}
    assert IR.Eval.call(funs, "lt", [nz, z]) == {:ok, false}
    assert IR.Eval.call(funs, "le", [nz, z]) == {:ok, true}

    assert IR.Eval.call(funs, "add", [{:f32, @max_finite}, {:f32, @max_finite}]) ==
             {:ok, {:f32, @pos_inf}}
  end

  defp bits_of(decimal) do
    assert {:ok, bits, ""} = F32.take_literal(decimal)
    bits
  end

  defp lit(src) do
    assert {:ok, [d]} = Parser.parse("def t : run F32 := #{src}\n")
    d.body
  end

  defp parse_err(src) do
    assert {:error, msg} = Parser.parse("def t : run F32 := #{src}\n")
    msg
  end

  defp check(src) do
    assert {:ok, book} = Parser.parse(src)
    Check.check_sig(book)
  end

  defp image(src) do
    assert {:ok, book} = Parser.parse(src)
    assert Check.check_sig(book) == :ok
    assert {:ok, funs} = IR.elaborate(book)
    funs
  end

  defp bor_sign(sign, exp, frac) do
    Bitwise.bor(Bitwise.bsl(sign, 31), Bitwise.bor(Bitwise.bsl(exp, 23), frac))
  end
end
