defmodule Muro.F32 do
  @moduledoc """
  Binary32 bit patterns for the uninterpreted `f32` former.

  The checker only asks `finite?/1`. It does not add, compare, or round.
  Parsing a decimal literal and the operations below are the reference
  the evaluator runs. They are not equations of the type theory.

  Addition, subtraction, multiplication, and negation decode to f64,
  operate, and pack with `float-32`. Each binary32 value is an exact
  f64, and the exact sum of two of them, and the exact product of two
  24-bit significands, rounds correctly on the way back. Division does
  not: the quotient is an integer significand, rounded to nearest even.
  A decimal literal uses that same rounding, so it is not an f64 parse
  packed again. `frsqrt` is `1/sqrt` in f64 and is not correctly rounded.
  """

  import Kernel, except: [div: 2]
  import Bitwise

  @nan 0x7FC00000
  @pos_inf 0x7F800000
  @neg_inf 0xFF800000
  @neg_zero 0x80000000
  @width 0x1_0000_0000
  @max_exp 10_000
  @max_digits 10_000

  def nan, do: @nan
  def pos_inf, do: @pos_inf
  def neg_inf, do: @neg_inf

  @doc """
  True when `n` is below 2^32 and bits 23 through 30 are not all ones.
  The same predicate as `finite32` in `Muro.F32Bits`. Zeros, subnormals,
  finite normals, and both signed zeros pass. An infinity or a NaN fails.
  """
  def finite?(n) when is_integer(n) and n >= 0 do
    n < @width and band(bsr(n, 23), 0xFF) != 0xFF
  end

  def finite?(_), do: false

  @doc """
  Take one decimal literal from the front of `s`.

  The shape is an optional sign, digits, an optional `.` and digits, and
  an optional `e` or `E` with an optional sign and digits. A missing
  digit run, a hex form, `nan`, `inf`, and an exponent the parser will
  not build are errors. A value that rounds to an infinity is
  `f32 literal is not finite`.
  """
  def take_literal(s) when is_binary(s) do
    {sign, rest} = take_sign(s)

    cond do
      hex?(rest) ->
        {:error, "f32 hex literal"}

      special?(rest, "nan") ->
        {:error, "f32 nan"}

      special?(rest, "inf") or special?(rest, "infinity") ->
        {:error, "f32 inf"}

      true ->
        take_decimal(sign, rest)
    end
  end

  @doc """
  A decimal that parses back to the same bits. Finite zeros print as
  `0.0` and `-0.0`. A non-finite pattern prints as `f32#` and hex, which
  `take_literal/1` refuses.
  """
  def format(bits) when is_integer(bits) and bits >= 0 and bits < @width do
    cond do
      not finite?(bits) ->
        "f32#" <> Integer.to_string(bits, 16)

      bits == 0 ->
        "0.0"

      bits == @neg_zero ->
        "-0.0"

      true ->
        {:num, sign, sig, pow} = decode(bits)
        body = if pow >= 0, do: integer_digits(sig <<< pow), else: fraction_digits(sig, -pow)
        if sign == 1, do: "-" <> body, else: body
    end
  end

  def neg(bits), do: bxor(mask(bits), @neg_zero)

  def add(a, b), do: add_bits(mask(a), mask(b))

  def sub(a, b), do: add(a, neg(b))

  def mul(a, b), do: mul_bits(mask(a), mask(b))

  def div(a, b), do: div_bits(mask(a), mask(b))

  def min(a, b), do: pick(mask(a), mask(b), :min)

  def max(a, b), do: pick(mask(a), mask(b), :max)

  @doc """
  IEEE `<`. A NaN is unordered, so the result is false. Signed zeros
  compare equal. `min/2` still orders `-0` below `+0`.
  """
  def lt(a, b) do
    a = mask(a)
    b = mask(b)
    not (nan?(a) or nan?(b)) and ieee_less?(a, b)
  end

  @doc """
  IEEE `<=`. A NaN is unordered, so the result is false. Signed zeros
  compare equal.
  """
  def le(a, b) do
    a = mask(a)
    b = mask(b)
    not (nan?(a) or nan?(b)) and not ieee_less?(b, a)
  end

  def rsqrt(bits), do: rsqrt_bits(mask(bits))

  defp mask(bits) when is_integer(bits) and bits >= 0, do: band(bits, @width - 1)

  defp take_sign(<<?+, rest::binary>>), do: {0, rest}
  defp take_sign(<<?-, rest::binary>>), do: {1, rest}
  defp take_sign(s), do: {0, s}

  defp hex?(<<?0, x, _::binary>>) when x in [?x, ?X], do: true
  defp hex?(_), do: false

  defp special?(s, word) do
    n = byte_size(word)

    byte_size(s) >= n and
      String.downcase(binary_part(s, 0, n)) == word and
      boundary?(binary_part(s, n, byte_size(s) - n))
  end

  # The next character ends the token. `-` continues an identifier in the
  # parser, so `1-2` is not one literal, while `1e-2` consumes the sign.
  defp boundary?(""), do: true
  defp boundary?(<<c, _::binary>>), do: not ident_continue?(c)

  defp ident_continue?(c),
    do: c in ?a..?z or c in ?A..?Z or c in ?0..?9 or c in [?_, ?-, ?']

  defp take_decimal(sign, s) do
    with {:ok, int_digits, s1} <- take_digits(s),
         {:ok, frac_digits, s2} <- take_frac(s1) do
      if int_digits == "" do
        {:error, "expected a decimal"}
      else
        finish_decimal(sign, int_digits, frac_digits, s2)
      end
    else
      :overflow -> {:error, "f32 exponent overflow"}
      :error -> {:error, "expected a decimal"}
    end
  end

  defp take_frac(<<?., rest::binary>>) do
    case take_digits(rest) do
      {:ok, "", _} -> :error
      {:ok, digits, rest1} -> {:ok, digits, rest1}
      :overflow -> :overflow
    end
  end

  defp take_frac(s), do: {:ok, "", s}

  defp finish_decimal(sign, int_digits, frac_digits, s) do
    case take_exp(s) do
      {:error, _} = err ->
        err

      {:ok, exp, rest} ->
        digits = int_digits <> frac_digits

        if String.length(digits) > @max_digits do
          {:error, "f32 exponent overflow"}
        else
          coeff = String.to_integer(digits)
          dec_exp = exp - String.length(frac_digits)
          pack_decimal(sign, coeff, dec_exp, rest)
        end
    end
  end

  defp take_exp(<<e, rest::binary>>) when e in [?e, ?E] do
    {esign, rest1} = take_sign(rest)

    case take_digits(rest1) do
      :overflow ->
        {:error, "f32 exponent overflow"}

      {:ok, "", _} ->
        {:error, "expected a decimal"}

      {:ok, digits, rest2} ->
        if String.length(digits) > 9 do
          {:error, "f32 exponent overflow"}
        else
          n = String.to_integer(digits)
          n = if esign == 1, do: -n, else: n

          if abs(n) > @max_exp,
            do: {:error, "f32 exponent overflow"},
            else: {:ok, n, rest2}
        end
    end
  end

  defp take_exp(s), do: {:ok, 0, s}

  defp take_digits(s), do: take_digits(s, 0, "")

  defp take_digits(<<c, rest::binary>>, n, acc) when c in ?0..?9 and n < @max_digits do
    take_digits(rest, n + 1, <<acc::binary, c>>)
  end

  defp take_digits(<<c, _::binary>>, n, _acc) when c in ?0..?9 and n >= @max_digits do
    :overflow
  end

  defp take_digits(s, _n, acc), do: {:ok, acc, s}

  defp pack_decimal(sign, coeff, dec_exp, rest) do
    cond do
      coeff == 0 ->
        {:ok, sign <<< 31, rest}

      abs(dec_exp) > @max_exp ->
        {:error, "f32 exponent overflow"}

      true ->
        case round_decimal(coeff, dec_exp) do
          :inf -> {:error, "f32 literal is not finite"}
          bits -> {:ok, bor(bits, sign <<< 31), rest}
        end
    end
  end

  # coeff * 10^dec_exp, coeff > 0, rounded to a non-negative pattern.
  defp round_decimal(coeff, dec_exp) when dec_exp >= 0 do
    round_positive(coeff * Integer.pow(10, dec_exp), 1)
  end

  defp round_decimal(coeff, dec_exp) do
    round_positive(coeff, Integer.pow(10, -dec_exp))
  end

  defp integer_digits(n), do: Integer.to_string(n)

  defp fraction_digits(sig, p) do
    digits = Integer.to_string(sig * Integer.pow(5, p))
    n = String.length(digits)

    {head, frac} =
      if p < n do
        String.split_at(digits, n - p)
      else
        {"0", String.duplicate("0", p - n) <> digits}
      end

    head = if head == "", do: "0", else: head
    frac = String.trim_trailing(frac, "0")
    frac = if frac == "", do: "0", else: frac
    head <> "." <> frac
  end

  defp add_bits(a, b) do
    cond do
      nan?(a) or nan?(b) -> @nan
      inf?(a) and inf?(b) and sign_bit(a) != sign_bit(b) -> @nan
      inf?(a) -> a
      inf?(b) -> b
      true -> canon_nan(from_f64(to_f64(a) + to_f64(b)))
    end
  end

  defp mul_bits(a, b) do
    cond do
      nan?(a) or nan?(b) ->
        @nan

      inf?(a) and zero?(b) ->
        @nan

      inf?(b) and zero?(a) ->
        @nan

      inf?(a) or inf?(b) ->
        signed(bxor(sign_bit(a), sign_bit(b)), @pos_inf)

      true ->
        canon_nan(from_f64(to_f64(a) * to_f64(b)))
    end
  end

  defp div_bits(a, b) do
    sa = sign_bit(a)
    sb = sign_bit(b)
    sign = bxor(sa, sb)

    cond do
      nan?(a) or nan?(b) ->
        @nan

      inf?(a) and inf?(b) ->
        @nan

      zero?(a) and zero?(b) ->
        @nan

      inf?(a) ->
        signed(sign, @pos_inf)

      inf?(b) ->
        signed(sign, 0)

      zero?(b) ->
        signed(sign, @pos_inf)

      zero?(a) ->
        signed(sign, 0)

      true ->
        {:num, _, ma, ea} = decode(a)
        {:num, _, mb, eb} = decode(b)
        e = ea - eb

        {num, den} =
          if e >= 0, do: {ma <<< e, mb}, else: {ma, mb <<< -e}

        case round_positive(num, den) do
          :inf -> signed(sign, @pos_inf)
          bits -> signed(sign, bits)
        end
    end
  end

  defp pick(a, b, which) do
    cond do
      nan?(a) and nan?(b) ->
        @nan

      nan?(a) ->
        b

      nan?(b) ->
        a

      less?(a, b) ->
        if which == :min, do: a, else: b

      less?(b, a) ->
        if which == :min, do: b, else: a

      true ->
        # Equal magnitudes. -0 is below +0.
        prefer_neg = which == :min
        if sign_bit(a) == 1 == prefer_neg, do: a, else: b
    end
  end

  defp rsqrt_bits(bits) do
    cond do
      nan?(bits) ->
        @nan

      zero?(bits) ->
        if sign_bit(bits) == 1, do: @neg_inf, else: @pos_inf

      sign_bit(bits) == 1 ->
        @nan

      inf?(bits) ->
        0

      true ->
        canon_nan(from_f64(1.0 / :math.sqrt(to_f64(bits))))
    end
  end

  defp ieee_less?(a, b) do
    if zero?(a) and zero?(b), do: false, else: less?(a, b)
  end

  defp less?(a, b) do
    sa = sign_bit(a)
    sb = sign_bit(b)

    cond do
      sa != sb -> sa == 1
      sa == 0 -> mag(a) < mag(b)
      true -> mag(a) > mag(b)
    end
  end

  defp mag(bits), do: band(bits, 0x7FFFFFFF)
  defp sign_bit(bits), do: bsr(bits, 31)
  defp zero?(bits), do: mag(bits) == 0
  defp inf?(bits), do: mag(bits) == @pos_inf
  defp nan?(bits), do: mag(bits) > @pos_inf

  defp signed(1, bits), do: bor(mag(bits), @neg_zero)
  defp signed(0, bits), do: mag(bits)

  defp canon_nan(bits) do
    if nan?(bits), do: @nan, else: bits
  end

  defp to_f64(bits) do
    <<f::float-32>> = <<bits::32>>
    f
  end

  defp from_f64(f) do
    <<bits::32>> = <<f::float-32>>
    bits
  end

  defp decode(bits) do
    sign = sign_bit(bits)
    exp = band(bsr(bits, 23), 0xFF)
    frac = band(bits, 0x7FFFFF)

    cond do
      exp == 255 -> {:special, sign}
      exp == 0 and frac == 0 -> {:zero, sign}
      exp == 0 -> {:num, sign, frac, -149}
      true -> {:num, sign, bor(frac, 0x800000), exp - 150}
    end
  end

  # Positive rational num/den. `:inf` when the rounded value overflows.
  # A tie rounds to the even significand.
  defp round_positive(num, den) when num > 0 and den > 0 do
    q = floor_log2_ratio(num, den)

    cond do
      q >= 128 ->
        :inf

      q < -150 ->
        0

      q < -126 ->
        round_sub(num, den)

      true ->
        round_normal(num, den, q)
    end
  end

  defp round_normal(num, den, q) do
    {quot, rem, divs} = div_shift(num, den, 23 - q)

    case round_tie(quot, rem, divs) do
      0x1000000 ->
        if q + 1 > 127, do: :inf, else: pack_normal(0x800000, q + 1)

      sig ->
        pack_normal(sig, q)
    end
  end

  defp round_sub(num, den) do
    {quot, rem, divs} = div_shift(num, den, 149)

    case round_tie(quot, rem, divs) do
      sig when sig >= 0x800000 -> 0x00800000
      sig -> sig
    end
  end

  defp pack_normal(sig, q) do
    bor((q + 127) <<< 23, sig - 0x800000)
  end

  defp div_shift(num, den, shift) when shift >= 0 do
    n = num <<< shift
    {Kernel.div(n, den), rem(n, den), den}
  end

  defp div_shift(num, den, shift) do
    d = den <<< -shift
    {Kernel.div(num, d), rem(num, d), d}
  end

  defp round_tie(quot, rem, divs) do
    twice = rem * 2

    cond do
      twice < divs -> quot
      twice > divs -> quot + 1
      band(quot, 1) == 0 -> quot
      true -> quot + 1
    end
  end

  # floor(log2(num/den)). bit_length suggests q0 or a neighbour.
  defp floor_log2_ratio(num, den) do
    q0 = bit_length(num) - bit_length(den)

    q0 =
      cond do
        pow2_mul_le?(q0, den, num) and pow2_mul_le?(q0 + 1, den, num) -> q0 + 1
        pow2_mul_le?(q0, den, num) -> q0
        true -> q0 - 1
      end

    q0
  end

  defp pow2_mul_le?(q, den, num) when q >= 0, do: den <<< q <= num
  defp pow2_mul_le?(q, den, num), do: den <= num <<< -q

  defp bit_length(n) when n > 0 do
    bytes = :binary.encode_unsigned(n)
    <<first, _::binary>> = bytes
    8 * byte_size(bytes) - leading_zeros(first)
  end

  defp leading_zeros(b) when b >= 128, do: 0
  defp leading_zeros(b) when b >= 64, do: 1
  defp leading_zeros(b) when b >= 32, do: 2
  defp leading_zeros(b) when b >= 16, do: 3
  defp leading_zeros(b) when b >= 8, do: 4
  defp leading_zeros(b) when b >= 4, do: 5
  defp leading_zeros(b) when b >= 2, do: 6
  defp leading_zeros(b) when b >= 1, do: 7
  defp leading_zeros(_), do: 8
end
