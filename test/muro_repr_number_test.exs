defmodule Muro.ReprNumberTest do
  use ExUnit.Case, async: false

  alias Muro.{Check, Emit, Parser}

  test "wide, to, decimal, and signed parse, and integer else stays integer" do
    assert {:ok, [repr]} =
             Parser.parse("""
             repr Demo := map {
               "a" => integer,
               "b" => integer else 0,
               "c" => integer string,
               "d" => integer wide,
               "e" => integer string wide,
               "f" => integer to 4000000000,
               "g" => integer string to 9,
               "h" => decimal 3,
               "i" => decimal string 2 wide,
               "j" => decimal 3 to 4000000000,
               "k" => signed,
               "l" => signed string,
               "m" => signed wide,
               "n" => signed to 12,
               "o" => signed decimal 2,
               "p" => signed decimal string 3 wide,
               "q" => signed decimal string 3 to 99
             }
             """)

    assert repr.body ==
             {:map, false,
              [
                {"a", {:integer}},
                {"b", {:else, {:integer}, {:numeral, 0}}},
                {"c", {:integer_string}},
                {"d", {:integer, :wide}},
                {"e", {:integer_string, :wide}},
                {"f", {:integer, {:to, 4_000_000_000}}},
                {"g", {:integer_string, {:to, 9}}},
                {"h", {:decimal, 3, :cap}},
                {"i", {:decimal_string, 2, :wide}},
                {"j", {:decimal, 3, {:to, 4_000_000_000}}},
                {"k", {:signed, {:integer}}},
                {"l", {:signed, {:integer_string}}},
                {"m", {:signed, {:integer, :wide}}},
                {"n", {:signed, {:integer, {:to, 12}}}},
                {"o", {:signed, {:decimal, 2, :cap}}},
                {"p", {:signed, {:decimal_string, 3, :wide}}},
                {"q", {:signed, {:decimal_string, 3, {:to, 99}}}}
              ]}
  end

  test "decimal, signed, and wide stay names outside a repr" do
    assert {:ok, [defn]} = Parser.parse("def decimal : run Nat := 0\n")
    assert defn.name == "decimal"

    assert {:ok, [defn]} = Parser.parse("def signed : run Nat := 0\n")
    assert defn.name == "signed"

    assert {:ok, [defn]} = Parser.parse("def wide : run Nat := 0\n")
    assert defn.name == "wide"

    assert {:ok, [defn]} = Parser.parse("def to : run Nat := 0\n")
    assert defn.name == "to"
  end

  test "wide and to are not combined, and string comes first" do
    assert {:error, "1:26: wide and to are not combined"} =
             Parser.parse("repr Nat := integer wide to 3\n")

    assert {:error, "1:26: wide and to are not combined"} =
             Parser.parse("repr Nat := integer to 3 wide\n")

    assert {:error, "1:26: string comes before wide"} =
             Parser.parse("repr Nat := integer wide string\n")

    assert {:error, "1:26: string comes before to"} =
             Parser.parse("repr Nat := integer to 3 string\n")

    assert {:error, "1:20: unexpected end of file, expected a numeral"} =
             Parser.parse("repr Nat := decimal\n")

    assert {:error, "1:27: unexpected end of file, expected a numeral"} =
             Parser.parse("repr Nat := signed decimal\n")

    assert {:error, "1:27: unexpected end of file, expected a numeral"} =
             Parser.parse("repr Nat := decimal string\n")

    assert {:error, "1:23: unexpected end of file, expected a numeral"} =
             Parser.parse("repr Nat := integer to\n")
  end

  test "the scale, the bound, and the signed type are refused at check time" do
    assert file_msg("repr Nat := decimal 0\n") ==
             "1:1: repr Nat: decimal scale is 0; a whole number is integer"

    assert file_msg("repr Nat := decimal 19\n") ==
             "1:1: repr Nat: decimal scale is 19; the scale is 1 through 18"

    assert file_msg("repr Nat := integer to 0\n") ==
             "1:1: repr Nat: bound is 0; the bound is at least 1"

    assert file_msg("repr Nat := signed\n") ==
             "1:1: repr Nat: signed is only for a type with two constructors that each take one Nat; the first is negative and the second is non-negative"

    assert file_msg("""
           data Box : Type where
             one : Nat → Box
           repr Box := map { "n" => signed }
           """) =~ "does not suit signed"

    assert file_msg("""
           data Pair : Type where
             neg : Nat → Pair
             pos : Nat → Nat → Pair
           repr Pair := signed
           """) =~ "signed is only for a type with two constructors"

    assert file_msg("""
           data Row : Type where
             row : Nat → Row
           repr Row := map { "n" => decimal 3 else 0 }
           """) =~ "else follows boolean, integer, or a type with its own repr, not decimal"

    assert file_msg("""
           data Row : Type where
             row : Nat → Row
           repr Row := map { "n" => integer to 3 else 0 }
           """) =~ "not integer to 3"

    assert file_msg("""
           data Row : Type where
             row : Nat → Row
           repr Row := map { "n" => integer string wide else 0 }
           """) =~ "not integer string wide"

    assert file_msg("repr Nat := boolean\n") == "1:1: repr Nat: Nat is represented by integer"
  end

  test "a decimal and an integer overlap, and a decimal is disjoint from a boolean" do
    assert file_msg("""
           data Pick : Type where
             num : Nat → Pick
             qty : Nat → Pick
           repr Pick := num => integer | qty => decimal 2
           """) =~ "share a host shape"

    src = """
    data Bool : Type where
      true : Bool
      false : Bool
    data Pick : Type where
      flag : Bool → Pick
      qty : Nat → Pick
    repr Bool := boolean
    repr Pick := flag => boolean | qty => decimal 2
    """

    assert is_list(ok!(src))
  end

  test "plain integer is not capped, and the new shapes agree on the cap" do
    mod = compile(row_book())

    assert {:ok, {:plain, 1_000_001}, _} = mod.decode_plain(1_000_001)
    assert {:ok, {:qty, 350}, _} = mod.decode_qty(0.35)
    assert {:ok, {:qty, 350}, _} = mod.decode_qty("0.350")
    assert {:ok, {:cents, 1250}, _} = mod.decode_cents("12.5")
    assert {:ok, {:qty, 2000}, _} = mod.decode_qty(2)
    assert {:ok, {:qty, 2000}, _} = mod.decode_qty("2")
    assert {:ok, {:wide_n, 1_200_000}, _} = mod.decode_wide(1_200_000)
    assert {:ok, {:wide_qty, 1_200_000}, _} = mod.decode_wide_qty(1200)
    assert {:error, {[], {:nat_too_large, 1200}}} = mod.decode_qty(1200)
    assert {:ok, {:item, 48_123_456}, _} = mod.decode_item("48123456")
    assert {:error, {[], {:negative_integer, "-3"}}} = mod.decode_item("-3")
    assert {:ok, {:item, 0}, _} = mod.decode_item("-0")
    assert {:ok, {:neg, 3}, _} = mod.decode_sign(-3)
    assert {:ok, {:pos, 3}, _} = mod.decode_sign(3)
    assert {:ok, {:pos, 0}, _} = mod.decode_sign(0)
    assert {:ok, {:pos, 0}, _} = mod.decode_sign(-0.0)
    assert {:error, {[], {:not_integer, "-0"}}} = mod.decode_sign("-0")
    assert {:ok, {:pos_text, 0}, _} = mod.decode_sign_text("-0")
    assert {:ok, {:neg_text, 3}, _} = mod.decode_sign_text("-3")
    assert {:ok, {:have, 0}, _} = mod.decode_money("-0.00")
    assert {:ok, {:have, 0}, _} = mod.decode_money(-0.0)
    assert {:error, {[], {:too_many_decimal_places, "-0.000"}}} = mod.decode_money("-0.000")
    assert {:ok, {:owe, 1250}, _} = mod.decode_money("-12.50")
    assert {:ok, {:have, 1250}, _} = mod.decode_money("12.50")

    assert {:error, {[], {:too_many_decimal_places, _}}} = mod.decode_qty(0.3501)
    assert {:error, {[], {:too_many_decimal_places, _}}} = mod.decode_qty("0.3500")
    assert {:error, {[], {:too_many_decimal_places, _}}} = mod.decode_qty("0.3501")
    assert {:error, {[], {:not_decimal, "1e-7"}}} = mod.decode_qty("1e-7")
    assert {:error, {[], {:not_decimal, " 1"}}} = mod.decode_qty(" 1")
    assert {:error, {[], {:not_decimal, "+1"}}} = mod.decode_qty("+1")
    assert {:error, {[], {:not_decimal, "1."}}} = mod.decode_qty("1.")
    assert {:error, {[], {:negative_integer, -1}}} = mod.decode_qty(-1)
    assert {:error, {[], {:negative_integer, "-1"}}} = mod.decode_text("-1")
    assert {:error, {[], {:not_integer_string, "-1"}}} = mod.decode_old_text("-1")
    assert {:error, {[], {:not_integer, true}}} = mod.decode_wide(true)
    assert {:error, {[], {:nat_too_large, 1_000_001}}} = mod.decode_capped(1_000_001)
    assert {:error, {[], {:nat_too_large, 11}}} = mod.decode_capped(11)
    assert {:ok, {:bound, 1_000_001}, _} = mod.decode_bound(1_000_001)
    assert {:error, {[], {:not_decimal, 12}}} = mod.decode_text_only(12)

    assert mod.encode_qty({:qty, 350}, empty()) == 0.35
    assert mod.encode_qty({:qty, 2000}, empty()) == 2
    assert mod.encode_text({:text, 350}, empty()) == "0.350"
    assert mod.encode_text({:text, 2000}, empty()) == "2.000"
    assert mod.encode_money({:owe, 1250}, empty()) == -12.5
    assert mod.encode_money_text({:owe_text, 1250}, empty()) == "-12.50"
    assert mod.encode_sign({:neg, 0}, empty()) == 0
    assert mod.encode_sign({:pos, 0}, empty()) == 0
    assert mod.encode_sign({:neg, 3}, empty()) == -3

    for n <- [0, 1, 350, 1000, 2000, 1_000_000] do
      assert {:ok, {:qty, ^n}, _} = mod.decode_qty(mod.encode_qty({:qty, n}, empty()))
      assert {:ok, {:text, ^n}, _} = mod.decode_text(mod.encode_text({:text, n}, empty()))
    end

    assert {:ok, {:pos, 0}, _} = mod.decode_sign(mod.encode_sign({:neg, 0}, empty()))
    assert {:ok, {:neg, 3}, _} = mod.decode_sign(mod.encode_sign({:neg, 3}, empty()))

    mag = 9_007_199_254_740_993

    assert {:error, {[], {:not_exact_decimal, "900719925474099.3"}}} =
             mod.decode_wide_dec("900719925474099.3")

    assert_raise ArgumentError, "not_exact_decimal", fn ->
      mod.encode_wide_dec({:wide_dec, mag}, empty())
    end

    assert {:ok, {:wide_text, ^mag}, _} = mod.decode_wide_text("900719925474099.3")
    assert mod.encode_wide_text({:wide_text, mag}, empty()) == "900719925474099.3"
    assert {:ok, {:pos_wide, 1_200_000}, _} = mod.decode_signed_wide(1_200_000)
    assert {:ok, {:neg_wide, 1_200_000}, _} = mod.decode_signed_wide(-1_200_000)
    assert {:ok, {:cap_qty, 2000}, _} = mod.decode_cap_qty(2)
    assert {:error, {[], {:nat_too_large, 3}}} = mod.decode_cap_qty(3)
    assert {:ok, {:pos_to, 12}, _} = mod.decode_signed_to(12)
    assert {:error, {[], {:nat_too_large, 13}}} = mod.decode_signed_to(13)
  end

  test "a host float uses the shortest decimal, including an exponent" do
    mod = compile(row_book())
    assert {:ok, {:tiny, 1}, _} = mod.decode_tiny(1.0e-7)
    got = mod.encode_tiny({:tiny, 1}, empty())
    assert got == 1.0e-7
    assert {:ok, {:tiny, 1}, _} = mod.decode_tiny(got)
  end

  test "a book that does not use the new shapes does not emit their helpers" do
    src = """
    data Bool : Type where
      true : Bool
      false : Bool
    repr Bool := boolean
    repr Nat := integer
    """

    assert {:ok, source} = emit(src)
    refute source =~ "muro_repr_decode_num"
    refute source =~ "muro_repr_nat_max"
  end

  test "a backend that does not write a repr codec still accepts the book" do
    dir = Path.join(System.tmp_dir!(), "muro-num-ignore-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    path = Path.join(dir, "qty.muro")

    File.write!(path, """
    data Qty : Type where
      qty : Nat → Qty
    repr Qty := decimal 3 wide
    def id : run Nat → Nat :=
      λ (n : Nat) → n
    """)

    on_exit(fn -> File.rm_rf!(dir) end)

    assert {:ok, elixir} = Muro.emit_file(path, QtyIgnore)
    assert elixir =~ "defp muro_repr_decode_num"

    for emit <- [
          &Muro.emit_c/1,
          &Muro.emit_rust/1,
          &Muro.emit_zig/1,
          &Muro.emit_haskell/1,
          &Muro.emit_v/1,
          &Muro.emit_bend/1
        ] do
      assert {:ok, files} = emit.(path)
      body = files |> Enum.map(&File.read!/1) |> Enum.join("\n")
      refute body =~ "muro_repr_decode_num"
      refute body =~ "decimal"
    end
  end

  defp row_book do
    """
    data Sign : Type where
      neg : Nat → Sign
      pos : Nat → Sign
    data SignText : Type where
      neg_text : Nat → SignText
      pos_text : Nat → SignText
    data Plain : Type where
      plain : Nat → Plain
    data Wide : Type where
      wide_n : Nat → Wide
    data Capped : Type where
      capped : Nat → Capped
    data Bound : Type where
      bound : Nat → Bound
    data Item : Type where
      item : Nat → Item
    data OldText : Type where
      old_text : Nat → OldText
    data Text : Type where
      text : Nat → Text
    data TextOnly : Type where
      text_only : Nat → TextOnly
    data Qty : Type where
      qty : Nat → Qty
    data WideQty : Type where
      wide_qty : Nat → WideQty
    data Cents : Type where
      cents : Nat → Cents
    data Tiny : Type where
      tiny : Nat → Tiny
    data Money : Type where
      owe : Nat → Money
      have : Nat → Money
    data MoneyText : Type where
      owe_text : Nat → MoneyText
      have_text : Nat → MoneyText
    data WideDec : Type where
      wide_dec : Nat → WideDec
    data WideText : Type where
      wide_text : Nat → WideText
    data SignedWide : Type where
      neg_wide : Nat → SignedWide
      pos_wide : Nat → SignedWide
    data SignedTo : Type where
      neg_to : Nat → SignedTo
      pos_to : Nat → SignedTo
    data CapQty : Type where
      cap_qty : Nat → CapQty
    repr Plain := integer
    repr Wide := integer wide
    repr Capped := integer to 10
    repr Bound := integer to 1000001
    repr Item := integer string wide
    repr OldText := integer string
    repr Text := decimal string 3
    repr TextOnly := decimal string 3
    repr Qty := decimal 3
    repr WideQty := decimal 3 wide
    repr Cents := decimal string 2
    repr Tiny := decimal 7
    repr Sign := signed
    repr SignText := signed string
    repr Money := signed decimal 2
    repr MoneyText := signed decimal string 2
    repr WideDec := decimal 1 wide
    repr WideText := decimal string 1 wide
    repr SignedWide := signed wide
    repr SignedTo := signed to 12
    repr CapQty := decimal 3 to 2000
    """
  end

  defp empty, do: %{by_name: %{}, by_index: %{}}

  defp compile(src) do
    book = ok!(src)
    compile_source(Emit.emit_module(MuroReprNumber, book), MuroReprNumber)
  end

  defp emit(src) do
    {:ok, Emit.emit_module(MuroReprNumber, ok!(src))}
  end

  defp ok!(src) do
    assert {:ok, book} = Parser.parse(src)
    assert :ok = Check.check_sig(book)
    book
  end

  defp file_msg(src) do
    assert {:ok, book} = Parser.parse(src)
    assert {:error, msg} = Check.check_sig(book)
    msg
  end

  defp compile_source(source, mod) do
    Code.compiler_options(ignore_module_conflict: true)

    {compiled, diagnostics} =
      Code.with_diagnostics(fn ->
        Code.compile_string(source)
      end)

    warnings = for %{severity: :warning, message: message} <- diagnostics, do: message

    if warnings != [] do
      flunk("generated #{inspect(mod)} warned:\n" <> Enum.join(warnings, "\n"))
    end

    [{^mod, _bin}] = compiled

    on_exit(fn ->
      :code.purge(mod)
      :code.delete(mod)
    end)

    mod
  end
end
