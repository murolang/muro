defmodule Muro.EmitPythonReprNumberTest do
  use ExUnit.Case, async: false

  # MURO_PYTEST_PYTHON names the interpreter when it is set. Otherwise
  # this is python3 on PATH. The live tests run that interpreter.
  @python (
            env = System.get_env("MURO_PYTEST_PYTHON")

            cond do
              is_binary(env) and env != "" and File.regular?(env) ->
                env

              is_binary(env) and env != "" ->
                System.find_executable(env)

              true ->
                System.find_executable("python3")
            end
          )

  @python_skip if(is_binary(@python), do: false, else: "python3 is not available")

  @mag 9_007_199_254_740_993
  @huge Integer.pow(10, 40)
  @edge 9_007_199_254_740_992

  test "a book without a number plan does not emit the number codec" do
    src = """
    data Bool : Type where
      true : Bool
      false : Bool
    repr Bool := boolean
    repr Nat := integer
    """

    source = emit_source!(src, "plain.muro")
    refute source =~ "muro_repr_decode_num"
    refute source =~ "muro_repr_exact_dec"
    refute source =~ "_muro_float"
    refute source =~ "import decimal"
    refute source =~ "import math"
    refute source =~ "muro_repr_decode_timestamp"
    refute source =~ "muro_repr_decode_integer_string"
    refute source =~ "muro_repr_borrow_begin"
    refute source =~ "muro_repr_decode_interned"
    refute source =~ "import re"
  end

  test "integer else stays the numeral fallback" do
    src = """
    data Demo : Type where
      demo : Nat → Demo
    repr Demo := map { "n" => integer else 0 }
    """

    source = emit_source!(src, "fallback.muro")
    assert source =~ "muro_repr_keep_nat = True"
    refute source =~ "muro_repr_decode_num"
    refute source =~ "_muro_float"
  end

  test "a plain integer string emits its own codec" do
    src = """
    repr Nat := integer string
    """

    source = emit_source!(src, "old.muro")
    assert source =~ "def muro_repr_decode_integer_string("
    assert source =~ "def muro_repr_encode_integer_string("
    assert source =~ "muro_repr_nat_max = 1000000"
    refute source =~ "muro_repr_decode_num"
    refute source =~ "muro_repr_split_sign"
    refute source =~ "muro_repr_decode_timestamp"
    refute source =~ "muro_repr_borrow_begin"
    refute source =~ "muro_repr_decode_interned"
    refute source =~ "import re"
  end

  test "a run named float does not capture the number helper names" do
    source = emit_source!(collision_book(), "collide.muro")
    assert source =~ "def float("
    assert source =~ "def muro_repr_decode_num("
    assert source =~ "def _muro_float("
    assert source =~ "_muro_float_2 = float"
    assert source =~ "def muro_repr_decode_num_2("
    assert source =~ "muro_repr_decode_num_2("
  end

  @tag skip: @python_skip
  test "python and elixir agree on the number shapes" do
    dir = tmp("rows")
    File.write!(Path.join(dir, "rows.muro"), row_book())
    assert {:ok, [file, _pyi]} = Muro.emit_python(Path.join(dir, "rows.muro"))
    source = File.read!(file)
    assert source =~ "def muro_repr_decode_num("
    refute source =~ "muro_repr_decode_rounded"
    refute source =~ "muro_repr_encode_rounded"
    assert source =~ "_muro_float = float"
    assert source =~ "import json as "
    refute source =~ "import decimal"
    refute source =~ "import math"
    refute source =~ "import re"
    refute source =~ "muro_repr_decode_timestamp"
    refute source =~ "muro_repr_decode_integer_string"
    refute source =~ "muro_repr_borrow_begin"
    refute source =~ "muro_repr_decode_interned"

    mod = compile_elixir(row_book())
    {decodes, encodes} = cases()

    script =
      probe(
        Enum.map(decodes, fn {fun, input} ->
          {"d", fun, py_call(fun, [py_lit(input)]), input}
        end) ++
          Enum.map(encodes, fn {fun, value} ->
            {"e", fun, py_call(fun, [py_lit(value), "m.muro_repr_table_new()"]), value}
          end)
      )

    rows = py_rows!(dir, script)

    Enum.each(decodes, fn {fun, input} ->
      # Plain integer above 1_000_000 is capped on Python and open on Elixir.
      # A boolean book value is the atom `true` in Elixir and the string in Python.
      host? =
        (fun == :decode_plain and input == 1_000_001) or
          (fun == :decode_pick and is_boolean(input))

      unless host? do
        id = id_of("d", fun, input)
        assert_agree(mod, fun, input, :decode, rows[id])
      end
    end)

    Enum.each(encodes, fn {fun, value} ->
      id = id_of("e", fun, value)

      if fun == :encode_wide_dec and value == {:wide_dec, @mag} do
        assert_raise ArgumentError, "not_exact_decimal", fn ->
          apply(mod, fun, [value, empty()])
        end

        assert {:error, [], "not_exact_decimal", @mag} |> result_same?(rows[id]),
               "encode not_exact: #{inspect(rows[id])}"
      else
        assert_agree(mod, fun, value, :encode, rows[id])
      end
    end)

    for n <- [0, 1, 350, 1000, 2000, 1_000_000] do
      wire = mod.encode_qty({:qty, n}, empty())
      assert {:ok, {:qty, ^n}, _} = mod.decode_qty(wire)
      py_wire = rows[id_of("e", :encode_qty, {:qty, n})]
      assert result_same?({:ok, wire}, py_wire), "qty wire #{n}: #{inspect(py_wire)}"
      assert {:ok, {:text, ^n}, _} = mod.decode_text(mod.encode_text({:text, n}, empty()))
    end

    assert {:ok, {:plain, 1_000_001}, _} = mod.decode_plain(1_000_001)
    plain = rows[id_of("d", :decode_plain, 1_000_001)]

    assert result_same?({:error, [], "nat_too_large", 1_000_001}, plain),
           "plain cap: #{inspect(plain)}"

    assert {:ok, {:flag, true}, _} = mod.decode_pick(true)
    assert {:ok, {:flag, false}, _} = mod.decode_pick(false)
    assert rows[id_of("d", :decode_pick, true)]["kind"] == "ok"

    assert rows[id_of("d", :decode_pick, true)]["value"] == %{
             "t" => "t",
             "v" => [box_str("flag"), box_str("true")]
           }

    assert rows[id_of("d", :decode_pick, false)]["value"] == %{
             "t" => "t",
             "v" => [box_str("flag"), box_str("false")]
           }
  end

  @tag skip: @python_skip
  test "python rounds a host float half to even and keeps a string exact" do
    dir = tmp("round")
    File.write!(Path.join(dir, "rows.muro"), round_host_book())
    assert {:ok, [file, _pyi]} = Muro.emit_python(Path.join(dir, "rows.muro"))
    source = File.read!(file)
    assert source =~ "def muro_repr_decode_rounded("
    assert source =~ "def muro_repr_half_even("
    assert source =~ "def muro_repr_encode_rounded("
    refute source =~ "import math"
    refute source =~ "import decimal"

    assert {:ok, book} = Muro.Parser.parse(round_host_book())
    assert :ok = Muro.Check.check_sig(book)
    mod = compile_source(Muro.Emit.emit_module(MuroPyRound, book), MuroPyRound)

    decodes = [
      {:decode_shift, 7.5},
      {:decode_shift, 23 / 3},
      {:decode_shift, 0.1 + 0.2},
      {:decode_fine, 0.1 + 0.2},
      {:decode_fine, 1.2345678901234568e-5},
      {:decode_tie, 1.25},
      {:decode_cents, 1.375},
      {:decode_cents, 1.125},
      {:decode_whole, 2.0},
      {:decode_shift, 2},
      {:decode_shift, "2"},
      {:decode_shift, -0.0},
      {:decode_dust, 1.2345678901234568e-5},
      {:decode_loose, 0.3501},
      {:decode_money, -7.5},
      {:decode_money, -(23 / 3)},
      {:decode_sign, -1.25},
      {:decode_sign_cents, -1.375},
      {:decode_money, -0.0},
      {:decode_shift, "7.666"},
      {:decode_shift, "0.30"},
      {:decode_shift, "7.50"},
      {:decode_shift, "1e-7"},
      {:decode_shift, true},
      {:decode_shift, false},
      {:decode_shift, -7.5},
      {:decode_tight, 7.5},
      {:decode_room, 7.5},
      {:decode_room, 23 / 3},
      {:decode_wide, 10000.5},
      {:decode_fine, 0.1},
      {:decode_coarse, 7.67}
    ]

    encodes = [
      {:encode_shift, {:shift, 750}},
      {:encode_shift, {:shift, 767}},
      {:encode_shift, {:shift, 30}},
      {:encode_money, {:owe, 750}},
      {:encode_fine, {:fine, 12_345_678_901_235}},
      {:encode_fine, {:fine, 300_000_000_000_000_044}},
      {:encode_fine, {:fine, 100_000_000_000_000_000}},
      {:encode_coarse, {:coarse, 76_700_000_000_000_000}}
    ]

    script =
      probe(
        Enum.map(decodes, fn {fun, input} ->
          {"d", fun, py_call(fun, [py_lit(input)]), input}
        end) ++
          Enum.map(encodes, fn {fun, value} ->
            {"e", fun, py_call(fun, [py_lit(value), "m.muro_repr_table_new()"]), value}
          end)
      )

    rows = py_rows!(dir, script)

    Enum.each(decodes, fn {fun, input} ->
      assert_agree(mod, fun, input, :decode, rows[id_of("d", fun, input)])
    end)

    Enum.each(encodes, fn {fun, value} ->
      id = id_of("e", fun, value)

      refused =
        (fun == :encode_fine and value == {:fine, 300_000_000_000_000_044}) or
          (fun == :encode_fine and value == {:fine, 100_000_000_000_000_000}) or
          (fun == :encode_coarse and value == {:coarse, 76_700_000_000_000_000})

      if refused do
        assert_raise ArgumentError, "not_exact_decimal", fn ->
          apply(mod, fun, [value, empty()])
        end

        {_, mag} = value

        assert result_same?({:error, [], "not_exact_decimal", mag}, rows[id]),
               "encode not_exact: #{inspect(rows[id])}"
      else
        assert_agree(mod, fun, value, :encode, rows[id])
      end
    end)

    out =
      py!(dir, """
      import rows as m
      assert m.decode_shift(float("nan"))["error"]["reason"]["k"] == "not_decimal"
      assert m.decode_shift(float("inf"))["error"]["reason"]["k"] == "not_decimal"
      assert m.decode_shift(float("-inf"))["error"]["reason"]["k"] == "not_decimal"
      assert m.decode_shift(True)["error"]["reason"]["k"] == "not_decimal"
      """)

    assert out == ""
  end

  @tag skip: @python_skip
  test "colliding run names still decode a decimal" do
    dir = tmp("collide")
    File.write!(Path.join(dir, "collide.muro"), collision_book())
    assert {:ok, _} = Muro.emit_python(Path.join(dir, "collide.muro"))

    out =
      py!(dir, """
      import collide as m
      assert m.float(3) == 3
      assert m.muro_repr_decode_num(4) == 4
      assert m._muro_float(5) == 5
      got = m.decode_qty(0.35)
      assert got["ok"]["value"] == ("qty", 350), got
      assert m.encode_qty(("qty", 350), m.muro_repr_table_new())["ok"] == 0.35
      assert m.decode_qty(float("inf"))["error"]["reason"]["k"] == "not_decimal"
      assert m.decode_qty(float("nan"))["error"]["reason"]["k"] == "not_decimal"
      assert m.decode_qty(float("-inf"))["error"]["reason"]["k"] == "not_decimal"
      """)

    assert out == ""
  end

  @tag skip: @python_skip
  test "integer else still decodes in python" do
    dir = tmp("fallback")

    src = """
    data Demo : Type where
      demo : Nat → Demo
    repr Demo := map { "n" => integer else 0 }
    """

    File.write!(Path.join(dir, "fallback.muro"), src)
    assert {:ok, _} = Muro.emit_python(Path.join(dir, "fallback.muro"))

    py!(dir, """
    import fallback as m
    assert m.decode_demo({"n": 4})["ok"]["value"] == ("demo", 4)
    assert m.decode_demo({"n": "x"})["ok"]["value"] == ("demo", 0)
    bad = m.decode_demo({"n": 1000001})
    assert bad["error"]["path"] == ["n"], bad
    assert bad["error"]["reason"]["k"] == "nat_too_large", bad
    assert bad["error"]["reason"]["value"] == 1000001
    """)
  end

  @tag skip: @python_skip
  test "python and elixir agree on digit strings past the 4,300-digit limit" do
    dir = tmp("digits")
    File.write!(Path.join(dir, "rows.muro"), row_book())
    assert {:ok, [file, _pyi]} = Muro.emit_python(Path.join(dir, "rows.muro"))
    source = File.read!(file)
    assert source =~ "def muro_repr_digits_int("
    assert source =~ "def muro_repr_digits_text("
    refute source =~ "set_int_max_str_digits"

    mod = compile_elixir(row_book())
    zeros = String.duplicate("0", 5000)
    big = "1" <> zeros
    long = String.duplicate("9", 5001)
    pow = Integer.pow(10, 5000)

    decodes = [
      {:decode_item, big},
      {:decode_item, zeros},
      {:decode_item, "-" <> zeros},
      {:decode_sign_text, zeros},
      {:decode_sign_text, "-" <> zeros},
      {:decode_sign_text, "-" <> big},
      {:decode_qty, long},
      {:decode_qty, big <> ".000"},
      {:decode_text, long}
    ]

    encodes = [
      {:encode_item, {:item, pow}},
      {:encode_item, {:item, pow - 1}},
      {:encode_sign_text, {:neg_text, pow}},
      {:encode_text, {:text, pow}},
      {:encode_wide_text, {:wide_text, pow + 5}},
      {:encode_wide_qty, {:wide_qty, pow}}
    ]

    script =
      big_probe(
        Enum.map(decodes, fn {fun, input} ->
          {"d", fun, "m.#{fun}(#{py_str(input)})", input}
        end) ++
          Enum.map(encodes, fn {fun, {tag, mag}} ->
            {"e", fun,
             "m.#{fun}((#{py_str(Atom.to_string(tag))}, #{big_py(mag)}), m.muro_repr_table_new())",
             {tag, mag}}
          end)
      )

    rows = py_rows!(dir, script)
    refute Map.has_key?(rows, "raised"), inspect(rows["raised"])

    Enum.each(decodes, fn {fun, input} ->
      assert_agree(mod, fun, input, :decode, rows[id_of("d", fun, input)])
    end)

    Enum.each(encodes, fn {fun, value} ->
      assert_agree(mod, fun, value, :encode, rows[id_of("e", fun, value)])
    end)

    assert {:ok, {:item, ^pow}, _} = mod.decode_item(big)
    assert {:ok, {:item, 0}, _} = mod.decode_item(zeros)
    assert {:ok, {:item, 0}, _} = mod.decode_item("-" <> zeros)
    assert {:error, {[], {:nat_too_large, ^long}}} = mod.decode_qty(long)
    assert ^big = mod.encode_item({:item, pow}, empty())

    capped = rows[id_of("d", :decode_qty, long)]
    assert capped["kind"] == "error" and capped["k"] == "nat_too_large", inspect(capped)
    assert rows[id_of("e", :encode_item, {:item, pow})]["value"] == box_str(big)
  end

  @tag skip: @python_skip
  test "runs named like the chunked digit helpers do not capture them" do
    src = """
    data Item : Type where
      item : Nat → Item
    repr Item := integer string wide
    def muro_repr_digits_int : run Nat → Nat :=
      λ (n : Nat) → n
    def muro_repr_digits_text : run Nat → Nat :=
      λ (n : Nat) → n
    """

    dir = tmp("digits-collide")
    File.write!(Path.join(dir, "collide.muro"), src)
    assert {:ok, _} = Muro.emit_python(Path.join(dir, "collide.muro"))

    py!(
      dir,
      big_py_defs() <>
        """
        import collide as m
        assert m.muro_repr_digits_int(3) == 3
        assert m.muro_repr_digits_text(3) == 3
        big = "1" + "0" * 5000
        got = m.decode_item(big)
        assert got["ok"]["value"] == ("item", big_int(big)), got
        assert m.encode_item(("item", big_int(big)), m.muro_repr_table_new())["ok"] == big
        """
    )
  end

  # Builds a big int from its decimal text in 1,000-digit chunks, so the
  # probe itself never trips the 4,300-digit conversion limit.
  defp big_py_defs do
    """
    def big_int(text):
        text = text.lstrip("0") or "0"
        acc = 0
        start = 0
        while start < len(text):
            chunk = text[start:start + 1000]
            acc = acc * 10 ** len(chunk) + int(chunk)
            start += 1000
        return acc

    def big_text(n):
        if n.bit_length() < 13000:
            return str(n)
        base = 10 ** 1000
        parts = []
        while n >= base:
            n, rest = divmod(n, base)
            parts.append(str(rest).rjust(1000, "0"))
        return str(n) + "".join(reversed(parts))

    """
  end

  defp big_py(n) when n < 1_000_000_000, do: Integer.to_string(n)
  defp big_py(n), do: "big_int(#{py_str(Integer.to_string(n))})"

  defp big_probe(items) do
    lines =
      Enum.map_join(items, "\n", fn {kind, fun, call, value} ->
        op = if kind == "d", do: "show_decode", else: "show_encode"
        id = py_str(id_of(kind, fun, value))
        "    cases.append(dict(id=#{id}, **#{op}(#{call})))"
      end)

    """
    import json
    import rows as m

    """ <>
      big_py_defs() <>
      """

      def box(v):
          if v is True:
              return {"t": "b", "v": True}
          if v is False:
              return {"t": "b", "v": False}
          if v is None:
              return {"t": "n"}
          if type(v) is int:
              return {"t": "i", "v": big_text(v)}
          if type(v) is float:
              return {"t": "f", "v": repr(v)}
          if type(v) is str:
              return {"t": "s", "v": v}
          if type(v) is tuple:
              return {"t": "t", "v": [box(x) for x in v]}
          if type(v) is list:
              return {"t": "l", "v": [box(x) for x in v]}
          raise AssertionError(type(v).__name__)

      def show(result):
          if "error" in result:
              e = result["error"]
              return {"kind": "error", "path": box(e["path"]), "k": e["reason"]["k"], "value": box(e["reason"]["value"])}
          return {"kind": "ok", "value": box(result["ok"]["value"])}

      def show_decode(result):
          return show(result)

      def show_encode(result):
          if "error" in result:
              return show(result)
          return {"kind": "ok", "value": box(result["ok"])}

      cases = []
      try:
      #{lines}
      except Exception as e:
          cases.append({"id": "raised", "kind": "raised", "error": type(e).__name__ + ": " + str(e)})
      print(json.dumps(cases))
      """
  end

  defp cases do
    decodes = [
      {:decode_qty, 0.35},
      {:decode_qty, "0.350"},
      {:decode_cents, "12.5"},
      {:decode_qty, 2},
      {:decode_qty, "2"},
      {:decode_wide, 1_200_000},
      {:decode_wide_qty, 1200},
      {:decode_wide_qty, 1200.0},
      {:decode_qty, 1200},
      {:decode_item, "48123456"},
      {:decode_item, "000360"},
      {:decode_item, "-3"},
      {:decode_item, "-0"},
      {:decode_item, "1" <> String.duplicate("0", 30)},
      {:decode_sign, -3},
      {:decode_sign, 3},
      {:decode_sign, 0},
      {:decode_sign, -0.0},
      {:decode_sign, "-0"},
      {:decode_sign, 1.0},
      {:decode_sign, 1_000_001},
      {:decode_sign_text, "-0"},
      {:decode_sign_text, "-3"},
      {:decode_money, "-0.00"},
      {:decode_money, -0.0},
      {:decode_money, "-0.000"},
      {:decode_money, "-12.50"},
      {:decode_money, "12.50"},
      {:decode_money, 1.0},
      {:decode_qty, 0.3501},
      {:decode_qty, "0.3500"},
      {:decode_qty, "0.3501"},
      {:decode_qty, "1e-7"},
      {:decode_qty, " 1"},
      {:decode_qty, "+1"},
      {:decode_qty, "1."},
      {:decode_qty, -1},
      {:decode_qty, true},
      {:decode_qty, false},
      {:decode_qty, 1.0},
      {:decode_text, "-1"},
      {:decode_wide, true},
      {:decode_wide, false},
      {:decode_wide, 1.0},
      {:decode_wide, 0.0},
      {:decode_wide, -0.0},
      {:decode_wide, @huge},
      {:decode_wide, @edge},
      {:decode_wide, @edge * 1.0},
      {:decode_capped, 1_000_001},
      {:decode_capped, 11},
      {:decode_capped, -11},
      {:decode_capped, 10},
      {:decode_bound, 1_000_001},
      {:decode_text_only, 12},
      {:decode_text_only, true},
      {:decode_tiny, 1.0e-7},
      {:decode_wide_dec, "900719925474099.3"},
      {:decode_wide_text, "900719925474099.3"},
      {:decode_signed_wide, 1_200_000},
      {:decode_signed_wide, -1_200_000},
      {:decode_cap_qty, 2},
      {:decode_cap_qty, 3},
      {:decode_signed_to, 12},
      {:decode_signed_to, 13},
      {:decode_signed_to, -13},
      {:decode_plain, 3},
      {:decode_plain, 1_000_001},
      {:decode_line, %{"quantity" => 0.35}},
      {:decode_line, %{"quantity" => 1200}},
      {:decode_pick, 0.35},
      {:decode_pick, 1},
      {:decode_pick, "true"},
      {:decode_pick, true},
      {:decode_pick, false}
    ]

    encodes = [
      {:encode_qty, {:qty, 350}},
      {:encode_qty, {:qty, 2000}},
      {:encode_qty, {:qty, 0}},
      {:encode_qty, {:qty, 1}},
      {:encode_qty, {:qty, 1000}},
      {:encode_qty, {:qty, 1_000_000}},
      {:encode_text, {:text, 350}},
      {:encode_text, {:text, 2000}},
      {:encode_text, {:text, 0}},
      {:encode_text, {:text, 1}},
      {:encode_text, {:text, 1000}},
      {:encode_text, {:text, 1_000_000}},
      {:encode_money, {:owe, 1250}},
      {:encode_money, {:have, 0}},
      {:encode_money_text, {:owe_text, 1250}},
      {:encode_sign, {:neg, 0}},
      {:encode_sign, {:pos, 0}},
      {:encode_sign, {:neg, 3}},
      {:encode_sign_text, {:pos_text, 0}},
      {:encode_sign_text, {:neg_text, 3}},
      {:encode_tiny, {:tiny, 1}},
      {:encode_wide, {:wide_n, @huge}},
      {:encode_wide, {:wide_n, @edge}},
      {:encode_item, {:item, 360}},
      {:encode_wide_text, {:wide_text, @mag}},
      {:encode_wide_dec, {:wide_dec, @mag}},
      {:encode_signed_wide, {:neg_wide, 1_200_000}},
      {:encode_cap_qty, {:cap_qty, 2000}},
      {:encode_cents, {:cents, 1250}}
    ]

    {decodes, encodes}
  end

  defp assert_agree(mod, fun, input, :decode, py) do
    elx = elx_decode(mod, fun, input)

    assert result_same?(elx, py), """
    #{fun} #{inspect(input)}
    elixir: #{inspect(elx)}
    python: #{inspect(py)}
    """
  end

  defp assert_agree(mod, fun, value, :encode, py) do
    elx = elx_encode(mod, fun, value)

    assert result_same?(elx, py), """
    #{fun} #{inspect(value)}
    elixir: #{inspect(elx)}
    python: #{inspect(py)}
    """
  end

  defp elx_decode(mod, fun, input) do
    case apply(mod, fun, [input]) do
      {:ok, value, _table} -> {:ok, value}
      {:error, {path, {k, v}}} -> {:error, path, Atom.to_string(k), v}
    end
  end

  defp elx_encode(mod, fun, value), do: {:ok, apply(mod, fun, [value, empty()])}

  defp result_same?({:ok, value}, %{"kind" => "ok", "value" => boxed}), do: same?(value, boxed)

  defp result_same?({:error, path, k, v}, %{
         "kind" => "error",
         "path" => p,
         "k" => k,
         "value" => boxed
       }),
       do: same?(path, p) and same?(v, boxed)

  defp result_same?(_, _), do: false

  defp same?(true, %{"t" => "b", "v" => true}), do: true
  defp same?(false, %{"t" => "b", "v" => false}), do: true
  defp same?(nil, %{"t" => "n"}), do: true
  defp same?(n, %{"t" => "i", "v" => s}) when is_integer(n), do: Integer.to_string(n) == s

  defp same?(f, %{"t" => "f", "v" => hex}) when is_float(f),
    do: Base.encode16(<<f::float-64-big>>, case: :lower) == hex

  defp same?(s, %{"t" => "s", "v" => s}) when is_binary(s), do: true
  defp same?(a, boxed) when is_atom(a), do: same?(Atom.to_string(a), boxed)

  defp same?(t, %{"t" => "t", "v" => xs}) when is_tuple(t) do
    ys = Tuple.to_list(t)
    length(ys) == length(xs) and Enum.all?(Enum.zip(ys, xs), fn {a, b} -> same?(a, b) end)
  end

  defp same?(l, %{"t" => "l", "v" => xs}) when is_list(l) do
    length(l) == length(xs) and Enum.all?(Enum.zip(l, xs), fn {a, b} -> same?(a, b) end)
  end

  defp same?(_, _), do: false

  defp box_str(s), do: %{"t" => "s", "v" => s}

  defp id_of(kind, fun, value), do: kind <> ":" <> Atom.to_string(fun) <> ":" <> inspect(value)

  defp probe(items) do
    lines =
      Enum.map_join(items, "\n", fn {kind, fun, call, value} ->
        op = if kind == "d", do: "show_decode", else: "show_encode"

        "cases.append(dict(id=#{py_str(id_of(kind, fun, value))}, op=#{py_str(if kind == "d", do: "decode", else: "encode")}, **#{op}(#{call})))"
      end)

    """
    import ast, builtins, json, pathlib, struct
    import rows as m

    def box(v):
        if v is True:
            return {"t": "b", "v": True}
        if v is False:
            return {"t": "b", "v": False}
        if v is None:
            return {"t": "n"}
        if type(v) is int:
            return {"t": "i", "v": str(v)}
        if type(v) is float:
            return {"t": "f", "v": struct.pack(">d", v).hex()}
        if type(v) is str:
            return {"t": "s", "v": v}
        if type(v) is tuple:
            return {"t": "t", "v": [box(x) for x in v]}
        if type(v) is list:
            return {"t": "l", "v": [box(x) for x in v]}
        raise AssertionError(type(v).__name__)

    def show_decode(result):
        if "error" in result:
            e = result["error"]
            return {"kind": "error", "path": box(e["path"]), "k": e["reason"]["k"], "value": box(e["reason"]["value"])}
        return {"kind": "ok", "value": box(result["ok"]["value"])}

    def show_encode(result):
        if "error" in result:
            e = result["error"]
            return {"kind": "error", "path": box(e["path"]), "k": e["reason"]["k"], "value": box(e["reason"]["value"])}
        return {"kind": "ok", "value": box(result["ok"])}

    names = set(dir(builtins))

    def bare(source):
        tree = ast.parse(source)
        bad = []
        for node in ast.walk(tree):
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and (
                node.name.startswith("muro_repr_") or node.name.startswith("_muro_")
            ):
                for sub in ast.walk(node):
                    if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name) and sub.func.id in names:
                        bad.append(node.name + " " + sub.func.id)
        return bad

    found = bare(pathlib.Path("rows.py").read_text())
    if found:
        raise SystemExit("bare builtins " + repr(found))

    cases = []
    #{lines}
    print(json.dumps(cases))
    """
  end

  defp py_rows!(dir, script) do
    out = py!(dir, script)
    out |> Jason.decode!() |> Map.new(fn row -> {row["id"], row} end)
  end

  defp py_call(fun, args), do: "m.#{fun}(#{Enum.join(args, ", ")})"

  defp py_lit(true), do: "True"
  defp py_lit(false), do: "False"
  defp py_lit(nil), do: "None"
  defp py_lit(n) when is_integer(n), do: Integer.to_string(n)

  defp py_lit(f) when is_float(f) do
    hex = Base.encode16(<<f::float-64-big>>, case: :lower)
    "struct.unpack('>d', bytes.fromhex('#{hex}'))[0]"
  end

  defp py_lit(s) when is_binary(s), do: py_str(s)
  defp py_lit(a) when is_atom(a), do: py_str(Atom.to_string(a))

  defp py_lit(t) when is_tuple(t) do
    "(#{t |> Tuple.to_list() |> Enum.map_join(", ", &py_lit/1)})"
  end

  defp py_lit(l) when is_list(l), do: "[#{Enum.map_join(l, ", ", &py_lit/1)}]"

  defp py_lit(m) when is_map(m) do
    "{#{Enum.map_join(m, ", ", fn {k, v} -> "#{py_lit(k)}: #{py_lit(v)}" end)}}"
  end

  defp py_str(s) do
    body =
      s
      |> :unicode.characters_to_list()
      |> Enum.map_join(fn
        ?\\ -> "\\\\"
        ?" -> "\\\""
        ?\n -> "\\n"
        ?\r -> "\\r"
        ?\t -> "\\t"
        n when n < 32 -> "\\u" <> String.pad_leading(Integer.to_string(n, 16), 4, "0")
        n -> <<n::utf8>>
      end)

    "\"" <> body <> "\""
  end

  defp round_host_book do
    """
    data Shift : Type where
      shift : Nat → Shift
    data Fine : Type where
      fine : Nat → Fine
    data Tie : Type where
      tie : Nat → Tie
    data Cents : Type where
      cents : Nat → Cents
    data Whole : Type where
      whole : Nat → Whole
    data Dust : Type where
      dust : Nat → Dust
    data Loose : Type where
      loose : Nat → Loose
    data Money : Type where
      owe : Nat → Money
      have : Nat → Money
    data Sign : Type where
      down : Nat → Sign
      up : Nat → Sign
    data SignCents : Type where
      owe_c : Nat → SignCents
      have_c : Nat → SignCents
    data Tight : Type where
      tight : Nat → Tight
    data Room : Type where
      room : Nat → Room
    data Wide : Type where
      wide : Nat → Wide
    data Coarse : Type where
      coarse : Nat → Coarse
    repr Shift := decimal 2 rounded
    repr Fine := decimal 18 rounded wide
    repr Tie := decimal 1 rounded
    repr Cents := decimal 2 rounded
    repr Whole := decimal 3 rounded
    repr Dust := decimal 2 rounded
    repr Loose := decimal 3 rounded
    repr Money := signed decimal 2 rounded
    repr Sign := signed decimal 1 rounded
    repr SignCents := signed decimal 2 rounded
    repr Tight := decimal 2 rounded to 100
    repr Room := decimal 2 rounded to 760
    repr Wide := decimal 2 rounded wide
    repr Coarse := decimal 16 rounded wide
    """
  end

  defp collision_book do
    """
    data Qty : Type where
      qty : Nat → Qty
    repr Qty := decimal 3
    def float : run Nat → Nat :=
      λ (n : Nat) → n
    def muro_repr_decode_num : run Nat → Nat :=
      λ (n : Nat) → n
    def _muro_float : run Nat → Nat :=
      λ (n : Nat) → n
    """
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
    data Line : Type where
      line : Nat → Line
    data Bool : Type where
      true : Bool
      false : Bool
    data Pick : Type where
      flag : Bool → Pick
      amount : Nat → Pick
    repr Plain := integer
    repr Wide := integer wide
    repr Capped := integer to 10
    repr Bound := integer to 1000001
    repr Item := integer string wide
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
    repr Line := map { "quantity" => decimal 3 }
    repr Bool := boolean
    repr Pick := flag => boolean | amount => decimal 2
    """
  end

  defp empty, do: %{by_name: %{}, by_index: %{}}

  defp emit_source!(src, name) do
    assert {:ok, [file, _pyi]} = emit_try(src, name)
    File.read!(file)
  end

  defp emit_try(src, name) do
    dir = tmp(Path.basename(name, ".muro"))
    path = Path.join(dir, name)
    File.write!(path, src)
    Muro.emit_python(path)
  end

  defp compile_elixir(src) do
    assert {:ok, book} = Muro.Parser.parse(src)
    assert :ok = Muro.Check.check_sig(book)
    source = Muro.Emit.emit_module(MuroPyNumRows, book)
    compile_source(source, MuroPyNumRows)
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

  defp tmp(name) do
    dir =
      Path.join(System.tmp_dir!(), "muro-py-num-#{name}-#{System.unique_integer([:positive])}")

    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end

  defp py!(dir, script) do
    File.write!(Path.join(dir, "_probe.py"), script)

    {out, code} =
      System.cmd(@python, ["_probe.py"],
        cd: dir,
        env: py_env(dir),
        stderr_to_stdout: true
      )

    assert code == 0, out
    out
  end

  defp py_env(dir) do
    System.get_env()
    |> Enum.reject(fn {key, _} -> String.starts_with?(key, "MURO_IMPL_") end)
    |> Map.new()
    |> Map.merge(%{"PYTHONPATH" => dir, "PYTHONDONTWRITEBYTECODE" => "1"})
  end
end
