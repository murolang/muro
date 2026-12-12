defmodule Muro.EmitPythonReprTextTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 180_000

  # MURO_PYTEST_PYTHON names the interpreter when it is set. Otherwise
  # this is python3 on PATH. node is whatever `node` resolves to.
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

  @node System.find_executable("node")

  @both_skip (cond do
                is_binary(@python) and is_binary(@node) -> false
                not is_binary(@python) -> "python3 is not available"
                true -> "node is not available"
              end)

  @stamp "2026-12-09T23:00:00Z"
  @top 253_402_300_799

  setup_all do
    dir = tmp("text")
    path = Path.join(dir, "textbook.muro")
    File.write!(path, book())
    assert {:ok, [py, _pyi]} = Muro.emit_python(path)
    assert {:ok, [mjs, dts, dmts]} = Muro.emit_js(path)
    assert File.read!(dts) == File.read!(dmts)
    mod = compile_elixir(book(), MuroPyText)

    %{
      dir: dir,
      source: File.read!(py),
      js: File.read!(mjs),
      mod: mod
    }
  end

  test "the combined book emits each text shape and no regular-expression import", %{
    source: source,
    js: js
  } do
    assert source =~ "def muro_repr_decode_timestamp("
    assert source =~ "def muro_repr_decode_timestamp_minutes("
    assert source =~ "def muro_repr_decode_integer_string("
    assert source =~ "def muro_repr_borrow_begin("
    assert source =~ "def muro_repr_bin_from("
    assert source =~ "if kind == \"nat\":"
    assert source =~ "muro_repr_nat_max = 1000000"
    assert source =~ "muro_repr_timestamp_max = 253402300799"
    refute source =~ "import re"

    assert js =~ "function muro_repr_decode_timestamp("
    assert js =~ "function muro_repr_decode_integer_string("
    assert js =~ "function muro_repr_borrow_begin("
    assert js =~ "const muro_repr_nat_max = 1_000_000;"
    refute js =~ "Date.parse"
  end

  test "a nat-only interned book does not emit the binary-numeral or timestamp helpers" do
    source =
      emit_source!("""
      data Wrap : Type where
        wrap : Nat → Wrap
      repr Wrap := interned string
      repr Nat := integer
      """)

    assert source =~ "def muro_repr_borrow_begin("
    assert source =~ "def muro_repr_decode_interned("
    refute source =~ "muro_repr_bin_from"
    refute source =~ "kind == \"nat\""
    refute source =~ "muro_repr_decode_timestamp"
    refute source =~ "muro_repr_decode_integer_string"
    refute source =~ "import re"
  end

  test "a timestamp book does not emit the interned table copier" do
    source =
      emit_source!("""
      repr Nat := timestamp
      """)

    assert source =~ "def muro_repr_decode_timestamp("
    assert source =~ "muro_repr_timestamp_max = 253402300799"
    refute source =~ "muro_repr_borrow_begin"
    refute source =~ "muro_repr_decode_integer_string"
    refute source =~ "muro_repr_decode_interned"
    refute source =~ "import re"
  end

  @tag skip: @both_skip
  test "python, javascript, and elixir agree on the text shapes", %{dir: dir, mod: mod} do
    rows = text_cases()
    assert length(rows) >= 80
    File.write!(Path.join(dir, "cases.json"), Jason.encode!(rows))
    py = run_py!(dir, py_probe())
    js = run_node!(dir, js_probe())

    py_cases = Map.new(py["cases"], &{&1["id"], &1})
    js_cases = Map.new(js["cases"], &{&1["id"], &1})
    assert Map.keys(py_cases) |> Enum.sort() == Enum.map(rows, & &1["id"]) |> Enum.sort()
    assert Map.keys(js_cases) |> Enum.sort() == Map.keys(py_cases) |> Enum.sort()

    Enum.each(rows, fn cse ->
      id = cse["id"]
      got_py = Map.drop(py_cases[id], ["id"])
      got_js = Map.drop(js_cases[id], ["id"])
      elx = run_elixir(mod, cse)

      assert got_py == got_js, """
      #{id}
      python: #{inspect(got_py, printable_limit: 400, limit: 50)}
      javascript: #{inspect(got_js, printable_limit: 400, limit: 50)}
      """

      if cse["split"] == "nat_cap" do
        assert got_py["dec"]["kind"] == "error", id
        assert got_py["dec"]["reason"]["k"] == "nat_too_large", id
        assert elx["dec"]["kind"] == "ok", id
      else
        assert got_py == elx, """
        #{id}
        hosts: #{inspect(got_py, printable_limit: 400, limit: 50)}
        elixir: #{inspect(elx, printable_limit: 400, limit: 50)}
        """
      end
    end)

    assert_notes(py["notes"], js["notes"], mod)
  end

  @tag skip: @both_skip
  test "the interned name cap is the index, and a stored name above it still resolves" do
    dir = tmp("cap")
    write_book!(dir, "names.muro", names_book())
    assert {:ok, [py, _pyi]} = Muro.emit_python(Path.join(dir, "names.muro"))
    assert {:ok, [mjs, _, _]} = Muro.emit_js(Path.join(dir, "names.muro"))
    source = File.read!(py)
    js = File.read!(mjs)
    assert source =~ "muro_repr_nat_max = 1000000"
    assert js =~ "const muro_repr_nat_max = 1_000_000;"

    File.write!(
      py,
      String.replace(source, "muro_repr_nat_max = 1000000", "muro_repr_nat_max = 2",
        global: false
      )
    )

    File.write!(
      mjs,
      String.replace(js, "const muro_repr_nat_max = 1_000_000;", "const muro_repr_nat_max = 2;",
        global: false
      )
    )

    run_py!(dir, cap_py())
    run_node!(dir, cap_js())

    limit = compile_limit(2)
    assert {:ok, _, table} = limit.decode_names(["a", "b", "c"])
    assert limit.muro_repr_table_names(table) == ["a", "b", "c"]

    assert limit.decode_names(["a", "b", "c", "d"]) ==
             {:error, {[3], {:too_many_names, 2}}}

    preset = limit.muro_repr_table_new(["a", "b", "c", "d", "e"])
    assert {:ok, {:names, {:cons, 4, nil}}, ^preset} = limit.decode_names(["e"], preset)
    assert {:error, {[0], {:too_many_names, 2}}} = limit.decode_names(["f"], preset)
    assert limit.muro_repr_table_names(preset) == ["a", "b", "c", "d", "e"]
  end

  defp assert_notes(py, js, mod) do
    shared = [
      "rollback",
      "box_ok",
      "fresh",
      "index_key",
      "second",
      "surrogate_wrap",
      "surrogate_key",
      "reserved",
      "no_name",
      "bad_table",
      "encode_missing",
      "minutes_over",
      "encode_neg",
      "encode_bool",
      "big_text",
      "inverse_dec",
      "inverse_enc",
      "row_keeps"
    ]

    Enum.each(shared, fn key ->
      assert py[key] == js[key], """
      note #{key}
      python: #{inspect(py[key], printable_limit: 60)}
      javascript: #{inspect(js[key], printable_limit: 60)}
      """
    end)

    rollback = py["rollback"]
    assert rollback["dec"]["kind"] == "ok"
    assert rollback["dec"]["same"] == true
    assert rollback["dec"]["names"] == ["preset"]
    assert rollback["dec"]["src_names"] == ["preset"]
    assert rollback["dec"]["value"] == box_term({:box, :empty})

    box_ok = py["box_ok"]
    assert box_ok["dec"]["same"] == false
    assert box_ok["dec"]["src_names"] == ["preset"]
    assert box_ok["dec"]["names"] == ["preset", "alice"]
    assert box_ok["dec"]["value"] == box_term({:box, {:item, 1, 3}})

    assert py["index_key"] == %{"key" => "0", "name" => "alice"}

    fresh = py["fresh"]
    assert fresh["dec"]["same"] == false
    assert fresh["dec"]["src_names"] == []
    assert fresh["dec"]["names"] == ["alice"]
    assert fresh["dec"]["value"] == box_term({:wrap, 0})

    second = py["second"]
    assert second["dec"]["same"] == true
    assert second["dec"]["names"] == ["alice"]
    assert second["dec"]["value"] == box_term({:wrap, 0})

    assert py["surrogate_wrap"]["dec"]["reason"]["k"] == "not_string"
    assert py["surrogate_key"]["dec"]["reason"]["k"] == "not_string"

    assert py["reserved"]["enc"]["reason"]["k"] == "reserved_name"

    assert py["reserved"]["enc"]["reason"]["message"]["v"] ==
             "encode_key: name \"*\" is reserved by a sibling constructor"

    assert py["no_name"]["enc"]["reason"]["k"] == "no_name"
    assert py["no_name"]["enc"]["reason"]["message"]["v"] == "encode_wrap: no name for index 1"
    assert py["no_name"]["enc"]["reason"]["index"] == %{"t" => "i", "v" => "1"}

    assert py["bad_table"]["dec"]["reason"]["k"] == "bad_table"

    assert py["bad_table"]["dec"]["reason"]["message"]["v"] ==
             "decode_digits table must be %{by_name: %{}, by_index: %{}}"

    assert py["encode_missing"]["enc"]["reason"]["k"] == "bad_table"

    assert py["minutes_over"]["enc"]["reason"]["k"] == "bad_value"
    assert py["minutes_over"]["enc"]["reason"]["value"] == %{"t" => "i", "v" => "253402300800"}
    assert py["encode_neg"]["enc"]["reason"]["k"] == "bad_value"
    assert py["encode_bool"]["enc"]["reason"]["k"] == "bad_value"

    text = py["big_text"]["enc"]["value"]["v"]
    assert text == "1" <> String.duplicate("0", 4000)

    assert py["inverse_dec"]["dec"]["kind"] == "ok"
    assert py["inverse_dec"]["dec"]["value"] == box_term({:wrap, 0})
    assert py["inverse_enc"]["enc"]["reason"]["k"] == "no_name"

    assert py["row_keeps"]["dec"]["kind"] == "error"
    assert py["row_keeps"]["dec"]["reason"]["k"] == "nat_too_large"
    assert py["row_keeps"]["dec"]["src_names"] == []
    assert {:ok, _, _} = mod.decode_row(row_over(), mod.muro_repr_table_new())

    # A stored index is a non-negative integer. Python refuses any other
    # type. JavaScript passes the stored value to BigInt, which rejects a
    # boolean on some engines and coerces true to 1n on others.
    assert py["bool_index"]["dec"]["kind"] == "error"
    assert py["bool_index"]["dec"]["reason"]["k"] == "bad_value"

    case js["bool_index"]["dec"]["kind"] do
      "thrown" ->
        assert js["bool_index"]["dec"]["name"] == "TypeError"

      "ok" ->
        assert js["bool_index"]["dec"]["value"] == box_term({:wrap, 1})

      other ->
        flunk("javascript boolean index decoded as #{other}")
    end

    assert py["float_index"]["dec"]["kind"] == "error"
    assert py["float_index"]["dec"]["reason"]["k"] == "bad_value"
    assert js["float_index"]["dec"]["kind"] == "ok"
    assert js["float_index"]["dec"]["value"] == box_term({:wrap, 1})

    assert py["str_index"]["dec"]["kind"] == "error"
    assert py["str_index"]["dec"]["reason"]["k"] == "bad_value"
    assert js["str_index"]["dec"]["kind"] == "ok"
    assert js["str_index"]["dec"]["value"] == box_term({:wrap, 0})

    assert py["huge_index"]["enc"]["reason"]["k"] == "no_name"
    assert js["huge_index"]["enc"]["reason"]["k"] == "bad_value"

    assert py["bytes_wrap"]["dec"]["reason"]["k"] == "not_string"
    assert py["bytes_key"]["dec"]["reason"]["k"] == "no_variant"
    bad = <<255>>
    assert mod.decode_wrap(bad) == {:error, {[], {:not_string, bad}}}
    assert mod.decode_key(bad) == {:error, {[], {:not_string, bad}}}

    assert_raise ArgumentError, "encode_wrap: no name for index 1", fn ->
      mod.encode_wrap({:wrap, 1}, mod.muro_repr_table_new())
    end

    assert_raise ArgumentError,
                 "encode_key: name \"*\" is reserved by a sibling constructor",
                 fn ->
                   mod.encode_key({:named, 0}, mod.muro_repr_table_new(["*"]))
                 end

    assert_raise FunctionClauseError, fn ->
      mod.encode_mins({:mins, div(@top, 60) + 1}, mod.muro_repr_table_new())
    end

    assert mod.encode_digits({:digits, Integer.pow(10, 4000)}, mod.muro_repr_table_new()) ==
             text
  end

  defp row_over do
    %{
      "when" => @stamp,
      "qty" => "1",
      "name" => "alice",
      "n" => 1_000_001,
      "amt" => "1"
    }
  end

  defp run_elixir(mod, cse) do
    table = make_table(mod, cse["names"])
    input = host_input(cse["input"], cse["wire"])
    dec_fun = String.to_atom("decode_" <> cse["fun"])

    case apply(mod, dec_fun, [input, table]) do
      {:ok, value, tab} ->
        enc = elixir_encode(mod, cse["fun"], value, tab)

        %{
          "dec" => %{
            "kind" => "ok",
            "value" => box_term(value),
            "names" => mod.muro_repr_table_names(tab),
            "same" => tab == table,
            "src_names" => mod.muro_repr_table_names(table)
          },
          "enc" => enc
        }

      {:error, {path, reason}} ->
        %{
          "dec" => %{
            "kind" => "error",
            "path" => box_wire(path),
            "reason" => reason_map(reason),
            "src_names" => mod.muro_repr_table_names(table)
          },
          "enc" => nil
        }
    end
  end

  defp elixir_encode(mod, fun, value, table) do
    wire = apply(mod, String.to_atom("encode_" <> fun), [value, table])
    %{"kind" => "ok", "value" => box_wire(wire)}
  rescue
    e in [ArgumentError, FunctionClauseError] ->
      %{"kind" => "raised", "name" => Atom.to_string(e.__struct__)}
  end

  defp make_table(mod, nil), do: mod.muro_repr_table_new()
  defp make_table(mod, names), do: mod.muro_repr_table_new(names)

  defp host_input(input, "tuple") when is_list(input), do: List.to_tuple(input)
  defp host_input(input, _), do: input

  defp reason_map({:no_variant, names, value}) do
    %{
      "k" => "no_variant",
      "names" => box_wire(Enum.map(names, &Atom.to_string/1)),
      "value" => box_wire(value)
    }
  end

  defp reason_map({:wrong_tuple_size, size, value}) do
    %{"k" => "wrong_tuple_size", "size" => box_wire(size), "value" => box_wire(value)}
  end

  defp reason_map({:too_many_names, max}), do: %{"k" => "too_many_names", "max" => box_wire(max)}
  defp reason_map({:missing_key, key}), do: %{"k" => "missing_key", "key" => box_wire(key)}
  defp reason_map({:unexpected_key, key}), do: %{"k" => "unexpected_key", "key" => box_wire(key)}
  defp reason_map({k, v}) when is_atom(k), do: %{"k" => Atom.to_string(k), "value" => box_wire(v)}

  # A book term. A nullary constructor is an atom, including `nil`.
  defp box_term(nil), do: %{"t" => "s", "v" => "nil"}
  defp box_term(true), do: %{"t" => "b", "v" => true}
  defp box_term(false), do: %{"t" => "b", "v" => false}
  defp box_term(a) when is_atom(a), do: %{"t" => "s", "v" => Atom.to_string(a)}
  defp box_term(n) when is_integer(n), do: %{"t" => "i", "v" => Integer.to_string(n)}
  defp box_term(s) when is_binary(s), do: %{"t" => "s", "v" => s}

  defp box_term(t) when is_tuple(t) do
    %{"t" => "t", "v" => Enum.map(Tuple.to_list(t), &box_term/1)}
  end

  defp box_term(l) when is_list(l), do: %{"t" => "l", "v" => Enum.map(l, &box_term/1)}

  # A host wire. `nil` here is JSON null, and an Elixir tuple is the list
  # Python and JavaScript use for a tuple shape.
  defp box_wire(nil), do: %{"t" => "n"}
  defp box_wire(true), do: %{"t" => "b", "v" => true}
  defp box_wire(false), do: %{"t" => "b", "v" => false}
  defp box_wire(n) when is_integer(n), do: %{"t" => "i", "v" => Integer.to_string(n)}
  defp box_wire(s) when is_binary(s), do: %{"t" => "s", "v" => s}
  defp box_wire(a) when is_atom(a), do: %{"t" => "s", "v" => Atom.to_string(a)}

  defp box_wire(t) when is_tuple(t) do
    %{"t" => "l", "v" => Enum.map(Tuple.to_list(t), &box_wire/1)}
  end

  defp box_wire(l) when is_list(l), do: %{"t" => "l", "v" => Enum.map(l, &box_wire/1)}

  defp box_wire(m) when is_map(m) do
    pairs =
      m
      |> Enum.map(fn {k, v} -> [box_wire(k), box_wire(v)] end)
      |> Enum.sort()

    %{"t" => "m", "v" => pairs}
  end

  defp text_cases do
    stamp = @stamp
    labels = Enum.map(0..20, fn i -> "n" <> Integer.to_string(i) end)
    nines = String.duplicate("9", 80)
    zeros = String.duplicate("0", 5000)
    ev = fn qty, when_s, mins -> %{"when" => when_s, "qty" => qty, "mins" => mins} end

    [
      c("event-basic", "event", ev.("000360", stamp, stamp)),
      c("event-frac", "event", ev.("00", "2026-12-09T23:00:00.000Z", "2026-12-09T23:00:00.0Z")),
      c("event-half", "event", ev.("1", "2026-12-09T23:00:00.500Z", stamp)),
      c("event-centi", "event", ev.("1", "2026-12-09T23:00:00.010Z", stamp)),
      c("event-dot", "event", ev.("1", "2026-12-09T23:00:00.Z", stamp)),
      c("event-no-off", "event", ev.("1", "2026-12-09T23:00:00", stamp)),
      c("event-date", "event", ev.("1", "2026-12-09", stamp)),
      c("event-before", "event", ev.("1", "1969-12-31T23:59:59Z", stamp)),
      c("event-plus-before", "event", ev.("1", "1970-01-01T00:00:00+01:00", stamp)),
      c("event-plus", "event", ev.("1", "2026-12-09T23:00:00+02:00", "2026-12-09T21:00:00Z")),
      c("event-minus", "event", ev.("1", "2026-12-09T23:00:00-06:00", "2026-12-10T05:00:00Z")),
      c("event-z", "event", ev.("1", "2026-12-09T23:00:00z", stamp)),
      c("event-low-t", "event", ev.("1", "2026-12-09t23:00:00Z", stamp)),
      c("event-leap-sec", "event", ev.("1", "2024-02-29T00:00:60Z", stamp)),
      c("event-plus-14", "event", ev.("1", "2026-12-09T23:00:00+14:00", "2026-12-09T09:00:00Z")),
      c("event-plus-24", "event", ev.("1", "2026-12-09T23:00:00+24:00", stamp)),
      c("event-plus-short", "event", ev.("1", "2026-12-09T23:00:00+02", stamp)),
      c("event-plus-basic", "event", ev.("1", "2026-12-09T23:00:00+0200", stamp)),
      c("event-leap", "event", ev.("1", "2024-02-29T00:00:00Z", "2024-02-29T00:00:00Z")),
      c("event-leap-400", "event", ev.("1", "2000-02-29T00:00:00Z", "2000-02-29T00:00:00Z")),
      c("event-noleap", "event", ev.("1", "2025-02-29T00:00:00Z", stamp)),
      c("event-century", "event", ev.("1", "1900-02-29T00:00:00Z", stamp)),
      c("event-mins-sec", "event", ev.("1", stamp, "2026-12-09T23:00:30Z")),
      c("event-qty-space", "event", ev.("360.000 ", stamp, stamp)),
      c("event-qty-empty", "event", ev.("", stamp, stamp)),
      c("event-qty-blank", "event", ev.(" 360", stamp, stamp)),
      c("event-extra", "event", Map.put(ev.("1", stamp, stamp), "x", 1)),
      c("event-missing", "event", %{"when" => stamp, "qty" => "1"}),
      c("event-not-map", "event", 1),
      c("nat-early", "nat", "1969-12-31T23:00:00-02:00"),
      c("nat-epoch", "nat", "1970-01-01T00:00:00Z"),
      c("nat-minus-zero", "nat", "1970-01-01T00:00:00-00:00"),
      c("nat-top", "nat", "9999-12-31T23:59:59Z"),
      c("nat-top-plus", "nat", "9999-12-31T23:59:59+01:00"),
      c("nat-top-minus", "nat", "9999-12-31T23:59:59-01:00"),
      c("nat-space", "nat", " " <> stamp),
      c("nat-trail", "nat", stamp <> " "),
      c("nat-true", "nat", true),
      c("mins-basic", "mins", stamp),
      c("mins-frac", "mins", "2026-12-09T23:00:00.0Z"),
      c("mins-sec", "mins", "2026-12-09T23:00:30Z"),
      c("digits-pad", "digits", "000360"),
      c("digits-zero", "digits", "00"),
      c("digits-cap", "digits", "0001000000"),
      c("digits-over", "digits", "1000001", split: "nat_cap"),
      c("digits-nines", "digits", nines, split: "nat_cap"),
      c("digits-zeros", "digits", zeros),
      c("digits-empty", "digits", ""),
      c("digits-plus", "digits", "+3"),
      c("digits-minus", "digits", "-3"),
      c("digits-neg-zero", "digits", "-0"),
      c("digits-blank", "digits", " 360"),
      c("digits-true", "digits", true),
      c("digits-num", "digits", 360),
      c("digits-null", "digits", nil),
      c("old-minus", "old_text", "-1"),
      c("old-over", "old_text", "1000001", split: "nat_cap"),
      c("wide-minus", "wide", "-3"),
      c("wide-neg-zero", "wide", "-0"),
      c("wide-plus", "wide", "+3"),
      c("wide-over", "wide", "1000001"),
      c("sign-neg", "sign", "-3"),
      c("sign-pos", "sign", "3"),
      c("sign-zero", "sign", "0"),
      c("sign-neg-zero", "sign", "-0"),
      c("sign-plus", "sign", "+3"),
      c("sign-over", "sign", "1000001"),
      c("key-alice", "key", "alice"),
      c("key-star", "key", "*"),
      c("key-star-preset", "key", "*", names: ["auth"]),
      c("key-null", "key", nil),
      c("key-num", "key", 1),
      c("key2-star", "key2", "*"),
      c("key2-alice", "key2", "alice"),
      c("wrap-empty", "wrap", ""),
      c("wrap-null", "wrap", nil),
      c("wrap-num", "wrap", 1),
      c("names-run", "names", labels),
      c("names-dedup", "names", ["b", "a", "b"]),
      c("names-preset", "names", ["b", "a"], names: ["a"]),
      c("codes-run", "codes", labels),
      c("token-0", "token", "0"),
      c("token-1", "token", "1"),
      c("token-2", "token", "2"),
      c("token-4", "token", "4"),
      c("token-e", "token", "e", names: ["a", "b", "c", "d", "e"]),
      c("twin", "twin", ["b", "a"], wire: "tuple"),
      c("twin-short", "twin", ["b"], wire: "tuple"),
      c("rec-a", "rec", %{"a" => "second", "z" => "first"}),
      c("rec-z", "rec", %{"z" => "first", "a" => "second"}),
      c("quiet-null", "quiet", nil),
      c("quiet-alice", "quiet", "alice"),
      c("seen-missing", "seen", %{}),
      c("seen-alice", "seen", %{"name" => "alice"}),
      c("seen-null", "seen", %{"name" => nil}),
      c("bill", "bill", %{"qty" => "1.250", "name" => "bolt", "sku" => "0007"}),
      c("bill-places", "bill", %{"qty" => "1.2500", "name" => "bolt", "sku" => "1"}),
      c("gate-bad", "gate", %{"qty" => "nope", "name" => "alice"}),
      c("box-null", "box", %{"item" => nil}),
      c("box-miss", "box", %{"item" => %{"name" => "alice"}}, names: ["preset"]),
      c("box-ok", "box", %{"item" => %{"name" => "alice", "n" => 3}}),
      c("row-ok", "row", %{
        "when" => stamp,
        "qty" => "0008",
        "name" => "ada",
        "n" => 4,
        "amt" => "-2"
      }),
      c("row-when", "row", %{
        "when" => "nope",
        "qty" => "1",
        "name" => "ada",
        "n" => 4,
        "amt" => "1"
      }),
      c("row-over", "row", row_over(), split: "nat_cap")
    ]
  end

  defp c(id, fun, input, opts \\ []) do
    %{
      "id" => id,
      "fun" => fun,
      "input" => input,
      "names" => Keyword.get(opts, :names),
      "wire" => Keyword.get(opts, :wire),
      "split" => Keyword.get(opts, :split)
    }
  end

  defp book do
    """
    data Maybe (A : Type) : Type where
      nothing : Maybe A
      just : A → Maybe A

    data List (A : Type) : Type where
      nil : List A
      cons : A → List A → List A

    data Sign : Type where
      neg : Nat → Sign
      pos : Nat → Sign

    data Key : Type where
      wild : Key
      named : Nat → Key

    data Key2 : Type where
      named2 : Nat → Key2
      wild2 : Key2

    data Wrap : Type where
      wrap : Nat → Wrap

    data Names : Type where
      names : List Nat → Names

    data Twin : Type where
      twin : Nat → Nat → Twin

    data Rec : Type where
      rec : Nat → Nat → Rec

    data Bit : Type where
      d1 : Bit → Bit
      z : Bit
      d2 : Bit → Bit

    data Token : Type where
      token : Bit → Token

    data Codes : Type where
      codes : List Bit → Codes

    data Event : Type where
      event : Nat → Nat → Nat → Event

    data Mins : Type where
      mins : Nat → Mins

    data Digits : Type where
      digits : Nat → Digits

    data Item : Type where
      item : Nat → Nat → Item
      empty : Item

    data Box : Type where
      box : Item → Box

    data Gate : Type where
      gate : Nat → Nat → Gate

    data Row : Type where
      row : Nat → Nat → Nat → Nat → Sign → Row

    data Wide : Type where
      wide : Nat → Wide

    data OldText : Type where
      old_text : Nat → OldText

    data Quiet : Type where
      quiet : Maybe Nat → Quiet

    data Seen : Type where
      seen : Maybe Nat → Seen

    data Bill : Type where
      bill : Nat → Nat → Nat → Bill

    repr Sign := signed string
    repr Key := wild => "*" | named => interned string
    repr Key2 := named2 => interned string | wild2 => "*"
    repr Wrap := interned string
    repr Names := list interned string
    repr Twin := tuple { interned string, interned string }
    repr Rec := map { "z" => interned string, "a" => interned string }
    repr Token := interned string
    repr Codes := list interned string
    repr Event := map { "when" => timestamp, "qty" => integer string, "mins" => timestamp minutes }
    repr Mins := timestamp minutes
    repr Digits := integer string
    repr Item := item => map { "name" => interned string, "n" => integer } | empty => nil
    repr Box := map { "item" => Item else empty }
    repr Gate := map { "qty" => integer string, "name" => interned string }
    repr Row := map { "when" => timestamp, "qty" => integer string, "name" => interned string, "n" => integer, "amt" => Sign }
    repr Wide := integer string wide
    repr OldText := integer string
    repr Quiet := nullable interned string
    repr Seen := map { "name" => optional interned string }
    repr Bill := map { "qty" => decimal string 3, "name" => interned string, "sku" => integer string }
    repr Nat := timestamp
    """
  end

  defp names_book do
    """
    data List (A : Type) : Type where
      nil : List A
      cons : A → List A → List A

    data Names : Type where
      names : List Nat → Names

    repr Names := list interned string
    """
  end

  defp emit_source!(src) do
    dir = tmp("src")
    path = Path.join(dir, "sample.muro")
    File.write!(path, src)
    assert {:ok, [file, _pyi]} = Muro.emit_python(path)
    File.read!(file)
  end

  defp write_book!(dir, name, src), do: File.write!(Path.join(dir, name), src)

  defp compile_elixir(src, mod) do
    assert {:ok, parsed} = Muro.Parser.parse(src)
    assert :ok = Muro.Check.check_sig(parsed)
    source = Muro.Emit.emit_module(mod, parsed)
    compile_source(source, mod)
  end

  defp compile_limit(max) do
    source = Muro.Emit.emit_module(MuroPyTextLimit, parsed_names())
    needle = "@muro_repr_nat_max 1_000_000"
    assert source =~ needle

    patched =
      String.replace(source, needle, "@muro_repr_nat_max #{Integer.to_string(max)}",
        global: false
      )

    compile_source(patched, MuroPyTextLimit)
  end

  defp parsed_names do
    assert {:ok, parsed} = Muro.Parser.parse(names_book())
    assert :ok = Muro.Check.check_sig(parsed)
    parsed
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
      Path.join(System.tmp_dir!(), "muro-py-text-#{name}-#{System.unique_integer([:positive])}")

    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end

  defp run_py!(dir, script) do
    File.write!(Path.join(dir, "_probe.py"), script)

    {out, code} =
      System.cmd(@python, ["_probe.py"],
        cd: dir,
        env: py_env(dir),
        stderr_to_stdout: true
      )

    assert code == 0, out
    decode_probe!(out)
  end

  defp run_node!(dir, script) do
    File.write!(Path.join(dir, "_probe.mjs"), script)

    {out, code} =
      System.cmd(@node, ["_probe.mjs"],
        cd: dir,
        stderr_to_stdout: true
      )

    assert code == 0, out
    decode_probe!(out)
  end

  # Jason rejects a lone surrogate escape. The probes spell those
  # code units as U+XXXX before they print, so the three hosts still compare.
  defp decode_probe!(out) do
    case Jason.decode(String.trim(out)) do
      {:ok, decoded} ->
        decoded

      {:error, %Jason.DecodeError{position: pos}} ->
        start = max(pos - 60, 0)
        slice = binary_part(out, start, min(140, byte_size(out) - start))
        flunk("probe json at #{pos}: #{inspect(slice)}")
    end
  end

  defp py_env(dir) do
    System.get_env()
    |> Enum.reject(fn {key, _} -> String.starts_with?(key, "MURO_IMPL_") end)
    |> Map.new()
    |> Map.merge(%{"PYTHONPATH" => dir, "PYTHONDONTWRITEBYTECODE" => "1"})
  end

  defp py_probe do
    ~S"""
    import json
    import textbook as m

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
            return {"t": "f", "v": repr(v)}
        if type(v) is str:
            return {"t": "s", "v": show_str(v)}
        if type(v) is bytes:
            return {"t": "bytes", "v": list(v)}
        if type(v) is tuple:
            return {"t": "t", "v": [box(x) for x in v]}
        if type(v) is list:
            return {"t": "l", "v": [box(x) for x in v]}
        if type(v) is dict:
            keys = []
            for key in v:
                keys.append(key)
            keys.sort(key=lambda x: json.dumps(box(x), sort_keys=True))
            return {"t": "m", "v": [[box(key), box(v[key])] for key in keys]}
        raise AssertionError(type(v).__name__)

    def show_str(v):
        out = []
        for ch in v:
            o = ord(ch)
            if 0xD800 <= o <= 0xDFFF:
                out.append("U+%04X" % o)
            else:
                out.append(ch)
        return "".join(out)

    def box_reason(reason):
        out = {}
        for key in reason:
            if key == "k":
                out["k"] = reason["k"]
            else:
                out[key] = box(reason[key])
        return out

    def names_of(table):
        return m.muro_repr_table_names(table)

    def show_dec(result, src):
        if "error" in result:
            err = result["error"]
            return {"kind": "error", "path": box(err["path"]), "reason": box_reason(err["reason"]), "src_names": names_of(src)}
        tab = result["ok"]["table"]
        return {"kind": "ok", "value": box(result["ok"]["value"]), "names": names_of(tab), "same": tab is src, "src_names": names_of(src)}

    def show_enc(result):
        if "error" in result:
            err = result["error"]
            return {"kind": "error", "path": box(err["path"]), "reason": box_reason(err["reason"])}
        return {"kind": "ok", "value": box(result["ok"])}

    def call_dec(fn, src):
        try:
            return show_dec(fn(), src)
        except Exception as e:
            return {"kind": "thrown", "name": type(e).__name__, "message": str(e)}

    def make_table(names):
        if names is None:
            return m.muro_repr_table_new()
        return m.muro_repr_table_new(names)

    cases_out = []
    with open("cases.json", encoding="utf-8") as handle:
        rows = json.load(handle)
    for row in rows:
        src = make_table(row["names"])
        dec = getattr(m, "decode_" + row["fun"])(row["input"], src)
        shown = show_dec(dec, src)
        enc = None
        if "ok" in dec:
            enc = show_enc(getattr(m, "encode_" + row["fun"])(dec["ok"]["value"], dec["ok"]["table"]))
        cases_out.append({"id": row["id"], "dec": shown, "enc": enc})

    def empty():
        return m.muro_repr_table_new()

    def preset(names):
        return m.muro_repr_table_new(names)

    notes = {}
    src = preset(["preset"])
    notes["rollback"] = {"dec": show_dec(m.decode_box({"item": {"name": "alice"}}, src), src)}
    src = preset(["preset"])
    notes["box_ok"] = {"dec": show_dec(m.decode_box({"item": {"name": "alice", "n": 3}}, src), src)}
    src = empty()
    first = m.decode_wrap("alice", src)
    notes["fresh"] = {"dec": show_dec(first, src)}
    tab = first["ok"]["table"]
    notes["index_key"] = {"key": list(tab["by_index"].keys())[0], "name": tab["by_index"].get("0")}
    notes["second"] = {"dec": show_dec(m.decode_wrap("alice", tab), tab)}
    lone = chr(0xD800)
    notes["surrogate_wrap"] = {"dec": show_dec(m.decode_wrap(lone, empty()), empty())}
    notes["surrogate_key"] = {"dec": show_dec(m.decode_key(lone, empty()), empty())}
    notes["reserved"] = {"enc": show_enc(m.encode_key(("named", 0), preset(["*"])))}
    notes["no_name"] = {"enc": show_enc(m.encode_wrap(("wrap", 1), empty()))}
    bad = {"by_name": {}, "by_index": {}, "extra": 1}
    notes["bad_table"] = {"dec": show_dec(m.decode_digits("1", bad), empty())}
    notes["encode_missing"] = {"enc": show_enc(m.encode_digits(("digits", 1)))}
    notes["minutes_over"] = {"enc": show_enc(m.encode_mins(("mins", 253402300799 // 60 + 1), empty()))}
    notes["encode_neg"] = {"enc": show_enc(m.encode_digits(("digits", -1), empty()))}
    notes["encode_bool"] = {"enc": show_enc(m.encode_digits(("digits", True), empty()))}
    notes["big_text"] = {"enc": show_enc(m.encode_digits(("digits", 10 ** 4000), empty()))}
    src = empty()
    notes["row_keeps"] = {"dec": show_dec(m.decode_row({"when": "2026-12-09T23:00:00Z", "qty": "1", "name": "alice", "n": 1000001, "amt": "1"}, src), src)}
    tab = preset(["a"])
    tab["by_name"]["a"] = True
    notes["bool_index"] = {"dec": call_dec(lambda: m.decode_wrap("a", tab), tab)}
    tab = preset(["a"])
    tab["by_name"]["a"] = 1.0
    notes["float_index"] = {"dec": call_dec(lambda: m.decode_wrap("a", tab), tab)}
    tab = preset(["a"])
    tab["by_name"]["a"] = "0"
    notes["str_index"] = {"dec": call_dec(lambda: m.decode_wrap("a", tab), tab)}
    notes["huge_index"] = {"enc": show_enc(m.encode_wrap(("wrap", 10 ** 20), empty()))}
    tab = {"by_name": {"alice": 0}, "by_index": {}}
    got = m.decode_wrap("alice", tab)
    notes["inverse_dec"] = {"dec": show_dec(got, tab)}
    notes["inverse_enc"] = {"enc": show_enc(m.encode_wrap(got["ok"]["value"], got["ok"]["table"]))}
    notes["bytes_wrap"] = {"dec": show_dec(m.decode_wrap(b"\xff", empty()), empty())}
    notes["bytes_key"] = {"dec": show_dec(m.decode_key(b"\xff", empty()), empty())}
    print(json.dumps({"cases": cases_out, "notes": notes}))
    """
  end

  defp js_probe do
    ~S"""
    import * as m from "./textbook.mjs";
    import { readFileSync } from "node:fs";

    function box(v) {
      if (typeof v === "bigint") return { t: "i", v: v.toString() };
      if (v === true) return { t: "b", v: true };
      if (v === false) return { t: "b", v: false };
      if (v === null || v === undefined) return { t: "n" };
      if (typeof v === "number") return { t: "i", v: String(v) };
      if (typeof v === "string") return { t: "s", v: showString(v) };
      if (Array.isArray(v)) return { t: "l", v: v.map(box) };
      if (v && typeof v === "object" && typeof v.tag === "string" && Array.isArray(v.fields)) {
        if (v.fields.length === 0) return { t: "s", v: v.tag };
        return { t: "t", v: [{ t: "s", v: v.tag }, ...v.fields.map(box)] };
      }
      if (v && typeof v === "object") {
        const keys = Object.keys(v).sort();
        return { t: "m", v: keys.map((key) => [box(key), box(v[key])]) };
      }
      throw new Error(typeof v);
    }

    function showString(v) {
      let out = "";
      for (let i = 0; i < v.length; i++) {
        const c = v.charCodeAt(i);
        if (c >= 0xD800 && c <= 0xDFFF) {
          out += "U+" + c.toString(16).toUpperCase().padStart(4, "0");
        } else {
          out += v[i];
        }
      }
      return out;
    }

    function boxReason(reason) {
      const out = {};
      for (const key of Object.keys(reason)) {
        if (key === "k") out.k = reason.k;
        else out[key] = box(reason[key]);
      }
      return out;
    }

    function showDec(result, src) {
      if (result.error) {
        return { kind: "error", path: box(result.error.path), reason: boxReason(result.error.reason), src_names: m.muro_repr_table_names(src) };
      }
      const tab = result.ok.table;
      return { kind: "ok", value: box(result.ok.value), names: m.muro_repr_table_names(tab), same: tab === src, src_names: m.muro_repr_table_names(src) };
    }

    function showEnc(result) {
      if (result.error) return { kind: "error", path: box(result.error.path), reason: boxReason(result.error.reason) };
      return { kind: "ok", value: box(result.ok) };
    }

    function callDec(fn, src) {
      try { return showDec(fn(), src); }
      catch (e) { return { kind: "thrown", name: e.name, message: String(e.message) }; }
    }

    function makeTable(names) {
      if (names === null) return m.muro_repr_table_new();
      return m.muro_repr_table_new(names);
    }

    const rows = JSON.parse(readFileSync("cases.json", "utf8"));
    const cases = [];
    for (const row of rows) {
      const src = makeTable(row.names);
      const dec = m["decode_" + row.fun](row.input, src);
      let enc = null;
      if (dec.ok) enc = showEnc(m["encode_" + row.fun](dec.ok.value, dec.ok.table));
      cases.push({ id: row.id, dec: showDec(dec, src), enc });
    }

    function empty() { return m.muro_repr_table_new(); }
    function preset(names) { return m.muro_repr_table_new(names); }
    const notes = {};
    let src = preset(["preset"]);
    notes.rollback = { dec: showDec(m.decode_box({ item: { name: "alice" } }, src), src) };
    src = preset(["preset"]);
    notes.box_ok = { dec: showDec(m.decode_box({ item: { name: "alice", n: 3 } }, src), src) };
    src = empty();
    const first = m.decode_wrap("alice", src);
    notes.fresh = { dec: showDec(first, src) };
    notes.index_key = { key: Object.keys(first.ok.table.by_index)[0], name: first.ok.table.by_index["0"] };
    notes.second = { dec: showDec(m.decode_wrap("alice", first.ok.table), first.ok.table) };
    const lone = "\uD800";
    notes.surrogate_wrap = { dec: showDec(m.decode_wrap(lone, empty()), empty()) };
    notes.surrogate_key = { dec: showDec(m.decode_key(lone, empty()), empty()) };
    notes.reserved = { enc: showEnc(m.encode_key({ tag: "named", fields: [0n] }, preset(["*"]))) };
    notes.no_name = { enc: showEnc(m.encode_wrap({ tag: "wrap", fields: [1n] }, empty())) };
    notes.bad_table = { dec: showDec(m.decode_digits("1", { by_name: {}, by_index: {}, extra: 1 }), empty()) };
    notes.encode_missing = { enc: showEnc(m.encode_digits({ tag: "digits", fields: [1n] })) };
    notes.minutes_over = { enc: showEnc(m.encode_mins({ tag: "mins", fields: [253402300799n / 60n + 1n] }, empty())) };
    notes.encode_neg = { enc: showEnc(m.encode_digits({ tag: "digits", fields: [-1n] }, empty())) };
    notes.encode_bool = { enc: showEnc(m.encode_digits({ tag: "digits", fields: [true] }, empty())) };
    notes.big_text = { enc: showEnc(m.encode_digits({ tag: "digits", fields: [10n ** 4000n] }, empty())) };
    src = empty();
    notes.row_keeps = { dec: showDec(m.decode_row({ when: "2026-12-09T23:00:00Z", qty: "1", name: "alice", n: 1000001, amt: "1" }, src), src) };
    let tab = preset(["a"]);
    tab.by_name.a = true;
    notes.bool_index = { dec: callDec(() => m.decode_wrap("a", tab), tab) };
    tab = preset(["a"]);
    tab.by_name.a = 1.0;
    notes.float_index = { dec: callDec(() => m.decode_wrap("a", tab), tab) };
    tab = preset(["a"]);
    tab.by_name.a = "0";
    notes.str_index = { dec: callDec(() => m.decode_wrap("a", tab), tab) };
    notes.huge_index = { enc: showEnc(m.encode_wrap({ tag: "wrap", fields: [10n ** 20n] }, empty())) };
    tab = { by_name: { alice: 0 }, by_index: {} };
    const got = m.decode_wrap("alice", tab);
    notes.inverse_dec = { dec: showDec(got, tab) };
    notes.inverse_enc = { enc: showEnc(m.encode_wrap(got.ok.value, got.ok.table)) };
    console.log(JSON.stringify({ cases, notes }));
    """
  end

  defp cap_py do
    ~S"""
    import names as m
    got = m.decode_names(["a", "b", "c"])
    assert got["ok"]["value"] == ("names", ("cons", 0, ("cons", 1, ("cons", 2, "nil")))), got
    assert m.muro_repr_table_names(got["ok"]["table"]) == ["a", "b", "c"]
    bad = m.decode_names(["a", "b", "c", "d"])
    assert bad["error"]["path"] == [3], bad
    assert bad["error"]["reason"] == {"k": "too_many_names", "max": 2}, bad
    preset = m.muro_repr_table_new(["a", "b", "c", "d", "e"])
    hit = m.decode_names(["e"], preset)
    assert hit["ok"]["table"] is preset, hit
    assert hit["ok"]["value"] == ("names", ("cons", 4, "nil")), hit
    miss = m.decode_names(["f"], preset)
    assert miss["error"]["path"] == [0], miss
    assert miss["error"]["reason"]["k"] == "too_many_names", miss
    assert m.muro_repr_table_names(preset) == ["a", "b", "c", "d", "e"]
    print("{}")
    """
  end

  defp cap_js do
    ~S"""
    import * as m from "./names.mjs";
    const got = m.decode_names(["a", "b", "c"]);
    if (!got.ok) throw new Error("decode a,b,c failed");
    let node = got.ok.value.fields[0];
    const idxs = [];
    while (node && node.tag === "cons") {
      idxs.push(node.fields[0]);
      node = node.fields[1];
    }
    if (idxs.length !== 3 || idxs[0] !== 0n || idxs[1] !== 1n || idxs[2] !== 2n) {
      throw new Error("indices " + idxs.map(String).join(","));
    }
    const bad = m.decode_names(["a", "b", "c", "d"]);
    if (!bad.error || bad.error.path[0] !== 3 || bad.error.reason.k !== "too_many_names" || bad.error.reason.max !== 2) {
      throw new Error("fourth name was accepted");
    }
    const preset = m.muro_repr_table_new(["a", "b", "c", "d", "e"]);
    const hit = m.decode_names(["e"], preset);
    if (hit.ok.table !== preset) throw new Error("preset copied");
    const hitCons = hit.ok.value.fields[0];
    if (!hitCons || hitCons.tag !== "cons" || hitCons.fields[0] !== 4n) {
      throw new Error("preset index " + (hitCons && hitCons.fields ? String(hitCons.fields[0]) : "missing"));
    }
    const miss = m.decode_names(["f"], preset);
    if (!miss.error || miss.error.path[0] !== 0 || miss.error.reason.k !== "too_many_names") {
      throw new Error("new name past the cap was accepted");
    }
    if (m.muro_repr_table_names(preset).join(",") !== "a,b,c,d,e") throw new Error("preset changed");
    console.log("{}");
    """
  end
end
