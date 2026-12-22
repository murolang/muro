defmodule Muro.Emit.JS.Repr do
  @moduledoc false

  # JavaScript encode and decode for a `repr`. The plan is `Muro.Repr.plans/2`,
  # the same analysis the Elixir codecs use. Decode returns
  # `{ ok: { value, table } }` or `{ error: { path, reason } }`. Encode returns
  # `{ ok: wire }` or `{ error: { path, reason } }`. Neither throws.
  # `muro_repr_table_new` and `muro_repr_table_names` throw on a bad argument,
  # matching the Elixir `ArgumentError`.
  #
  # The value is the run image: a bigint nat, `{ tag, fields }`, `null` for
  # unit, a two-element array for a pair. The host wire is a JavaScript value:
  # numbers, bigints, booleans, strings, `null`, arrays, plain objects, `Map`,
  # and `muro_repr_atom` for an atom. A book with no repr emits nothing.

  alias Muro.Emit
  alias Muro.Repr

  @exported MapSet.new(~w(muro_repr_table_new muro_repr_table_names muro_repr_atom))
  @consts MapSet.new(~w(muro_repr_nat_max muro_repr_atom_sym))

  @helper_order ~w(
    muro_repr_table_new
    muro_repr_table_names
    muro_repr_table_check
    muro_repr_borrow_begin
    muro_repr_table_copy
    muro_repr_inspect
    muro_repr_is_ctor
    muro_repr_is_int
    muro_repr_is_atom
    muro_repr_atom
    muro_repr_is_plain
    muro_repr_is_map
    muro_repr_is_data
    muro_repr_show
    muro_repr_key_eq
    muro_repr_lit_eq
    muro_repr_lookup
    muro_repr_keys
    muro_repr_keys_have
    muro_repr_path_key
    muro_repr_has_lit
    muro_repr_fetch
    muro_repr_tag
    muro_repr_expect
    muro_repr_atom_name
    muro_repr_wire_rank
    muro_repr_str_cmp
    muro_repr_wire_cmp
    muro_repr_array_cmp
    muro_repr_map_cmp
    muro_repr_entries
    muro_repr_no_extra
    muro_repr_ambiguous
    muro_repr_decode_nat
    muro_repr_encode_nat
    muro_repr_decode_str
    muro_repr_encode_str
    muro_repr_decode_bool
    muro_repr_encode_bool
    muro_repr_decode_optional
    muro_repr_put_optional
    muro_repr_decode_nullable
    muro_repr_encode_nullable
    muro_repr_list_decode
    muro_repr_list_encode
    muro_repr_string_ok
    muro_repr_decode_interned
    muro_repr_intern_index
    muro_repr_name_term
    muro_repr_name_index
    muro_repr_encode_interned
    muro_repr_bin_from
    muro_repr_bin_index
    muro_repr_term_eq
    muro_repr_term_key
    muro_repr_map_put
    muro_repr_finish_map
    muro_repr_finish_entries
    muro_repr_map_of_decode
    muro_repr_map_of_encode
    muro_repr_path_eq
    muro_repr_seg_eq
    muro_repr_else
    muro_repr_floor_div
    muro_repr_days_from_civil
    muro_repr_civil_from_days
    muro_repr_civil_seconds
    muro_repr_timestamp_max
    muro_repr_valid_date
    muro_repr_offset
    muro_repr_parse_timestamp
    muro_repr_format_timestamp
    muro_repr_decode_timestamp
    muro_repr_encode_timestamp
    muro_repr_decode_timestamp_minutes
    muro_repr_encode_timestamp_minutes
    muro_repr_decode_integer_string
    muro_repr_encode_integer_string
    muro_repr_le
    muro_repr_constraint
    muro_repr_check_le
    muro_repr_str_len
    muro_repr_decode_num
    muro_repr_encode_num
    muro_repr_encode_signed_value
    muro_repr_take_num
    muro_repr_take_int
    muro_repr_take_int_string
    muro_repr_take_dec
    muro_repr_take_float
    muro_repr_is_exact_int
    muro_repr_is_decimal
    muro_repr_split_sign
    muro_repr_sign_of
    muro_repr_num_digits
    muro_repr_user_dec
    muro_repr_dec_body
    muro_repr_scaled
    muro_repr_pow10
    muro_repr_parse_host
    muro_repr_split_exp
    muro_repr_exp_int
    muro_repr_shift_point
    muro_repr_trim_dec
    muro_repr_exact_dec
    muro_repr_norm_text
    muro_repr_shortest_text
    muro_repr_fixed_text
    muro_repr_host_int
    muro_repr_signed_text
    muro_repr_decode_rounded
    muro_repr_decode_signed_rounded
    muro_repr_round_float
    muro_repr_half_even
    muro_repr_float_ratio
    muro_repr_encode_rounded
    muro_repr_encode_signed_rounded
  )

  @doc false
  def render(book, taken, types)
      when is_list(book) and is_struct(taken, MapSet) and is_map(types) do
    case Repr.plans(book, Emit.elixir_names(book)) do
      {:ok, []} ->
        {:ok, nil}

      {:ok, plans} ->
        build(plans, taken, types)

      {:error, msg} ->
        {:error, msg}
    end
  end

  defp build(plans, taken, types) do
    by_fun = Map.new(plans, fn {d, codec} -> {Repr.snake_ident(d.name), codec} end)
    kinds = interned_kinds(plans)
    keep_nat = num_fallback?(plans)
    helpers = helper_sources(kinds, keep_nat)
    funs = Enum.map_join(plans, "\n\n", fn {d, codec} -> render_pair(d, codec, by_fun, kinds) end)

    set =
      (called(funs) ++ ["muro_repr_table_new", "muro_repr_table_names", "muro_repr_table_check"])
      |> close(helpers)
      |> add_atom()

    source =
      [emit_consts(set), emit_helpers(set, helpers), funs]
      |> Enum.reject(&(&1 == ""))
      |> Enum.join("\n\n")

    case collide(source, taken, plans) do
      :ok ->
        names = export_names(set, plans)

        {:ok,
         %{source: source, dts: dts(plans, types, set), names: names, clauses: clauses(names)}}

      {:error, _} = err ->
        err
    end
  end

  defp render_pair(d, codec, plans, kinds) do
    fun = Repr.snake_ident(d.name)
    dec = "decode_" <> fun
    enc = "encode_" <> fun

    borrow =
      if MapSet.size(kinds) == 0, do: "", else: "muro_repr_borrow_begin();"

    """
    export function #{dec}(value, table) {
      const checked = muro_repr_table_check(table === undefined ? muro_repr_table_new() : table, "#{dec}");
      if (checked.error) return checked;
      #{borrow}
      return muro_repr_dec_#{fun}(value, [], checked.ok);
    }

    function muro_repr_dec_#{fun}(value, path, table) {
    #{ind(dec_stmts(codec, plans))}
    }

    export function #{enc}(value, table) {
      const checked = muro_repr_table_check(table, "#{enc}");
      if (checked.error) return checked;
      return muro_repr_enc_#{fun}(value, checked.ok);
    }

    function muro_repr_enc_#{fun}(value, table) {
    #{ind(enc_stmts(codec, enc, plans))}
    }
    """
    |> String.trim()
  end

  # -- decode ----------------------------------------------------------------

  defp dec_stmts({:bool}, _plans), do: "return muro_repr_decode_bool(value, path, table);"
  defp dec_stmts({:nat}, _plans), do: "return muro_repr_decode_nat(value, path, table);"
  defp dec_stmts({:str}, _plans), do: "return muro_repr_decode_str(value, path, table);"

  defp dec_stmts({:timestamp}, _plans),
    do: "return muro_repr_decode_timestamp(value, path, table);"

  defp dec_stmts({:timestamp_minutes}, _plans),
    do: "return muro_repr_decode_timestamp_minutes(value, path, table);"

  defp dec_stmts({:integer_string}, _plans),
    do: "return muro_repr_decode_integer_string(value, path, table);"

  defp dec_stmts({:with_le, inner, layout}, plans), do: le_dec(inner, layout, plans)
  defp dec_stmts({:const, lit, ctor}, _plans), do: const_dec(lit, ctor)
  defp dec_stmts({:wrap, ctor, inner}, plans), do: wrap_dec(ctor, inner, plans)
  defp dec_stmts({:unwrap, ctor, inner}, plans), do: wrap_dec(ctor, inner, plans)
  defp dec_stmts({:tuple, ctor, comps}, plans), do: tuple_dec(ctor, comps, plans)
  defp dec_stmts({:map, open?, ctor, entries}, plans), do: map_dec(open?, ctor, entries, plans)
  defp dec_stmts({:choice, arms}, plans), do: choice_dec(arms, plans)

  defp dec_stmts(codec, plans),
    do: "return " <> dec_expr(codec, "value", "path", "table", plans) <> ";"

  defp const_dec(lit, ctor) do
    """
    if (#{lit_guard(lit)}) return { ok: { value: #{nullary(ctor)}, table } };
    return { error: { path, reason: { k: "expected", literal: #{lit_shown(lit)}, value } } };
    """
    |> String.trim()
  end

  defp wrap_dec(ctor, inner, plans) do
    """
    const step = #{dec_expr(inner, "value", "path", "table", plans)};
    if (step.error) return step;
    return { ok: { value: #{data(ctor, ["step.ok.value"])}, table: step.ok.table } };
    """
    |> String.trim()
  end

  defp tuple_dec(ctor, comps, plans) do
    n = length(comps)

    {lines, _} =
      Enum.reduce(Enum.with_index(comps), {[], 0}, fn
        {{:tag, lit}, idx}, {lines, fi} ->
          line =
            "step = muro_repr_expect(value[#{idx}], path.concat([#{idx}]), #{lit_host(lit)});\nif (step.error) return step;"

          {[line | lines], fi}

        {{:field, codec}, idx}, {lines, fi} ->
          line = """
          step = #{dec_expr(codec, "value[#{idx}]", "path.concat([#{idx}])", "table", plans)};
          if (step.error) return step;
          const f#{fi} = step.ok.value;
          table = step.ok.table;
          """

          {[String.trim(line) | lines], fi + 1}
      end)

    """
    if (!Array.isArray(value)) return { error: { path, reason: { k: "not_tuple", value } } };
    if (value.length !== #{n}) return { error: { path, reason: { k: "wrong_tuple_size", size: #{n}, value } } };
    let step;
    #{lines |> Enum.reverse() |> Enum.join("\n")}
    return { ok: { value: #{data(ctor, field_refs(comps))}, table } };
    """
    |> String.trim()
  end

  defp map_dec(open?, ctor, entries, plans) do
    keys = Enum.map(entries, &entry_key/1)

    {lines, _} =
      Enum.reduce(entries, {[], 0}, fn
        {:tag, key, lit}, {lines, fi} ->
          line =
            "step = muro_repr_tag(value, path, #{key_expr(key)}, #{lit_host(lit)});\nif (step.error) return step;"

          {[line | lines], fi}

        {:field, key, codec}, {lines, fi} ->
          line = """
          step = muro_repr_fetch(value, path, #{key_expr(key)});
          if (step.error) return step;
          const g#{fi} = step.ok;
          step = #{dec_expr(codec, "g#{fi}", "muro_repr_path_key(path, #{key_expr(key)})", "table", plans)};
          if (step.error) return step;
          const f#{fi} = step.ok.value;
          table = step.ok.table;
          """

          {[String.trim(line) | lines], fi + 1}

        {:opt, key, nothing, just, codec, mode}, {lines, fi} ->
          line = """
          step = muro_repr_decode_optional(value, path, table, #{key_expr(key)}, #{dec_lambda(codec, plans)}, "#{tag(nothing)}", "#{tag(just)}", #{mode_js(mode)});
          if (step.error) return step;
          const f#{fi} = step.ok.value;
          table = step.ok.table;
          """

          {[String.trim(line) | lines], fi + 1}
      end)

    pre =
      if open? and keys != [] do
        "step = muro_repr_ambiguous(value, path, [#{Enum.map_join(keys, ", ", &key_expr/1)}]);\nif (step.error) return step;"
      else
        ""
      end

    post =
      if open? do
        ""
      else
        "step = muro_repr_no_extra(value, path, [#{Enum.map_join(keys, ", ", &key_expr/1)}]);\nif (step.error) return step;"
      end

    """
    if (!muro_repr_is_map(value)) return { error: { path, reason: { k: "not_map", value } } };
    let step;
    #{pre}
    #{lines |> Enum.reverse() |> Enum.join("\n")}
    #{post}
    return { ok: { value: #{data(ctor, field_refs(entries))}, table } };
    """
    |> String.trim()
  end

  defp choice_dec(arms, plans) do
    body =
      Enum.map_join(arms, "\n", fn arm ->
        """
        if (#{class_guard(arm, plans, MapSet.new())}) {
        #{ind(arm_dec(arm, plans))}
        }
        """
        |> String.trim()
      end)

    names = Enum.map_join(arms, ", ", fn arm -> "\"#{tag(arm_ctor(arm))}\"" end)

    """
    #{body}
    return { error: { path, reason: { k: "no_variant", names: [#{names}], value } } };
    """
    |> String.trim()
  end

  defp arm_dec({:const, lit, ctor}, _plans), do: const_dec(lit, ctor)
  defp arm_dec({:unwrap, ctor, inner}, plans), do: wrap_dec(ctor, inner, plans)
  defp arm_dec({:tuple, ctor, comps}, plans), do: tuple_dec(ctor, comps, plans)
  defp arm_dec({:map, open?, ctor, entries}, plans), do: map_dec(open?, ctor, entries, plans)
  defp arm_dec({:with_le, inner, layout}, plans), do: le_dec(inner, layout, plans)

  defp dec_expr({:nat}, v, p, t, _plans), do: "muro_repr_decode_nat(#{v}, #{p}, #{t})"
  defp dec_expr({:str}, v, p, t, _plans), do: "muro_repr_decode_str(#{v}, #{p}, #{t})"
  defp dec_expr({:timestamp}, v, p, t, _plans), do: "muro_repr_decode_timestamp(#{v}, #{p}, #{t})"

  defp dec_expr({:timestamp_minutes}, v, p, t, _plans),
    do: "muro_repr_decode_timestamp_minutes(#{v}, #{p}, #{t})"

  defp dec_expr({:integer_string}, v, p, t, _plans),
    do: "muro_repr_decode_integer_string(#{v}, #{p}, #{t})"

  defp dec_expr({:num, :dec_round, scale, max}, v, p, t, _plans) do
    "muro_repr_decode_rounded(#{v}, #{p}, #{t}, #{scale}, #{max_js(max)}, false)"
  end

  defp dec_expr({:signed_num, neg, pos, {:num, :dec_round, scale, max}}, v, p, t, _plans) do
    "muro_repr_decode_signed_rounded(#{v}, #{p}, #{t}, \"#{tag(neg)}\", \"#{tag(pos)}\", #{scale}, #{max_js(max)})"
  end

  defp dec_expr({:num, wire, scale, max}, v, p, t, _plans) do
    "muro_repr_decode_num(#{v}, #{p}, #{t}, \"#{wire}\", #{scale}, #{max_js(max)}, false)"
  end

  defp dec_expr({:signed_num, neg, pos, {:num, wire, scale, max}}, v, p, t, _plans) do
    "(() => { const step = muro_repr_decode_num(#{v}, #{p}, #{t}, \"#{wire}\", #{scale}, #{max_js(max)}, true); if (step.error) return step; const tag = step.ok.sign === \"neg\" ? \"#{tag(neg)}\" : \"#{tag(pos)}\"; return { ok: { value: { tag, fields: [step.ok.mag] }, table: step.ok.table } }; })()"
  end

  defp dec_expr({:bool}, v, p, t, _plans), do: "muro_repr_decode_bool(#{v}, #{p}, #{t})"
  defp dec_expr({:call, fun}, v, p, t, _plans), do: "muro_repr_dec_#{fun}(#{v}, #{p}, #{t})"

  defp dec_expr({:list, nil_c, cons, el}, v, p, t, plans) do
    "muro_repr_list_decode(#{v}, #{p}, #{t}, #{dec_lambda(el, plans)}, \"#{tag(nil_c)}\", \"#{tag(cons)}\")"
  end

  defp dec_expr({:nullable, nothing, just, inner}, v, p, t, plans) do
    "muro_repr_decode_nullable(#{v}, #{p}, #{t}, \"#{tag(nothing)}\", \"#{tag(just)}\", #{dec_lambda(inner, plans)})"
  end

  defp dec_expr({:interned, kind, reserved}, v, p, t, _plans) do
    "muro_repr_decode_interned(#{v}, #{p}, #{t}, #{kind_js(kind)}, #{reserved_js(reserved)})"
  end

  defp dec_expr({:map_of, key, val, mode}, v, p, t, plans) do
    {elem, nil_c, cons} = pack_js(mode)

    "muro_repr_map_of_decode(#{v}, #{p}, #{t}, #{dec_lambda(key, plans)}, #{dec_lambda(val, plans)}, #{elem}, \"#{tag(nil_c)}\", \"#{tag(cons)}\")"
  end

  defp dec_expr({:else, inner, fb}, v, p, t, plans) do
    "muro_repr_else(#{dec_expr(inner, v, p, t, plans)}, #{p}, #{t}, #{fallback_js(fb)})"
  end

  defp dec_expr({:wrap, ctor, inner}, v, p, t, plans) do
    "(() => { const step = #{dec_expr(inner, v, p, t, plans)}; if (step.error) return step; return { ok: { value: #{data(ctor, ["step.ok.value"])}, table: step.ok.table } }; })()"
  end

  defp dec_lambda(codec, plans), do: "(el, p, t) => " <> dec_expr(codec, "el", "p", "t", plans)

  # -- encode ----------------------------------------------------------------

  defp enc_stmts({:bool}, _pub, _plans), do: "return muro_repr_encode_bool(value);"
  defp enc_stmts({:nat}, _pub, _plans), do: "return muro_repr_encode_nat(value);"
  defp enc_stmts({:str}, _pub, _plans), do: "return muro_repr_encode_str(value);"
  defp enc_stmts({:timestamp}, _pub, _plans), do: "return muro_repr_encode_timestamp(value);"

  defp enc_stmts({:timestamp_minutes}, _pub, _plans),
    do: "return muro_repr_encode_timestamp_minutes(value);"

  defp enc_stmts({:integer_string}, _pub, _plans),
    do: "return muro_repr_encode_integer_string(value);"

  defp enc_stmts({:with_le, inner, layout}, pub, plans), do: le_enc(inner, layout, pub, plans)

  defp enc_stmts({:const, lit, ctor}, _pub, _plans) do
    """
    if (!muro_repr_is_ctor(value, "#{tag(ctor)}", 0)) return #{bad()};
    return { ok: #{lit_host(lit)} };
    """
    |> String.trim()
  end

  defp enc_stmts({:wrap, ctor, inner}, pub, plans), do: enc_wrap(ctor, inner, pub, plans)
  defp enc_stmts({:unwrap, ctor, inner}, pub, plans), do: enc_wrap(ctor, inner, pub, plans)

  defp enc_stmts({:tuple, ctor, comps}, pub, plans) do
    n = field_slots(comps)

    """
    if (!muro_repr_is_ctor(value, "#{tag(ctor)}", #{n})) return #{bad()};
    #{tuple_enc_body(comps, pub, plans)}
    """
    |> String.trim()
  end

  defp enc_stmts({:map, _open, ctor, entries}, pub, plans) do
    n = field_slots(entries)

    """
    if (!muro_repr_is_ctor(value, "#{tag(ctor)}", #{n})) return #{bad()};
    #{map_enc_body(entries, pub, plans)}
    """
    |> String.trim()
  end

  defp enc_stmts({:choice, arms}, pub, plans) do
    body =
      Enum.map_join(arms, "\n", fn arm ->
        enc_arm(arm, pub, plans)
      end)

    """
    #{body}
    return #{bad()};
    """
    |> String.trim()
  end

  defp enc_stmts(codec, pub, plans),
    do: "return " <> enc_expr(codec, "value", "table", pub, plans) <> ";"

  defp enc_wrap(ctor, inner, pub, plans) do
    """
    if (!muro_repr_is_ctor(value, "#{tag(ctor)}", 1)) return #{bad()};
    return #{enc_expr(inner, "value.fields[0]", "table", pub, plans)};
    """
    |> String.trim()
  end

  defp enc_arm({:with_le, inner, layout}, pub, plans), do: le_enc_arm(inner, layout, pub, plans)

  defp enc_arm({:const, lit, ctor}, _pub, _plans) do
    "if (muro_repr_is_ctor(value, \"#{tag(ctor)}\", 0)) return { ok: #{lit_host(lit)} };"
  end

  defp enc_arm({:unwrap, ctor, inner}, pub, plans) do
    "if (muro_repr_is_ctor(value, \"#{tag(ctor)}\", 1)) return #{enc_expr(inner, "value.fields[0]", "table", pub, plans)};"
  end

  defp enc_arm({:tuple, ctor, comps}, pub, plans) do
    n = field_slots(comps)

    """
    if (muro_repr_is_ctor(value, "#{tag(ctor)}", #{n})) {
    #{ind(tuple_enc_body(comps, pub, plans))}
    }
    """
    |> String.trim()
  end

  defp enc_arm({:map, _open, ctor, entries}, pub, plans) do
    n = field_slots(entries)

    """
    if (muro_repr_is_ctor(value, "#{tag(ctor)}", #{n})) {
    #{ind(map_enc_body(entries, pub, plans))}
    }
    """
    |> String.trim()
  end

  defp tuple_enc_body(comps, pub, plans) do
    {elems, lines, _} =
      Enum.reduce(comps, {[], [], 0}, fn
        {:tag, lit}, {elems, lines, fi} ->
          {elems ++ [lit_host(lit)], lines, fi}

        {:field, codec}, {elems, lines, fi} ->
          line = """
          step = #{enc_expr(codec, "value.fields[#{fi}]", "table", pub, plans)};
          if (step.error) return step;
          const w#{fi} = step.ok;
          """

          {elems ++ ["w#{fi}"], lines ++ [String.trim(line)], fi + 1}
      end)

    bind = if lines == [], do: "", else: "let step;\n"

    """
    #{bind}#{Enum.join(lines, "\n")}
    return { ok: [#{Enum.join(elems, ", ")}] };
    """
    |> String.trim()
  end

  defp map_enc_body(entries, pub, plans) do
    {lines, _} =
      Enum.reduce(entries, {[], 0}, fn
        {:tag, key, lit}, {lines, fi} ->
          {["entries.push([#{key_expr(key)}, #{lit_host(lit)}]);" | lines], fi}

        {:field, key, codec}, {lines, fi} ->
          line = """
          step = #{enc_expr(codec, "value.fields[#{fi}]", "table", pub, plans)};
          if (step.error) return step;
          entries.push([#{key_expr(key)}, step.ok]);
          """

          {[String.trim(line) | lines], fi + 1}

        {:opt, key, nothing, just, codec, _mode}, {lines, fi} ->
          line = """
          step = muro_repr_put_optional(entries, #{key_expr(key)}, "#{tag(nothing)}", "#{tag(just)}", value.fields[#{fi}], (el) => #{enc_expr(codec, "el", "table", pub, plans)});
          if (step.error) return step;
          """

          {[String.trim(line) | lines], fi + 1}
      end)

    """
    const entries = [];
    let step;
    #{lines |> Enum.reverse() |> Enum.join("\n")}
    return muro_repr_finish_entries(entries);
    """
    |> String.trim()
  end

  defp enc_expr({:nat}, v, _t, _pub, _plans), do: "muro_repr_encode_nat(#{v})"
  defp enc_expr({:str}, v, _t, _pub, _plans), do: "muro_repr_encode_str(#{v})"
  defp enc_expr({:timestamp}, v, _t, _pub, _plans), do: "muro_repr_encode_timestamp(#{v})"

  defp enc_expr({:timestamp_minutes}, v, _t, _pub, _plans),
    do: "muro_repr_encode_timestamp_minutes(#{v})"

  defp enc_expr({:integer_string}, v, _t, _pub, _plans),
    do: "muro_repr_encode_integer_string(#{v})"

  defp enc_expr({:num, :dec_round, scale, _max}, v, _t, _pub, _plans) do
    "muro_repr_encode_rounded(\"pos\", #{v}, #{scale})"
  end

  defp enc_expr({:num, wire, scale, _max}, v, _t, _pub, _plans) do
    "muro_repr_encode_num(\"pos\", #{v}, \"#{encode_wire(wire)}\", #{scale})"
  end

  defp enc_expr({:signed_num, neg, pos, {:num, :dec_round, scale, _max}}, v, _t, _pub, _plans) do
    "muro_repr_encode_signed_rounded(#{v}, \"#{tag(neg)}\", \"#{tag(pos)}\", #{scale})"
  end

  defp enc_expr({:signed_num, neg, pos, {:num, wire, scale, _max}}, v, _t, _pub, _plans) do
    "muro_repr_encode_signed_value(#{v}, \"#{tag(neg)}\", \"#{tag(pos)}\", \"#{encode_wire(wire)}\", #{scale})"
  end

  defp enc_expr({:bool}, v, _t, _pub, _plans), do: "muro_repr_encode_bool(#{v})"
  defp enc_expr({:call, fun}, v, t, _pub, _plans), do: "muro_repr_enc_#{fun}(#{v}, #{t})"
  defp enc_expr({:else, inner, _}, v, t, pub, plans), do: enc_expr(inner, v, t, pub, plans)

  defp enc_expr({:list, nil_c, cons, el}, v, t, pub, plans) do
    "muro_repr_list_encode(#{v}, \"#{tag(nil_c)}\", \"#{tag(cons)}\", (el) => #{enc_expr(el, "el", t, pub, plans)})"
  end

  defp enc_expr({:nullable, nothing, just, inner}, v, t, pub, plans) do
    "muro_repr_encode_nullable(\"#{tag(nothing)}\", \"#{tag(just)}\", #{v}, (el) => #{enc_expr(inner, "el", t, pub, plans)})"
  end

  defp enc_expr({:interned, kind, reserved}, v, t, pub, _plans) do
    "muro_repr_encode_interned(#{v}, #{t}, #{kind_js(kind)}, #{reserved_js(reserved)}, \"#{js(pub)}\")"
  end

  defp enc_expr({:map_of, key, val, mode}, v, t, pub, plans) do
    {split, nil_c, cons} = split_js(mode)

    "muro_repr_map_of_encode(#{v}, #{split}, \"#{tag(nil_c)}\", \"#{tag(cons)}\", (el) => #{enc_expr(key, "el", t, pub, plans)}, (el) => #{enc_expr(val, "el", t, pub, plans)}, \"#{js(pub)}\")"
  end

  defp enc_expr({:wrap, ctor, inner}, v, t, pub, plans) do
    "(() => { if (!muro_repr_is_ctor(#{v}, \"#{tag(ctor)}\", 1)) return #{bad_of(v)}; return #{enc_expr(inner, "#{v}.fields[0]", t, pub, plans)}; })()"
  end

  # -- class guards ----------------------------------------------------------

  defp class_guard({:bool}, _plans, _seen), do: "(value === true || value === false)"
  defp class_guard({:nat}, _plans, _seen), do: "muro_repr_is_int(value)"
  defp class_guard({:str}, _plans, _seen), do: "typeof value === \"string\""
  defp class_guard({:timestamp}, _plans, _seen), do: "typeof value === \"string\""
  defp class_guard({:timestamp_minutes}, _plans, _seen), do: "typeof value === \"string\""
  defp class_guard({:integer_string}, _plans, _seen), do: "typeof value === \"string\""
  defp class_guard({:num, wire, _, _}, _plans, _seen), do: num_guard(wire)
  defp class_guard({:signed_num, _, _, inner}, plans, seen), do: class_guard(inner, plans, seen)
  defp class_guard({:with_le, inner, _}, plans, seen), do: class_guard(inner, plans, seen)
  defp class_guard({:const, lit, _}, _plans, _seen), do: lit_guard(lit)

  defp class_guard({:interned, _, reserved}, _plans, _seen) do
    Enum.reduce(reserved, "typeof value === \"string\"", fn lit, acc ->
      acc <> " && value !== \"#{js(lit)}\""
    end)
  end

  defp class_guard({:map_of, _, _, _}, _plans, _seen), do: "muro_repr_is_map(value)"
  defp class_guard({:else, inner, _}, plans, seen), do: class_guard(inner, plans, seen)

  defp class_guard({:call, fun}, plans, seen) do
    if MapSet.member?(seen, fun) do
      "true"
    else
      class_guard(Map.fetch!(plans, fun), plans, MapSet.put(seen, fun))
    end
  end

  defp class_guard({:list, _, _, _}, _plans, _seen), do: "Array.isArray(value)"

  defp class_guard({:nullable, _, _, inner}, plans, seen) do
    "(value === null || (#{class_guard(inner, plans, seen)}))"
  end

  defp class_guard({:wrap, _, inner}, plans, seen), do: class_guard(inner, plans, seen)
  defp class_guard({:unwrap, _, inner}, plans, seen), do: class_guard(inner, plans, seen)

  defp class_guard({:tuple, _, comps}, _plans, _seen) do
    base = "Array.isArray(value) && value.length === #{length(comps)}"

    comps
    |> Enum.with_index()
    |> Enum.reduce(base, fn
      {{:tag, lit}, i}, acc -> acc <> " && " <> lit_eq("value[#{i}]", lit)
      _, acc -> acc
    end)
  end

  defp class_guard({:map, _, _, entries}, _plans, _seen) do
    Enum.reduce(entries, "muro_repr_is_map(value)", fn
      {:tag, key, lit}, acc ->
        acc <> " && muro_repr_has_lit(value, #{key_expr(key)}, #{lit_host(lit)})"

      _, acc ->
        acc
    end)
  end

  defp class_guard({:choice, arms}, plans, seen) do
    Enum.map_join(arms, " || ", fn arm -> "(" <> class_guard(arm, plans, seen) <> ")" end)
  end

  defp lit_eq(src, nil), do: "#{src} === null"
  defp lit_eq(src, lit) when is_binary(lit), do: "#{src} === \"#{js(lit)}\""

  defp lit_eq(src, lit) when is_atom(lit),
    do: "muro_repr_lit_eq(#{src}, #{lit_host(lit)})"

  # -- literals --------------------------------------------------------------

  defp lit_guard(nil), do: "value === null"
  defp lit_guard(lit) when is_binary(lit), do: "value === \"#{js(lit)}\""

  defp lit_guard(lit) when is_atom(lit),
    do: "muro_repr_is_atom(value) && value.atom === \"#{js(Atom.to_string(lit))}\""

  defp lit_host(nil), do: "null"
  defp lit_host(lit) when is_binary(lit), do: "\"#{js(lit)}\""

  defp lit_host(lit) when is_atom(lit),
    do: "muro_repr_atom(\"#{js(Atom.to_string(lit))}\")"

  defp lit_shown(nil), do: "null"
  defp lit_shown(lit) when is_binary(lit), do: "\"#{js(lit)}\""

  defp lit_shown(lit) when is_atom(lit),
    do: "{ atom: \"#{js(Atom.to_string(lit))}\" }"

  defp key_expr(nil), do: "null"
  defp key_expr(lit) when is_atom(lit), do: lit_host(lit)
  defp key_expr(lit) when is_binary(lit), do: lit_host(lit)
  defp key_expr(n) when is_integer(n), do: Integer.to_string(n)

  defp kind_js(:nat), do: "\"nat\""

  defp kind_js({:bin, z, d1, d2}) do
    "{ z: \"#{tag(z)}\", d1: \"#{tag(d1)}\", d2: \"#{tag(d2)}\" }"
  end

  defp reserved_js(list) do
    "[" <> Enum.map_join(list, ", ", fn s -> "\"#{js(s)}\"" end) <> "]"
  end

  defp pack_js({:pair, nil_c, cons}), do: {"(k, v) => [k, v]", nil_c, cons}

  defp pack_js({:record, ctor, nil_c, cons}) do
    {"(k, v) => ({ tag: \"#{tag(ctor)}\", fields: [k, v] })", nil_c, cons}
  end

  defp split_js({:pair, nil_c, cons}) do
    {"(el) => (Array.isArray(el) && el.length === 2 ? { k: el[0], v: el[1] } : { error: { path: [], reason: { k: \"bad_value\", value: el } } })",
     nil_c, cons}
  end

  defp split_js({:record, ctor, nil_c, cons}) do
    {"(el) => (muro_repr_is_ctor(el, \"#{tag(ctor)}\", 2) ? { k: el.fields[0], v: el.fields[1] } : { error: { path: [], reason: { k: \"bad_value\", value: el } } })",
     nil_c, cons}
  end

  defp fallback_js({:atom, atom}), do: nullary(atom)
  defp fallback_js({:num, n}) when is_integer(n), do: Integer.to_string(n) <> "n"

  defp mode_js(nil), do: "\"nothing\""
  defp mode_js(:drop), do: "\"error\""
  defp mode_js(:pass), do: "\"pass\""

  defp entry_key({:tag, key, _}), do: key
  defp entry_key({:field, key, _}), do: key
  defp entry_key({:opt, key, _, _, _, _}), do: key

  defp arm_ctor({:const, _, ctor}), do: ctor
  defp arm_ctor({:unwrap, ctor, _}), do: ctor
  defp arm_ctor({:wrap, ctor, _}), do: ctor
  defp arm_ctor({:tuple, ctor, _}), do: ctor
  defp arm_ctor({:map, _, ctor, _}), do: ctor
  defp arm_ctor({:with_le, inner, _}), do: arm_ctor(inner)

  defp field_slots(parts) do
    Enum.count(parts, fn
      {:field, _} -> true
      {:field, _, _} -> true
      {:opt, _, _, _, _, _} -> true
      _ -> false
    end)
  end

  defp field_refs(parts) do
    {names, _} =
      Enum.reduce(parts, {[], 0}, fn
        {:field, _}, {ns, i} -> {ns ++ ["f#{i}"], i + 1}
        {:field, _, _}, {ns, i} -> {ns ++ ["f#{i}"], i + 1}
        {:opt, _, _, _, _, _}, {ns, i} -> {ns ++ ["f#{i}"], i + 1}
        _, acc -> acc
      end)

    names
  end

  defp nullary(ctor), do: data(ctor, [])

  defp data(ctor, fields) do
    "{ tag: \"#{tag(ctor)}\", fields: [#{Enum.join(fields, ", ")}] }"
  end

  defp tag(atom), do: js(Atom.to_string(atom))

  defp runtime_layout(layout) do
    Enum.reject(layout, &match?({:check, _, _, true, _}, &1))
  end

  defp le_dec(inner, layout, plans) do
    ctor = arm_ctor(inner)
    host_n = Enum.count(layout, &match?({:host, _}, &1))

    binds =
      if host_n == 0 do
        ""
      else
        Enum.map_join(0..(host_n - 1), "\n", fn i ->
          "const f#{i} = host.ok.value.fields[#{i}];"
        end)
      end

    {checks_list, fields, _ci} =
      Enum.reduce(layout, {[], [], 0}, fn
        {:host, i}, {ch, fl, ci} ->
          {ch, fl ++ ["f#{i}"], ci}

        {:check, idx, name, erased?, {:le, left, right}}, {ch, fl, ci} ->
          code =
            """
            {
              const denied = muro_repr_le(path, "#{tag(ctor)}", #{idx}, #{js_nat_end(left)}, #{js_nat_end(right)}, #{js_opt_str(name)});
              if (denied) return denied;
            }
            """
            |> String.trim()

          fl1 = if erased?, do: fl, else: fl ++ ["null"]
          {ch ++ [code], fl1, ci + 1}

        {:check, idx, name, erased?, constraint}, {ch, fl, ci} ->
          code =
            """
            const c#{ci} = #{js_constraint(constraint)};
            {
              const denied = muro_repr_constraint(path, "#{tag(ctor)}", #{idx}, #{js_opt_str(name)}, c#{ci});
              if (denied) return denied;
            }
            """
            |> String.trim()

          fl1 = if erased?, do: fl, else: fl ++ ["c#{ci}.value"]
          {ch ++ [code], fl1, ci + 1}
      end)

    checks = Enum.join(checks_list, "\n")

    """
    const host = (() => {
    #{ind(dec_stmts(inner, plans))}
    })();
    if (host.error) return host;
    #{binds}
    #{checks}
    return { ok: { value: #{data(ctor, fields)}, table: host.ok.table } };
    """
    |> String.trim()
  end

  defp le_enc(inner, layout, pub, plans) do
    ctor = arm_ctor(inner)
    rt = runtime_layout(layout)

    """
    if (!muro_repr_is_ctor(value, "#{tag(ctor)}", #{length(rt)})) return #{bad()};
    #{le_enc_body(inner, rt, pub, plans)}
    """
    |> String.trim()
  end

  defp le_enc_arm(inner, layout, pub, plans) do
    ctor = arm_ctor(inner)
    rt = runtime_layout(layout)

    """
    if (muro_repr_is_ctor(value, "#{tag(ctor)}", #{length(rt)})) {
    #{ind(le_enc_body(inner, rt, pub, plans))}
    }
    """
    |> String.trim()
  end

  # `value.fields` here is the runtime constructor (non-erased fields). The
  # inner encoder sees only the host fields, under a fresh `value`.
  defp le_enc_body(inner, rt, pub, plans) do
    ctor = arm_ctor(inner)

    host_fields =
      rt
      |> Enum.with_index()
      |> Enum.flat_map(fn
        {{:host, _}, decl} -> ["value.fields[#{decl}]"]
        _ -> []
      end)

    """
    const hostValue = { tag: "#{tag(ctor)}", fields: [#{Enum.join(host_fields, ", ")}] };
    return (() => {
      const value = hostValue;
    #{ind(enc_stmts(inner, pub, plans))}
    })();
    """
    |> String.trim()
  end

  defp js_opt_str(nil), do: "null"
  defp js_opt_str(s) when is_binary(s), do: "\"#{js(s)}\""

  defp js_ref({:host, i}), do: "f#{i}"
  defp js_ref({:local, id}), do: "l#{id}"

  defp js_nat_end({:n, n}) when is_integer(n), do: Integer.to_string(n) <> "n"
  defp js_nat_end({:v, ref}), do: js_ref(ref)

  defp js_nat_end({:v, ref, k}) when is_integer(k) and k > 0,
    do: "(#{js_ref(ref)} + #{k}n)"

  defp js_nat_end({:slen, ref}), do: "muro_repr_str_len(#{js_ref(ref)})"

  defp js_nat_end({:slen, ref, k}) when is_integer(k) and k > 0,
    do: "(muro_repr_str_len(#{js_ref(ref)}) + #{k}n)"

  defp js_str_end({:lit, bin}), do: "\"#{js(bin)}\""
  defp js_str_end({:v, ref}), do: js_ref(ref)

  defp js_constraint(:unit), do: "{ ok: true, value: null }"
  defp js_constraint(:empty), do: "null"

  defp js_constraint({:le, left, right}) do
    "muro_repr_check_le(#{js_nat_end(left)}, #{js_nat_end(right)})"
  end

  defp js_constraint({:str_eq, a, b, true}) do
    "(#{js_str_end(a)} === #{js_str_end(b)} ? { ok: true, value: null } : null)"
  end

  defp js_constraint({:str_eq, a, b, false}) do
    "(#{js_str_end(a)} !== #{js_str_end(b)} ? { ok: true, value: null } : null)"
  end

  defp js_constraint({:str_prefix, ref, pfx, true}) do
    "(#{js_ref(ref)}.startsWith(\"#{js(pfx)}\") ? { ok: true, value: null } : null)"
  end

  defp js_constraint({:str_prefix, ref, pfx, false}) do
    "(!#{js_ref(ref)}.startsWith(\"#{js(pfx)}\") ? { ok: true, value: null } : null)"
  end

  defp js_constraint({:maybe, ref, nothing_c, _just_c, local_id, cn, cj}) do
    "(#{js_ref(ref)}.tag === \"#{tag(nothing_c)}\" ? #{js_constraint(cn)} : (() => { const l#{local_id} = #{js_ref(ref)}.fields[0]; return #{js_constraint(cj)}; })())"
  end

  defp js_constraint({:or, lc, rc, ca, cb}) do
    "(() => { const _a = #{js_constraint(ca)}; if (_a && _a.ok) return { ok: true, value: { tag: \"#{tag(lc)}\", fields: [_a.value] } }; const _b = #{js_constraint(cb)}; if (_b && _b.ok) return { ok: true, value: { tag: \"#{tag(rc)}\", fields: [_b.value] } }; return null; })()"
  end

  defp js_constraint({:cases, ref, arms}) do
    checks =
      Enum.map_join(arms, "\n", fn {ctor, binders, body} ->
        binds =
          binders
          |> Enum.with_index()
          |> Enum.flat_map(fn {{id, _kind}, i} ->
            if Repr.uses_local?(body, id),
              do: ["  const l#{id} = _s.fields[#{i}];"],
              else: []
          end)
          |> Enum.join("\n")

        bind_block = if binds == "", do: "", else: "\n" <> binds

        """
        if (_s && _s.tag === "#{tag(ctor)}" && _s.fields && _s.fields.length === #{length(binders)}) {#{bind_block}
          return #{js_constraint(body)};
        }
        """
        |> String.trim()
      end)

    """
    (() => {
      const _s = #{js_ref(ref)};
      #{checks}
      return null;
    })()
    """
    |> String.trim()
  end

  defp bad, do: "{ error: { path: [], reason: { k: \"bad_value\", value } } }"
  defp bad_of(v), do: "{ error: { path: [], reason: { k: \"bad_value\", value: #{v} } } }"

  defp js(s) when is_binary(s) do
    s
    |> String.replace("\\", "\\\\")
    |> String.replace("\"", "\\\"")
    |> String.replace("\n", "\\n")
    |> String.replace("\r", "\\r")
    |> String.replace("\t", "\\t")
  end

  # -- names -----------------------------------------------------------------

  defp collide(source, taken, plans) do
    hit = Enum.find(defined(source), &MapSet.member?(taken, &1))

    if hit do
      owner =
        Enum.find(plans, fn {d, _} ->
          fun = Repr.snake_ident(d.name)

          hit in [
            "decode_" <> fun,
            "encode_" <> fun,
            "muro_repr_dec_" <> fun,
            "muro_repr_enc_" <> fun
          ]
        end)

      d = if owner, do: elem(owner, 0), else: elem(hd(plans), 0)
      {:error, blame(d, "#{hit} collides with an existing JavaScript name")}
    else
      :ok
    end
  end

  defp defined(source) do
    Regex.scan(~r/function ([A-Za-z0-9_]+)\(/, source) |> Enum.map(fn [_, name] -> name end)
  end

  defp blame(d, msg) do
    "#{Muro.Print.loc_prefix(Map.get(d, :loc))}repr #{d.name}: #{msg}"
  end

  defp export_names(set, plans) do
    codecs =
      Enum.flat_map(plans, fn {d, _} ->
        fun = Repr.snake_ident(d.name)
        ["decode_" <> fun, "encode_" <> fun]
      end)

    helpers =
      ["muro_repr_table_new", "muro_repr_table_names", "muro_repr_atom"]
      |> Enum.filter(&MapSet.member?(set, &1))

    codecs ++ helpers
  end

  defp clauses(names) do
    Enum.map(names, fn
      "muro_repr_table_new" -> "export function muro_repr_table_new(names)"
      "muro_repr_table_names" -> "export function muro_repr_table_names(table)"
      "muro_repr_atom" -> "export function muro_repr_atom(name)"
      "decode_" <> _ = name -> "export function #{name}(value, table)"
      "encode_" <> _ = name -> "export function #{name}(value, table)"
    end)
  end

  defp type_spell(name, types) do
    case Map.get(types, name) do
      %{spell: spell} ->
        spell

      _ ->
        case name do
          "Nat" -> "Nat"
          "String" -> "string"
          _ -> "unknown"
        end
    end
  end

  defp dts(plans, types, set) do
    sigs =
      Enum.map_join(plans, "\n", fn {d, _} ->
        fun = Repr.snake_ident(d.name)
        spell = type_spell(d.name, types)

        """
        export function decode_#{fun}(value: unknown, table?: ReprTable): ReprDecode<#{spell}>;
        export function encode_#{fun}(value: #{spell}, table: ReprTable): ReprEncode;
        """
        |> String.trim()
      end)

    helpers =
      [
        if(MapSet.member?(set, "muro_repr_table_new"),
          do: "export function muro_repr_table_new(names?: readonly string[]): ReprTable;"
        ),
        if(MapSet.member?(set, "muro_repr_table_names"),
          do: "export function muro_repr_table_names(table: ReprTable): readonly string[];"
        ),
        if(MapSet.member?(set, "muro_repr_atom"),
          do: "export function muro_repr_atom(name: string): { readonly atom: string };"
        )
      ]
      |> Enum.reject(&is_nil/1)
      |> Enum.join("\n")

    String.trim(reason_types(plans) <> "\n\n" <> sigs <> "\n" <> helpers)
  end

  # Extra reasons are added only when the book uses them, so a book that
  # does not stays byte-identical.
  defp reason_types(plans) do
    text = dts_types()
    extra = reason_lines(plans)

    if extra == "" do
      text
    else
      String.replace(
        text,
        ~s(| { readonly k: "duplicate_key"; readonly key: unknown; readonly message: string };),
        ~s(| { readonly k: "duplicate_key"; readonly key: unknown; readonly message: string }\n) <>
          extra <> ";"
      )
    end
  end

  defp reason_lines(plans) do
    used =
      Enum.reduce(plans, MapSet.new(), fn {_, codec}, acc ->
        walk(codec, acc, fn
          {:with_le, _, _}, a ->
            MapSet.put(a, :constraint)

          {:timestamp}, a ->
            MapSet.put(a, :not_timestamp)

          {:timestamp_minutes}, a ->
            MapSet.put(a, :not_timestamp)

          {:integer_string}, a ->
            MapSet.put(a, :not_integer_string)

          {:num, :str, _, _}, a ->
            MapSet.put(a, :not_integer_string)

          {:num, wire, _, _}, a when wire in [:dec, :dec_round] ->
            a
            |> MapSet.put(:not_decimal)
            |> MapSet.put(:too_many_decimal_places)
            |> MapSet.put(:not_exact_decimal)

          {:num, :dec_str, _, _}, a ->
            a |> MapSet.put(:not_decimal) |> MapSet.put(:too_many_decimal_places)

          _, a ->
            a
        end)
      end)

    [
      if(MapSet.member?(used, :constraint),
        do:
          ~s(| { readonly k: "constraint"; readonly ctor: string; readonly field: number; readonly name: string | null })
      ),
      if(MapSet.member?(used, :not_timestamp),
        do: ~s(| { readonly k: "not_timestamp"; readonly value: unknown })
      ),
      if(MapSet.member?(used, :not_integer_string),
        do: ~s(| { readonly k: "not_integer_string"; readonly value: unknown })
      ),
      if(MapSet.member?(used, :not_decimal),
        do: ~s(| { readonly k: "not_decimal"; readonly value: unknown })
      ),
      if(MapSet.member?(used, :too_many_decimal_places),
        do: ~s(| { readonly k: "too_many_decimal_places"; readonly value: unknown })
      ),
      if(MapSet.member?(used, :not_exact_decimal),
        do: ~s(| { readonly k: "not_exact_decimal"; readonly value: unknown })
      )
    ]
    |> Enum.reject(&is_nil/1)
    |> Enum.join("\n")
  end

  @doc false
  # Scanned from `dts_types/0`, so a new repr alias stays reserved.
  def exported_type_names, do: Muro.Emit.Name.type_alias_names(dts_types())

  defp dts_types do
    """
    export type ReprPath = readonly (string | number | { readonly k: "key"; readonly key: unknown } | { readonly atom: string })[];
    export type ReprReason =
      | { readonly k: "not_boolean"; readonly value: unknown }
      | { readonly k: "not_integer"; readonly value: unknown }
      | { readonly k: "negative_integer"; readonly value: unknown }
      | { readonly k: "nat_too_large"; readonly value: unknown }
      | { readonly k: "not_map"; readonly value: unknown }
      | { readonly k: "missing_key"; readonly key: unknown }
      | { readonly k: "unexpected_key"; readonly key: unknown }
      | { readonly k: "nil_not_allowed"; readonly value: unknown }
      | { readonly k: "no_variant"; readonly names: readonly string[]; readonly value: unknown }
      | { readonly k: "not_list"; readonly value: unknown }
      | { readonly k: "not_tuple"; readonly value: unknown }
      | { readonly k: "wrong_tuple_size"; readonly size: number; readonly value: unknown }
      | { readonly k: "expected"; readonly literal: unknown; readonly value: unknown }
      | { readonly k: "ambiguous_key"; readonly key: unknown }
      | { readonly k: "not_string"; readonly value: unknown }
      | { readonly k: "too_many_names"; readonly max: number }
      | { readonly k: "keys_collide"; readonly a: unknown; readonly b: unknown }
      | { readonly k: "bad_table"; readonly message: string }
      | { readonly k: "bad_value"; readonly value: unknown }
      | { readonly k: "no_name"; readonly index: number; readonly message: string }
      | { readonly k: "reserved_name"; readonly name: string; readonly message: string }
      | { readonly k: "duplicate_key"; readonly key: unknown; readonly message: string };
    export type ReprTable = { readonly by_name: { readonly [name: string]: number }; readonly by_index: { readonly [index: string]: string } };
    export type ReprDecode<T> = { readonly ok: { readonly value: T; readonly table: ReprTable } } | { readonly error: { readonly path: ReprPath; readonly reason: ReprReason } };
    export type ReprEncode = { readonly ok: unknown } | { readonly error: { readonly path: ReprPath; readonly reason: ReprReason } };
    """
    |> String.trim()
  end

  # -- helper selection ------------------------------------------------------

  defp close(needed, helpers), do: Enum.reduce(needed, MapSet.new(), &pull(&1, &2, helpers))

  defp pull(name, acc, helpers) do
    if MapSet.member?(acc, name) do
      acc
    else
      acc = MapSet.put(acc, name)

      case Map.get(helpers, name) do
        nil -> acc
        src -> Enum.reduce(called(src), acc, &pull(&1, &2, helpers))
      end
    end
  end

  defp called(source) do
    Regex.scan(~r/muro_repr_[a-z0-9_]+/, source) |> Enum.map(fn [name] -> name end) |> Enum.uniq()
  end

  defp add_atom(set) do
    if MapSet.member?(set, "muro_repr_is_atom") or MapSet.member?(set, "muro_repr_atom") do
      set
      |> MapSet.put("muro_repr_is_atom")
      |> MapSet.put("muro_repr_atom")
      |> MapSet.put("muro_repr_atom_sym")
    else
      set
    end
  end

  defp emit_consts(set) do
    parts = []

    parts =
      if MapSet.member?(set, "muro_repr_nat_max"),
        do: parts ++ ["const muro_repr_nat_max = 1_000_000;"],
        else: parts

    parts =
      if MapSet.member?(set, "muro_repr_atom_sym"),
        do: parts ++ ["const muro_repr_atom_sym = Symbol.for(\"muro.repr.atom\");"],
        else: parts

    Enum.join(parts, "\n")
  end

  defp emit_helpers(set, helpers) do
    set
    |> MapSet.to_list()
    |> Enum.filter(&(Map.has_key?(helpers, &1) and not MapSet.member?(@consts, &1)))
    |> Enum.sort_by(&helper_rank/1)
    |> Enum.map_join("\n\n", fn name ->
      src = helpers |> Map.fetch!(name) |> String.trim()

      if MapSet.member?(@exported, name) do
        String.replace_prefix(src, "function ", "export function ")
      else
        src
      end
    end)
  end

  defp helper_rank(name) do
    case Enum.find_index(@helper_order, &(&1 == name)) do
      nil -> 1000
      i -> i
    end
  end

  defp interned_kinds(plans) do
    Enum.reduce(plans, MapSet.new(), fn {_, codec}, acc ->
      walk(codec, acc, fn
        {:interned, :nat, _}, a -> MapSet.put(a, :nat)
        {:interned, {:bin, _, _, _}, _}, a -> MapSet.put(a, :bin)
        _, a -> a
      end)
    end)
  end

  defp num_fallback?(plans) do
    Enum.any?(plans, fn {_, codec} ->
      walk(codec, false, fn
        {:else, _, {:num, _}}, _ -> true
        _, acc -> acc
      end)
    end)
  end

  defp walk(codec, acc, fun) do
    acc = fun.(codec, acc)

    case codec do
      {:list, _, _, el} -> walk(el, acc, fun)
      {:nullable, _, _, el} -> walk(el, acc, fun)
      {:wrap, _, el} -> walk(el, acc, fun)
      {:unwrap, _, el} -> walk(el, acc, fun)
      {:opt, _, _, _, el, _} -> walk(el, acc, fun)
      {:map_of, key, val, _} -> walk(val, walk(key, acc, fun), fun)
      {:else, inner, _} -> walk(inner, acc, fun)
      {:tuple, _, comps} -> Enum.reduce(comps, acc, &walk_part(&1, &2, fun))
      {:map, _, _, entries} -> Enum.reduce(entries, acc, &walk_part(&1, &2, fun))
      {:choice, arms} -> Enum.reduce(arms, acc, &walk(&1, &2, fun))
      {:with_le, inner, _} -> walk(inner, acc, fun)
      {:signed_num, _, _, inner} -> walk(inner, acc, fun)
      _ -> acc
    end
  end

  defp walk_part({:field, codec}, acc, fun), do: walk(codec, acc, fun)
  defp walk_part({:field, _, codec}, acc, fun), do: walk(codec, acc, fun)
  defp walk_part({:opt, _, _, _, codec, _}, acc, fun), do: walk(codec, acc, fun)
  defp walk_part(_, acc, _fun), do: acc

  defp ind(text) do
    text
    |> String.trim()
    |> String.split("\n")
    |> Enum.map_join("\n", fn
      "" -> ""
      line -> "  " <> line
    end)
  end

  # -- helper sources --------------------------------------------------------

  defp helper_sources(kinds, keep_nat) do
    %{
      "muro_repr_table_new" => table_new_src(),
      "muro_repr_table_names" => table_names_src(),
      "muro_repr_table_check" => table_check_src(),
      "muro_repr_borrow_begin" => borrow_src(),
      "muro_repr_table_copy" => table_copy_src(),
      "muro_repr_inspect" => inspect_src(),
      "muro_repr_is_ctor" => is_ctor_src(),
      "muro_repr_is_int" => is_int_src(),
      "muro_repr_is_atom" => is_atom_src(),
      "muro_repr_atom" => atom_src(),
      "muro_repr_is_plain" => is_plain_src(),
      "muro_repr_is_map" => is_map_src(),
      "muro_repr_is_data" => is_data_src(),
      "muro_repr_show" => show_src(),
      "muro_repr_key_eq" => key_eq_src(),
      "muro_repr_lit_eq" => lit_eq_src(),
      "muro_repr_lookup" => lookup_src(),
      "muro_repr_keys" => keys_src(),
      "muro_repr_keys_have" => keys_have_src(),
      "muro_repr_path_key" => path_key_src(),
      "muro_repr_has_lit" => has_lit_src(),
      "muro_repr_fetch" => fetch_src(),
      "muro_repr_tag" => tag_src(),
      "muro_repr_expect" => expect_src(),
      "muro_repr_atom_name" => atom_name_src(),
      "muro_repr_wire_rank" => wire_rank_src(),
      "muro_repr_str_cmp" => str_cmp_src(),
      "muro_repr_wire_cmp" => wire_cmp_src(),
      "muro_repr_array_cmp" => array_cmp_src(),
      "muro_repr_map_cmp" => map_cmp_src(),
      "muro_repr_entries" => entries_src(),
      "muro_repr_no_extra" => no_extra_src(),
      "muro_repr_ambiguous" => ambiguous_src(),
      "muro_repr_decode_nat" => decode_nat_src(),
      "muro_repr_encode_nat" => encode_nat_src(),
      "muro_repr_decode_str" => decode_str_src(),
      "muro_repr_encode_str" => encode_str_src(),
      "muro_repr_decode_bool" => decode_bool_src(),
      "muro_repr_encode_bool" => encode_bool_src(),
      "muro_repr_decode_optional" => optional_src(),
      "muro_repr_put_optional" => put_optional_src(),
      "muro_repr_decode_nullable" => nullable_dec_src(),
      "muro_repr_encode_nullable" => nullable_enc_src(),
      "muro_repr_list_decode" => list_dec_src(),
      "muro_repr_list_encode" => list_enc_src(),
      "muro_repr_string_ok" => string_ok_src(),
      "muro_repr_decode_interned" => interned_dec_src(),
      "muro_repr_intern_index" => intern_index_src(),
      "muro_repr_name_term" => name_term_src(kinds),
      "muro_repr_name_index" => name_index_src(kinds),
      "muro_repr_encode_interned" => interned_enc_src(),
      "muro_repr_bin_from" => bin_from_src(),
      "muro_repr_bin_index" => bin_index_src(),
      "muro_repr_term_eq" => term_eq_src(),
      "muro_repr_term_key" => term_key_src(),
      "muro_repr_map_put" => map_put_src(),
      "muro_repr_finish_map" => finish_map_src(),
      "muro_repr_finish_entries" => finish_entries_src(),
      "muro_repr_map_of_decode" => map_of_dec_src(),
      "muro_repr_map_of_encode" => map_of_enc_src(),
      "muro_repr_path_eq" => path_eq_src(),
      "muro_repr_seg_eq" => seg_eq_src(),
      "muro_repr_else" => else_src(keep_nat),
      "muro_repr_floor_div" => floor_div_src(),
      "muro_repr_days_from_civil" => days_from_civil_src(),
      "muro_repr_civil_from_days" => civil_from_days_src(),
      "muro_repr_civil_seconds" => civil_seconds_src(),
      "muro_repr_timestamp_max" => timestamp_max_src(),
      "muro_repr_valid_date" => valid_date_src(),
      "muro_repr_offset" => offset_src(),
      "muro_repr_parse_timestamp" => parse_timestamp_src(),
      "muro_repr_format_timestamp" => format_timestamp_src(),
      "muro_repr_decode_timestamp" => decode_timestamp_src(),
      "muro_repr_encode_timestamp" => encode_timestamp_src(),
      "muro_repr_decode_timestamp_minutes" => decode_minutes_src(),
      "muro_repr_encode_timestamp_minutes" => encode_minutes_src(),
      "muro_repr_decode_integer_string" => decode_integer_string_src(),
      "muro_repr_encode_integer_string" => encode_integer_string_src(),
      "muro_repr_le" => le_src(),
      "muro_repr_constraint" => constraint_src(),
      "muro_repr_check_le" => check_le_src(),
      "muro_repr_str_len" => str_len_src()
    }
    |> Map.merge(number_helper_sources())
  end

  defp max_js(:wide), do: "null"
  defp max_js(n) when is_integer(n), do: Integer.to_string(n) <> "n"

  defp num_guard(:int), do: "muro_repr_is_exact_int(value)"
  defp num_guard(:str), do: "typeof value === \"string\""
  defp num_guard(wire) when wire in [:dec, :dec_round], do: "muro_repr_is_decimal(value)"
  defp num_guard(:dec_str), do: "typeof value === \"string\""

  defp encode_wire(wire), do: Atom.to_string(wire)

  defp number_helper_sources do
    %{
      "muro_repr_decode_num" => """
      function muro_repr_decode_num(value, path, table, wire, scale, maxn, signed) {
        const got = muro_repr_take_num(value, wire, scale);
        if (got.error) return { error: { path, reason: { k: got.error, value } } };
        if (got.sign === "neg" && !signed) return { error: { path, reason: { k: "negative_integer", value } } };
        if (maxn !== null && got.mag > maxn) return { error: { path, reason: { k: "nat_too_large", value } } };
        if (wire === "dec" && !muro_repr_exact_dec(got.mag, scale)) return { error: { path, reason: { k: "not_exact_decimal", value } } };
        if (signed) return { ok: { sign: got.sign, mag: got.mag, table } };
        return { ok: { value: got.mag, table } };
      }
      """,
      "muro_repr_encode_num" => """
      function muro_repr_encode_num(sign, mag, wire, scale) {
        if (typeof mag !== "bigint" || mag < 0n) return { error: { path: [], reason: { k: "bad_value", value: mag } } };
        if (mag === 0n) sign = "pos";
        if (wire === "int") return { ok: muro_repr_host_int(sign, mag) };
        if (wire === "str") return { ok: muro_repr_signed_text(sign, mag.toString()) };
        if (wire === "dec_str") return { ok: muro_repr_signed_text(sign, muro_repr_fixed_text(mag, scale)) };
        const text = muro_repr_shortest_text(mag, scale);
        if (text.includes(".")) {
          if (!muro_repr_exact_dec(mag, scale)) return { error: { path: [], reason: { k: "not_exact_decimal", value: mag } } };
          return { ok: Number(muro_repr_signed_text(sign, text)) };
        }
        return { ok: muro_repr_host_int(sign, BigInt(text)) };
      }
      """,
      "muro_repr_encode_signed_value" => """
      function muro_repr_encode_signed_value(value, neg, pos, wire, scale) {
        if (muro_repr_is_ctor(value, neg, 1) && typeof value.fields[0] === "bigint" && value.fields[0] >= 0n) {
          return muro_repr_encode_num("neg", value.fields[0], wire, scale);
        }
        if (muro_repr_is_ctor(value, pos, 1) && typeof value.fields[0] === "bigint" && value.fields[0] >= 0n) {
          return muro_repr_encode_num("pos", value.fields[0], wire, scale);
        }
        return { error: { path: [], reason: { k: "bad_value", value } } };
      }
      """,
      "muro_repr_take_num" => """
      function muro_repr_take_num(value, wire, scale) {
        if (wire === "int") return muro_repr_take_int(value);
        if (wire === "str") return muro_repr_take_int_string(value);
        if (wire === "dec" || wire === "dec_str") return muro_repr_take_dec(value, wire, scale);
        return { error: "not_integer" };
      }
      """,
      "muro_repr_take_int" => """
      function muro_repr_take_int(value) {
        if (!muro_repr_is_exact_int(value)) return { error: "not_integer" };
        if (typeof value === "bigint") {
          if (value < 0n) return { sign: "neg", mag: -value };
          return { sign: "pos", mag: value };
        }
        if (Object.is(value, -0) || value === 0) return { sign: "pos", mag: 0n };
        if (value < 0) return { sign: "neg", mag: BigInt(-value) };
        return { sign: "pos", mag: BigInt(value) };
      }
      """,
      "muro_repr_take_int_string" => """
      function muro_repr_take_int_string(value) {
        if (typeof value !== "string") return { error: "not_integer_string" };
        const parts = muro_repr_split_sign(value);
        if (!parts || parts.body === "" || !muro_repr_num_digits(parts.body)) return { error: "not_integer_string" };
        const mag = BigInt(parts.body);
        return { sign: muro_repr_sign_of(parts.sign, mag), mag };
      }
      """,
      "muro_repr_take_dec" => """
      function muro_repr_take_dec(value, wire, scale) {
        if (typeof value === "string") return muro_repr_user_dec(value, scale);
        if (wire === "dec_str") return { error: "not_decimal" };
        if (typeof value === "bigint" || (typeof value === "number" && Number.isSafeInteger(value))) {
          const n = typeof value === "bigint" ? value : BigInt(value);
          const neg = n < 0n;
          const mag = (neg ? -n : n) * muro_repr_pow10(scale);
          return { sign: muro_repr_sign_of(neg ? "neg" : "pos", mag), mag };
        }
        if (typeof value === "number") return muro_repr_take_float(value, scale);
        return { error: "not_decimal" };
      }
      """,
      "muro_repr_take_float" => """
      function muro_repr_take_float(f, scale) {
        if (typeof f !== "number" || !Number.isFinite(f)) return { error: "not_decimal" };
        const parsed = muro_repr_parse_host(String(f));
        if (!parsed) return { error: "not_decimal" };
        if (parsed.frac.length > scale) return { error: "too_many_decimal_places" };
        const mag = muro_repr_scaled(parsed.intDigits, parsed.frac, scale);
        return { sign: muro_repr_sign_of(parsed.sign, mag), mag };
      }
      """,
      "muro_repr_is_exact_int" => """
      function muro_repr_is_exact_int(value) {
        if (typeof value === "bigint") return true;
        if (typeof value !== "number" || !Number.isFinite(value)) return false;
        return Number.isSafeInteger(value) || value === 0;
      }
      """,
      "muro_repr_is_decimal" => """
      function muro_repr_is_decimal(value) {
        if (typeof value === "string" || typeof value === "bigint") return true;
        return typeof value === "number" && Number.isFinite(value);
      }
      """,
      "muro_repr_split_sign" => """
      function muro_repr_split_sign(text) {
        if (text === "" || text === "-" || text.startsWith("+")) return null;
        if (text.startsWith("-")) return { sign: "neg", body: text.slice(1) };
        return { sign: "pos", body: text };
      }
      """,
      "muro_repr_sign_of" => """
      function muro_repr_sign_of(sign, mag) {
        if (mag === 0n) return "pos";
        return sign;
      }
      """,
      "muro_repr_num_digits" => """
      function muro_repr_num_digits(text) {
        return text.length > 0 && /^[0-9]+$/.test(text);
      }
      """,
      "muro_repr_user_dec" => """
      function muro_repr_user_dec(text, scale) {
        const parts = muro_repr_split_sign(text);
        if (!parts) return { error: "not_decimal" };
        const body = muro_repr_dec_body(parts.body);
        if (!body) return { error: "not_decimal" };
        if (body.frac.length > scale) return { error: "too_many_decimal_places" };
        const mag = muro_repr_scaled(body.intDigits, body.frac, scale);
        return { sign: muro_repr_sign_of(parts.sign, mag), mag };
      }
      """,
      "muro_repr_dec_body" => """
      function muro_repr_dec_body(body) {
        const m = /^([0-9]+)(?:\\.([0-9]+))?$/.exec(body);
        if (!m) return null;
        if (m[2] === undefined) return { intDigits: m[1], frac: "" };
        if (m[2] === "") return null;
        return { intDigits: m[1], frac: m[2] };
      }
      """,
      "muro_repr_scaled" => """
      function muro_repr_scaled(intDigits, fracDigits, scale) {
        const pad = scale - fracDigits.length;
        return BigInt(intDigits + fracDigits + "0".repeat(pad < 0 ? 0 : pad));
      }
      """,
      "muro_repr_pow10" => """
      function muro_repr_pow10(n) {
        let p = 1n;
        for (let i = 0; i < n; i++) p *= 10n;
        return p;
      }
      """,
      "muro_repr_parse_host" => """
      function muro_repr_parse_host(text) {
        const parts = muro_repr_split_sign(text);
        if (!parts) return null;
        const split = muro_repr_split_exp(parts.body);
        const body = muro_repr_dec_body(split.sig);
        if (!body) return null;
        const exp = muro_repr_exp_int(split.exp);
        if (exp === null) return null;
        let shifted = muro_repr_shift_point(body.intDigits, body.frac, exp);
        shifted = muro_repr_trim_dec(shifted.intDigits, shifted.frac);
        let sign = parts.sign;
        if (shifted.intDigits === "0" && shifted.frac === "") sign = "pos";
        return { sign, intDigits: shifted.intDigits, frac: shifted.frac };
      }
      """,
      "muro_repr_split_exp" => """
      function muro_repr_split_exp(body) {
        const i = body.search(/[eE]/);
        if (i < 0) return { sig: body, exp: "" };
        return { sig: body.slice(0, i), exp: body.slice(i + 1) };
      }
      """,
      "muro_repr_exp_int" => """
      function muro_repr_exp_int(exp) {
        if (exp === "") return 0;
        let sign = 1;
        let rest = exp;
        if (exp[0] === "+" || exp[0] === "-") {
          if (exp[0] === "-") sign = -1;
          rest = exp.slice(1);
        }
        if (!muro_repr_num_digits(rest)) return null;
        return sign * Number(rest);
      }
      """,
      "muro_repr_shift_point" => """
      function muro_repr_shift_point(intDigits, fracDigits, exp) {
        const digits = intDigits + fracDigits;
        const point = intDigits.length + exp;
        if (point >= digits.length) return { intDigits: digits + "0".repeat(point - digits.length), frac: "" };
        if (point <= 0) return { intDigits: "0", frac: "0".repeat(-point) + digits };
        return { intDigits: digits.slice(0, point), frac: digits.slice(point) };
      }
      """,
      "muro_repr_trim_dec" => """
      function muro_repr_trim_dec(intDigits, fracDigits) {
        intDigits = intDigits.replace(/^0+/, "");
        if (intDigits === "") intDigits = "0";
        return { intDigits, frac: fracDigits.replace(/0+$/, "") };
      }
      """,
      "muro_repr_exact_dec" => """
      function muro_repr_exact_dec(mag, scale) {
        const text = muro_repr_shortest_text(mag, scale);
        if (!text.includes(".")) return true;
        const f = Number(text);
        if (!Number.isFinite(f)) return false;
        return muro_repr_norm_text(text) === muro_repr_norm_text(String(f));
      }
      """,
      "muro_repr_norm_text" => """
      function muro_repr_norm_text(text) {
        const parsed = muro_repr_parse_host(text);
        if (!parsed) return text;
        if (parsed.frac === "") return parsed.intDigits;
        return parsed.intDigits + "." + parsed.frac;
      }
      """,
      "muro_repr_shortest_text" => """
      function muro_repr_shortest_text(mag, scale) {
        if (scale === 0) return mag.toString();
        const fixed = muro_repr_fixed_text(mag, scale);
        const dot = fixed.indexOf(".");
        const frac = fixed.slice(dot + 1).replace(/0+$/, "");
        if (frac === "") return fixed.slice(0, dot);
        return fixed.slice(0, dot) + "." + frac;
      }
      """,
      "muro_repr_fixed_text" => """
      function muro_repr_fixed_text(mag, scale) {
        let digits = mag.toString();
        while (digits.length < scale + 1) digits = "0" + digits;
        const cut = digits.length - scale;
        return digits.slice(0, cut) + "." + digits.slice(cut);
      }
      """,
      "muro_repr_host_int" => """
      function muro_repr_host_int(sign, mag) {
        const n = sign === "neg" ? -mag : mag;
        if (mag <= BigInt(Number.MAX_SAFE_INTEGER)) return Number(n);
        return n;
      }
      """,
      "muro_repr_signed_text" => """
      function muro_repr_signed_text(sign, text) {
        if (sign === "neg") return "-" + text;
        return text;
      }
      """,
      "muro_repr_decode_rounded" => """
      function muro_repr_decode_rounded(value, path, table, scale, maxn, signed) {
        if (typeof value === "number" && !Number.isSafeInteger(value)) {
          const got = muro_repr_round_float(value, scale);
          if (got.error) return { error: { path, reason: { k: got.error, value } } };
          if (got.sign === "neg" && !signed) return { error: { path, reason: { k: "negative_integer", value } } };
          if (maxn !== null && got.mag > maxn) return { error: { path, reason: { k: "nat_too_large", value } } };
          if (signed) return { ok: { sign: got.sign, mag: got.mag, table } };
          return { ok: { value: got.mag, table } };
        }
        return muro_repr_decode_num(value, path, table, "dec", scale, maxn, signed);
      }
      """,
      "muro_repr_decode_signed_rounded" => """
      function muro_repr_decode_signed_rounded(value, path, table, neg, pos, scale, maxn) {
        const step = muro_repr_decode_rounded(value, path, table, scale, maxn, true);
        if (step.error) return step;
        const tag = step.ok.sign === "neg" ? neg : pos;
        return { ok: { value: { tag, fields: [step.ok.mag] }, table: step.ok.table } };
      }
      """,
      "muro_repr_round_float" => """
      function muro_repr_round_float(f, scale) {
        if (typeof f !== "number" || !Number.isFinite(f)) return { error: "not_decimal" };
        const bits = new BigUint64Array(new Float64Array([f]).buffer)[0];
        const sign = bits >> 63n;
        const exp = Number((bits >> 52n) & 0x7ffn);
        const frac = bits & ((1n << 52n) - 1n);
        if (exp === 0 && frac === 0n) return { sign: "pos", mag: 0n };
        const ratio = muro_repr_float_ratio(exp, frac);
        const mag = muro_repr_half_even(ratio.numer * muro_repr_pow10(scale), ratio.denom);
        return { sign: sign === 1n && mag !== 0n ? "neg" : "pos", mag };
      }
      """,
      "muro_repr_float_ratio" => """
      function muro_repr_float_ratio(exp, frac) {
        if (exp === 0) return { numer: frac, denom: 1n << 1074n };
        const mant = (1n << 52n) + frac;
        const e = exp - 1075;
        if (e >= 0) return { numer: mant << BigInt(e), denom: 1n };
        return { numer: mant, denom: 1n << BigInt(-e) };
      }
      """,
      "muro_repr_half_even" => """
      function muro_repr_half_even(numer, denom) {
        const q = numer / denom;
        const twice = (numer % denom) * 2n;
        if (twice < denom) return q;
        if (twice > denom) return q + 1n;
        if ((q & 1n) === 0n) return q;
        return q + 1n;
      }
      """,
      "muro_repr_encode_rounded" => """
      function muro_repr_encode_rounded(sign, mag, scale) {
        const got = muro_repr_encode_num(sign, mag, "dec", scale);
        if (got.error || typeof got.ok !== "number") return got;
        const rounded = muro_repr_round_float(got.ok, scale);
        if (rounded.error || rounded.mag !== mag) {
          return { error: { path: [], reason: { k: "not_exact_decimal", value: mag } } };
        }
        return got;
      }
      """,
      "muro_repr_encode_signed_rounded" => """
      function muro_repr_encode_signed_rounded(value, neg, pos, scale) {
        if (muro_repr_is_ctor(value, neg, 1) && typeof value.fields[0] === "bigint" && value.fields[0] >= 0n) {
          return muro_repr_encode_rounded("neg", value.fields[0], scale);
        }
        if (muro_repr_is_ctor(value, pos, 1) && typeof value.fields[0] === "bigint" && value.fields[0] >= 0n) {
          return muro_repr_encode_rounded("pos", value.fields[0], scale);
        }
        return { error: { path: [], reason: { k: "bad_value", value } } };
      }
      """
    }
  end

  defp table_new_src do
    """
    function muro_repr_table_new(names) {
      if (names === undefined) return { by_name: Object.create(null), by_index: Object.create(null) };
      if (!Array.isArray(names)) throw new Error("muro_repr_table_new expects a list of binaries, got: " + muro_repr_inspect(names));
      const by_name = Object.create(null);
      const by_index = Object.create(null);
      for (let i = 0; i < names.length; i++) {
        const name = names[i];
        if (typeof name !== "string") throw new Error("muro_repr_table_new expects a binary, got: " + muro_repr_inspect(name));
        if (Object.prototype.hasOwnProperty.call(by_name, name)) throw new Error("muro_repr_table_new duplicate name " + JSON.stringify(name));
        by_name[name] = i;
        by_index[String(i)] = name;
      }
      return { by_name, by_index };
    }
    """
  end

  defp table_names_src do
    """
    function muro_repr_table_names(table) {
      const checked = muro_repr_table_check(table, "muro_repr_table_names");
      if (checked.error) throw new Error(checked.error.reason.message);
      const by_index = checked.ok.by_index;
      const keys = Object.keys(by_index);
      keys.sort((a, b) => Number(a) - Number(b));
      return keys.map((k) => by_index[k]);
    }
    """
  end

  defp table_check_src do
    """
    function muro_repr_table_check(table, fun) {
      const message = fun + " table must be %{by_name: %{}, by_index: %{}}";
      const bad = { error: { path: [], reason: { k: "bad_table", message } } };
      if (table === null || typeof table !== "object" || Array.isArray(table) || table instanceof Map) return bad;
      if (Object.keys(table).length !== 2) return bad;
      if (!Object.prototype.hasOwnProperty.call(table, "by_name") || !Object.prototype.hasOwnProperty.call(table, "by_index")) return bad;
      const by_name = table.by_name;
      const by_index = table.by_index;
      if (by_name === null || typeof by_name !== "object" || Array.isArray(by_name) || by_name instanceof Map) return bad;
      if (by_index === null || typeof by_index !== "object" || Array.isArray(by_index) || by_index instanceof Map) return bad;
      return { ok: table };
    }
    """
  end

  # One private copy per decode call. `muro_repr_borrow` changes at each public
  # decode, so a table returned earlier is not written when the caller passes
  # it back. The mark lives in a WeakMap: `muro_repr_table_check` rejects a
  # table with any key besides `by_name` and `by_index`.
  defp borrow_src do
    """
    const muro_repr_owned = new WeakMap();
    let muro_repr_borrow = 0;
    function muro_repr_borrow_begin() {
      muro_repr_borrow += 1;
    }
    """
  end

  defp table_copy_src do
    """
    function muro_repr_table_copy(table) {
      const by_name = Object.create(null);
      const by_index = Object.create(null);
      const nameKeys = Object.keys(table.by_name);
      for (let i = 0; i < nameKeys.length; i++) by_name[nameKeys[i]] = table.by_name[nameKeys[i]];
      const indexKeys = Object.keys(table.by_index);
      for (let i = 0; i < indexKeys.length; i++) by_index[indexKeys[i]] = table.by_index[indexKeys[i]];
      const next = { by_name, by_index };
      muro_repr_owned.set(next, { borrow: muro_repr_borrow, size: nameKeys.length });
      return next;
    }
    """
  end

  defp inspect_src do
    """
    function muro_repr_inspect(value) {
      if (typeof value === "string") return JSON.stringify(value);
      if (typeof value === "bigint") return value.toString();
      if (typeof value === "number") return Object.is(value, -0) ? "-0" : String(value);
      if (typeof value === "boolean") return value ? "true" : "false";
      if (value === null) return "nil";
      if (value === undefined) return "undefined";
      if (Array.isArray(value)) return "[" + value.map(muro_repr_inspect).join(", ") + "]";
      if (typeof value === "function") return "#Function";
      try { return JSON.stringify(value); } catch (_e) { return Object.prototype.toString.call(value); }
    }
    """
  end

  defp is_ctor_src do
    """
    function muro_repr_is_ctor(value, tag, n) {
      return !!value && typeof value === "object" && !Array.isArray(value) && value.tag === tag && Array.isArray(value.fields) && value.fields.length === n;
    }
    """
  end

  defp is_int_src do
    """
    function muro_repr_is_int(value) {
      return typeof value === "bigint" || (typeof value === "number" && Number.isInteger(value));
    }
    """
  end

  defp is_atom_src do
    """
    function muro_repr_is_atom(value) {
      return !!value && typeof value === "object" && !Array.isArray(value) && typeof value.atom === "string" && value[muro_repr_atom_sym] === value.atom && Object.keys(value).length === 1;
    }
    """
  end

  defp atom_src do
    """
    function muro_repr_atom(name) {
      const o = { atom: name };
      o[muro_repr_atom_sym] = name;
      return o;
    }
    """
  end

  defp is_plain_src do
    """
    function muro_repr_is_plain(value) {
      if (value === null || typeof value !== "object" || Array.isArray(value) || value instanceof Map || muro_repr_is_atom(value)) return false;
      const proto = Object.getPrototypeOf(value);
      return proto === Object.prototype || proto === null;
    }
    """
  end

  defp is_map_src do
    """
    function muro_repr_is_map(value) {
      return value instanceof Map || muro_repr_is_plain(value);
    }
    """
  end

  defp is_data_src do
    """
    function muro_repr_is_data(value) {
      return !!value && typeof value === "object" && !Array.isArray(value) && typeof value.tag === "string" && Array.isArray(value.fields);
    }
    """
  end

  defp show_src do
    """
    function muro_repr_show(value) {
      if (muro_repr_is_atom(value)) return { atom: value.atom };
      return value;
    }
    """
  end

  defp key_eq_src do
    """
    function muro_repr_key_eq(a, b) {
      if (muro_repr_is_atom(a) || muro_repr_is_atom(b)) return muro_repr_is_atom(a) && muro_repr_is_atom(b) && a.atom === b.atom;
      if (typeof a === "number" && typeof b === "bigint") return Number.isSafeInteger(a) && BigInt(a) === b;
      if (typeof a === "bigint" && typeof b === "number") return Number.isSafeInteger(b) && a === BigInt(b);
      if (typeof a === "bigint" && typeof b === "bigint") return a === b;
      return Object.is(a, b);
    }
    """
  end

  defp lit_eq_src do
    """
    function muro_repr_lit_eq(value, literal) {
      if (muro_repr_is_atom(literal)) return muro_repr_is_atom(value) && value.atom === literal.atom;
      if (typeof literal === "number" || typeof literal === "bigint") {
        if (!muro_repr_is_int(value)) return false;
        const left = typeof value === "bigint" ? value : BigInt(value);
        const right = typeof literal === "bigint" ? literal : BigInt(literal);
        return left === right;
      }
      return Object.is(value, literal);
    }
    """
  end

  defp lookup_src do
    """
    function muro_repr_lookup(value, key) {
      if (value instanceof Map) {
        for (const [k, v] of value) if (muro_repr_key_eq(k, key)) return { found: true, value: v };
        return { found: false };
      }
      if (!muro_repr_is_plain(value) || typeof key !== "string") return { found: false };
      if (Object.prototype.hasOwnProperty.call(value, key)) return { found: true, value: value[key] };
      return { found: false };
    }
    """
  end

  defp keys_src do
    """
    function muro_repr_keys(value) {
      if (value instanceof Map) return Array.from(value.keys());
      if (muro_repr_is_plain(value)) return Object.keys(value);
      return [];
    }
    """
  end

  defp keys_have_src do
    """
    function muro_repr_keys_have(keys, key) {
      for (const k of keys) if (muro_repr_key_eq(k, key)) return true;
      return false;
    }
    """
  end

  defp path_key_src do
    """
    function muro_repr_path_key(path, key) {
      return path.concat([muro_repr_show(key)]);
    }
    """
  end

  defp has_lit_src do
    """
    function muro_repr_has_lit(value, key, literal) {
      const got = muro_repr_lookup(value, key);
      return got.found && muro_repr_lit_eq(got.value, literal);
    }
    """
  end

  defp fetch_src do
    """
    function muro_repr_fetch(value, path, key) {
      const got = muro_repr_lookup(value, key);
      if (!got.found) return { error: { path, reason: { k: "missing_key", key: muro_repr_show(key) } } };
      return { ok: got.value };
    }
    """
  end

  defp tag_src do
    """
    function muro_repr_tag(value, path, key, literal) {
      const got = muro_repr_lookup(value, key);
      if (!got.found) return { error: { path, reason: { k: "missing_key", key: muro_repr_show(key) } } };
      if (muro_repr_lit_eq(got.value, literal)) return { ok: true };
      return { error: { path: muro_repr_path_key(path, key), reason: { k: "expected", literal: muro_repr_show(literal), value: got.value } } };
    }
    """
  end

  defp expect_src do
    """
    function muro_repr_expect(value, path, literal) {
      if (muro_repr_lit_eq(value, literal)) return { ok: true };
      return { error: { path, reason: { k: "expected", literal: muro_repr_show(literal), value } } };
    }
    """
  end

  defp atom_name_src do
    """
    function muro_repr_atom_name(value) {
      if (value === null) return "nil";
      if (value === true) return "true";
      if (value === false) return "false";
      if (muro_repr_is_atom(value)) return value.atom;
      return "";
    }
    """
  end

  defp wire_rank_src do
    """
    function muro_repr_wire_rank(value) {
      if (typeof value === "number" || typeof value === "bigint") return 0;
      if (typeof value === "boolean" || value === null || muro_repr_is_atom(value)) return 1;
      if (Array.isArray(value)) return 2;
      if (muro_repr_is_map(value)) return 3;
      if (typeof value === "string") return 4;
      return 5;
    }
    """
  end

  # Code points, matching Elixir's byte order for every valid Unicode string.
  defp str_cmp_src do
    """
    function muro_repr_str_cmp(a, b) {
      if (a === b) return 0;
      let i = 0;
      let j = 0;
      while (i < a.length && j < b.length) {
        const ca = a.codePointAt(i);
        const cb = b.codePointAt(j);
        if (ca !== cb) return ca < cb ? -1 : 1;
        i += ca > 0xFFFF ? 2 : 1;
        j += cb > 0xFFFF ? 2 : 1;
      }
      if (i === a.length && j === b.length) return 0;
      return i === a.length ? -1 : 1;
    }
    """
  end

  defp wire_cmp_src do
    """
    function muro_repr_wire_cmp(a, b) {
      const ra = muro_repr_wire_rank(a);
      const rb = muro_repr_wire_rank(b);
      if (ra !== rb) return ra < rb ? -1 : 1;
      if (ra === 0) {
        if (!muro_repr_is_int(a) || !muro_repr_is_int(b)) return Object.is(a, b) ? 0 : (String(a) < String(b) ? -1 : 1);
        const da = typeof a === "bigint" ? a : BigInt(a);
        const db = typeof b === "bigint" ? b : BigInt(b);
        return da < db ? -1 : da > db ? 1 : 0;
      }
      if (ra === 1) {
        const na = muro_repr_atom_name(a);
        const nb = muro_repr_atom_name(b);
        return muro_repr_str_cmp(na, nb);
      }
      if (ra === 2) return muro_repr_array_cmp(a, b);
      if (ra === 3) return muro_repr_map_cmp(a, b);
      if (ra === 4) return muro_repr_str_cmp(a, b);
      return 0;
    }
    """
  end

  defp array_cmp_src do
    """
    function muro_repr_array_cmp(a, b) {
      const n = Math.min(a.length, b.length);
      for (let i = 0; i < n; i++) {
        const c = muro_repr_wire_cmp(a[i], b[i]);
        if (c !== 0) return c;
      }
      return a.length === b.length ? 0 : a.length < b.length ? -1 : 1;
    }
    """
  end

  defp map_cmp_src do
    """
    function muro_repr_map_cmp(a, b) {
      const ae = muro_repr_entries(a).sort((x, y) => muro_repr_wire_cmp(x[0], y[0]));
      const be = muro_repr_entries(b).sort((x, y) => muro_repr_wire_cmp(x[0], y[0]));
      if (ae.length !== be.length) return ae.length < be.length ? -1 : 1;
      for (let i = 0; i < ae.length; i++) {
        const ck = muro_repr_wire_cmp(ae[i][0], be[i][0]);
        if (ck !== 0) return ck;
        const cv = muro_repr_wire_cmp(ae[i][1], be[i][1]);
        if (cv !== 0) return cv;
      }
      return 0;
    }
    """
  end

  defp entries_src do
    """
    function muro_repr_entries(value) {
      if (value instanceof Map) return Array.from(value.entries());
      const out = [];
      for (const k of Object.keys(value)) out.push([k, value[k]]);
      return out;
    }
    """
  end

  defp no_extra_src do
    """
    function muro_repr_no_extra(value, path, keys) {
      const extra = [];
      for (const key of muro_repr_keys(value)) if (!muro_repr_keys_have(keys, key)) extra.push(key);
      extra.sort(muro_repr_wire_cmp);
      if (extra.length === 0) return { ok: true };
      return { error: { path, reason: { k: "unexpected_key", key: muro_repr_show(extra[0]) } } };
    }
    """
  end

  defp ambiguous_src do
    """
    function muro_repr_ambiguous(value, path, keys) {
      const host = muro_repr_keys(value);
      const atoms = new Map();
      for (const key of host) if (muro_repr_is_atom(key)) atoms.set(key.atom, key);
      for (const key of keys) {
        if (typeof key === "string") {
          const atom = atoms.get(key);
          if (atom !== undefined && !muro_repr_keys_have(keys, atom)) return { error: { path, reason: { k: "ambiguous_key", key: muro_repr_show(atom) } } };
        } else if (muro_repr_is_atom(key)) {
          const name = key.atom;
          if (muro_repr_keys_have(host, name) && !muro_repr_keys_have(keys, name)) return { error: { path, reason: { k: "ambiguous_key", key: name } } };
        }
      }
      return { ok: true };
    }
    """
  end

  defp decode_nat_src do
    """
    function muro_repr_decode_nat(value, path, table) {
      if (!muro_repr_is_int(value)) return { error: { path, reason: { k: "not_integer", value } } };
      const n = typeof value === "bigint" ? value : BigInt(value);
      if (n < 0n) return { error: { path, reason: { k: "negative_integer", value } } };
      if (n > BigInt(muro_repr_nat_max)) return { error: { path, reason: { k: "nat_too_large", value } } };
      return { ok: { value: n, table } };
    }
    """
  end

  defp encode_nat_src do
    """
    function muro_repr_encode_nat(value) {
      if (typeof value !== "bigint" || value < 0n) return { error: { path: [], reason: { k: "bad_value", value } } };
      if (value <= BigInt(Number.MAX_SAFE_INTEGER)) return { ok: Number(value) };
      return { ok: value };
    }
    """
  end

  defp decode_bool_src do
    """
    function muro_repr_decode_bool(value, path, table) {
      if (value === true) return { ok: { value: { tag: "true", fields: [] }, table } };
      if (value === false) return { ok: { value: { tag: "false", fields: [] }, table } };
      return { error: { path, reason: { k: "not_boolean", value } } };
    }
    """
  end

  defp encode_bool_src do
    """
    function muro_repr_encode_bool(value) {
      if (muro_repr_is_ctor(value, "true", 0)) return { ok: true };
      if (muro_repr_is_ctor(value, "false", 0)) return { ok: false };
      return { error: { path: [], reason: { k: "bad_value", value } } };
    }
    """
  end

  defp optional_src do
    """
    function muro_repr_decode_optional(value, path, table, key, fun, nothing, just, mode) {
      const got = muro_repr_lookup(value, key);
      if (!got.found) return { ok: { value: { tag: nothing, fields: [] }, table } };
      if (got.value === null && mode === "nothing") return { ok: { value: { tag: nothing, fields: [] }, table } };
      if (got.value === null && mode === "error") return { error: { path: muro_repr_path_key(path, key), reason: { k: "nil_not_allowed", value: null } } };
      const step = fun(got.value, muro_repr_path_key(path, key), table);
      if (step.error) return step;
      return { ok: { value: { tag: just, fields: [step.ok.value] }, table: step.ok.table } };
    }
    """
  end

  defp put_optional_src do
    """
    function muro_repr_put_optional(entries, key, nothing, just, value, fun) {
      if (muro_repr_is_ctor(value, nothing, 0)) return { ok: entries };
      if (!muro_repr_is_ctor(value, just, 1)) return { error: { path: [], reason: { k: "bad_value", value } } };
      const step = fun(value.fields[0]);
      if (step.error) return step;
      entries.push([key, step.ok]);
      return { ok: entries };
    }
    """
  end

  defp nullable_dec_src do
    """
    function muro_repr_decode_nullable(value, path, table, nothing, just, fun) {
      if (value === null) return { ok: { value: { tag: nothing, fields: [] }, table } };
      const step = fun(value, path, table);
      if (step.error) return step;
      return { ok: { value: { tag: just, fields: [step.ok.value] }, table: step.ok.table } };
    }
    """
  end

  defp nullable_enc_src do
    """
    function muro_repr_encode_nullable(nothing, just, value, fun) {
      if (muro_repr_is_ctor(value, nothing, 0)) return { ok: null };
      if (!muro_repr_is_ctor(value, just, 1)) return { error: { path: [], reason: { k: "bad_value", value } } };
      return fun(value.fields[0]);
    }
    """
  end

  defp list_dec_src do
    """
    function muro_repr_list_decode(value, path, table, fun, nilCtor, cons) {
      if (!Array.isArray(value)) return { error: { path, reason: { k: "not_list", value } } };
      const acc = [];
      for (let i = 0; i < value.length; i++) {
        const step = fun(value[i], path.concat([i]), table);
        if (step.error) return step;
        acc.push(step.ok.value);
        table = step.ok.table;
      }
      let packed = { tag: nilCtor, fields: [] };
      for (let i = acc.length - 1; i >= 0; i--) packed = { tag: cons, fields: [acc[i], packed] };
      return { ok: { value: packed, table } };
    }
    """
  end

  defp list_enc_src do
    """
    function muro_repr_list_encode(value, nilCtor, cons, fun) {
      const out = [];
      let cur = value;
      while (true) {
        if (muro_repr_is_ctor(cur, nilCtor, 0)) return { ok: out };
        if (!muro_repr_is_ctor(cur, cons, 2)) return { error: { path: [], reason: { k: "bad_value", value } } };
        const step = fun(cur.fields[0]);
        if (step.error) return step;
        out.push(step.ok);
        cur = cur.fields[1];
      }
    }
    """
  end

  defp string_ok_src do
    """
    function muro_repr_string_ok(value) {
      if (typeof value !== "string") return false;
      if (typeof value.isWellFormed === "function") return value.isWellFormed();
      for (let i = 0; i < value.length; i++) {
        const c = value.charCodeAt(i);
        if (c < 0xD800 || c > 0xDFFF) continue;
        if (c <= 0xDBFF && i + 1 < value.length) {
          const n = value.charCodeAt(i + 1);
          if (n >= 0xDC00 && n <= 0xDFFF) { i += 1; continue; }
        }
        return false;
      }
      return true;
    }
    """
  end

  defp interned_dec_src do
    """
    function muro_repr_decode_interned(value, path, table, kind, reserved) {
      if (!muro_repr_string_ok(value) || reserved.indexOf(value) !== -1) return { error: { path, reason: { k: "not_string", value } } };
      return muro_repr_intern_index(value, path, table, kind);
    }
    """
  end

  defp intern_index_src do
    """
    function muro_repr_intern_index(name, path, table, kind) {
      const by_name = table.by_name;
      if (Object.prototype.hasOwnProperty.call(by_name, name)) return { ok: { value: muro_repr_name_term(by_name[name], kind), table } };
      let next = table;
      let mark = muro_repr_owned.get(table);
      if (mark === undefined || mark.borrow !== muro_repr_borrow) {
        next = muro_repr_table_copy(table);
        mark = muro_repr_owned.get(next);
      }
      const i = mark.size;
      if (i > muro_repr_nat_max) return { error: { path, reason: { k: "too_many_names", max: muro_repr_nat_max } } };
      next.by_name[name] = i;
      next.by_index[String(i)] = name;
      mark.size = i + 1;
      return { ok: { value: muro_repr_name_term(i, kind), table: next } };
    }
    """
  end

  defp name_term_src(kinds) do
    nat? = MapSet.member?(kinds, :nat)
    bin? = MapSet.member?(kinds, :bin)

    body =
      cond do
        nat? and bin? ->
          "if (kind === \"nat\") return BigInt(i);\n  return muro_repr_bin_from(i, kind);"

        nat? ->
          "return BigInt(i);"

        true ->
          "return muro_repr_bin_from(i, kind);"
      end

    """
    function muro_repr_name_term(i, kind) {
      #{body}
    }
    """
  end

  defp name_index_src(kinds) do
    nat? = MapSet.member?(kinds, :nat)
    bin? = MapSet.member?(kinds, :bin)

    nat_body = """
    if (typeof term !== "bigint" || term < 0n || term > BigInt(Number.MAX_SAFE_INTEGER)) return { error: { path: [], reason: { k: "bad_value", value: term } } };
    return { ok: Number(term) };
    """

    body =
      cond do
        nat? and bin? ->
          "if (kind === \"nat\") {\n    #{String.trim(nat_body)}\n  }\n  return muro_repr_bin_index(term, kind);"

        nat? ->
          String.trim(nat_body)

        true ->
          "return muro_repr_bin_index(term, kind);"
      end

    """
    function muro_repr_name_index(term, kind) {
      #{body}
    }
    """
  end

  defp interned_enc_src do
    """
    function muro_repr_encode_interned(term, table, kind, reserved, fun) {
      const idx = muro_repr_name_index(term, kind);
      if (idx.error) return idx;
      const key = String(idx.ok);
      if (!Object.prototype.hasOwnProperty.call(table.by_index, key)) {
        const message = fun + ": no name for index " + String(idx.ok);
        return { error: { path: [], reason: { k: "no_name", index: idx.ok, message } } };
      }
      const name = table.by_index[key];
      if (reserved.indexOf(name) !== -1) {
        const message = fun + ": name " + JSON.stringify(name) + " is reserved by a sibling constructor";
        return { error: { path: [], reason: { k: "reserved_name", name, message } } };
      }
      return { ok: name };
    }
    """
  end

  defp bin_from_src do
    """
    function muro_repr_bin_from(i, kind) {
      if (i === 0) return { tag: kind.z, fields: [] };
      const digits = [];
      let n = i;
      while (n > 0) {
        if (n % 2 === 1) { digits.push(kind.d1); n = (n - 1) / 2; }
        else { digits.push(kind.d2); n = (n - 2) / 2; }
      }
      let acc = { tag: kind.z, fields: [] };
      for (let k = digits.length - 1; k >= 0; k--) acc = { tag: digits[k], fields: [acc] };
      return acc;
    }
    """
  end

  defp bin_index_src do
    """
    function muro_repr_bin_index(term, kind) {
      const digits = [];
      let cur = term;
      while (true) {
        if (muro_repr_is_ctor(cur, kind.z, 0)) break;
        if (muro_repr_is_ctor(cur, kind.d1, 1)) { digits.push(1); cur = cur.fields[0]; continue; }
        if (muro_repr_is_ctor(cur, kind.d2, 1)) { digits.push(2); cur = cur.fields[0]; continue; }
        return { error: { path: [], reason: { k: "bad_value", value: term } } };
      }
      digits.reverse();
      let acc = 0;
      for (const d of digits) acc = acc * 2 + d;
      return { ok: acc };
    }
    """
  end

  defp term_eq_src do
    """
    function muro_repr_term_eq(a, b) {
      if (typeof a === "bigint" && typeof b === "bigint") return a === b;
      if (a === null || b === null) return a === b;
      if (typeof a !== "object" || typeof b !== "object") return Object.is(a, b);
      if (Array.isArray(a) || Array.isArray(b)) {
        if (!Array.isArray(a) || !Array.isArray(b) || a.length !== b.length) return false;
        for (let i = 0; i < a.length; i++) if (!muro_repr_term_eq(a[i], b[i])) return false;
        return true;
      }
      if (muro_repr_is_data(a) && muro_repr_is_data(b)) {
        if (a.tag !== b.tag || a.fields.length !== b.fields.length) return false;
        for (let i = 0; i < a.fields.length; i++) if (!muro_repr_term_eq(a.fields[i], b.fields[i])) return false;
        return true;
      }
      return false;
    }
    """
  end

  # A key for `muro_repr_term_eq`. Bigints and `{tag, fields}` terms share a
  # key when they are structurally equal, including two different objects.
  defp term_key_src do
    """
    let muro_repr_term_seq = 0;
    function muro_repr_term_key(term) {
      if (typeof term === "bigint") return "i" + term.toString() + ";";
      if (term === null) return "n;";
      if (typeof term === "boolean") return term ? "t;" : "f;";
      if (typeof term === "string") return "s" + term.length + ":" + term + ";";
      if (typeof term === "number") return "u" + (Object.is(term, -0) ? "-0" : String(term)) + ";";
      if (typeof term === "undefined") return "v;";
      if (typeof term !== "object") return "x" + typeof term + ";";
      if (Array.isArray(term)) {
        let s = "a" + term.length + ":";
        for (let i = 0; i < term.length; i++) s += muro_repr_term_key(term[i]);
        return s + ";";
      }
      if (muro_repr_is_data(term)) {
        let s = "d" + term.tag.length + ":" + term.tag + ":" + term.fields.length + ":";
        for (let i = 0; i < term.fields.length; i++) s += muro_repr_term_key(term.fields[i]);
        return s + ";";
      }
      return "o" + String(++muro_repr_term_seq) + ";";
    }
    """
  end

  defp map_put_src do
    """
    function muro_repr_map_put(map, key, value, fun) {
      for (const k of map.keys()) {
        if (muro_repr_key_eq(k, key)) {
          const shown = muro_repr_is_atom(key) ? ":" + key.atom : muro_repr_inspect(key);
          const message = fun + ": duplicate map key " + shown;
          return { error: { path: [], reason: { k: "duplicate_key", key: muro_repr_show(key), message } } };
        }
      }
      map.set(key, value);
      return { ok: map };
    }
    """
  end

  defp finish_map_src do
    """
    function muro_repr_finish_map(map) {
      let strings = true;
      for (const k of map.keys()) if (typeof k !== "string") strings = false;
      if (!strings) return { ok: map };
      const o = Object.create(null);
      for (const [k, v] of map) o[k] = v;
      return { ok: o };
    }
    """
  end

  defp finish_entries_src do
    """
    function muro_repr_finish_entries(entries) {
      const map = new Map();
      for (const [k, v] of entries) map.set(k, v);
      return muro_repr_finish_map(map);
    }
    """
  end

  defp map_of_dec_src do
    """
    function muro_repr_map_of_decode(value, path, table, keyFun, valFun, elemFun, nilCtor, cons) {
      if (!muro_repr_is_map(value)) return { error: { path, reason: { k: "not_map", value } } };
      const pairs = muro_repr_entries(value);
      pairs.sort((a, b) => muro_repr_wire_cmp(a[0], b[0]));
      const acc = [];
      const seen = new Map();
      for (let i = 0; i < pairs.length; i++) {
        const wk = pairs[i][0];
        const wv = pairs[i][1];
        const ks = keyFun(wk, path.concat([{ k: "key", key: muro_repr_show(wk) }]), table);
        if (ks.error) return ks;
        const mk = ks.ok.value;
        table = ks.ok.table;
        const id = muro_repr_term_key(mk);
        if (seen.has(id)) {
          const prevWk = seen.get(id);
          const ordered = muro_repr_wire_cmp(prevWk, wk) <= 0 ? [prevWk, wk] : [wk, prevWk];
          return { error: { path, reason: { k: "keys_collide", a: muro_repr_show(ordered[0]), b: muro_repr_show(ordered[1]) } } };
        }
        const vs = valFun(wv, path.concat([muro_repr_show(wk)]), table);
        if (vs.error) return vs;
        table = vs.ok.table;
        seen.set(id, wk);
        acc.push(elemFun(mk, vs.ok.value));
      }
      let packed = { tag: nilCtor, fields: [] };
      for (let i = acc.length - 1; i >= 0; i--) packed = { tag: cons, fields: [acc[i], packed] };
      return { ok: { value: packed, table } };
    }
    """
  end

  defp map_of_enc_src do
    """
    function muro_repr_map_of_encode(value, split, nilCtor, cons, keyFun, valFun, fun) {
      const acc = new Map();
      let cur = value;
      while (true) {
        if (muro_repr_is_ctor(cur, nilCtor, 0)) return muro_repr_finish_map(acc);
        if (!muro_repr_is_ctor(cur, cons, 2)) return { error: { path: [], reason: { k: "bad_value", value: cur } } };
        const parts = split(cur.fields[0]);
        if (parts.error) return parts;
        const ks = keyFun(parts.k);
        if (ks.error) return ks;
        const vs = valFun(parts.v);
        if (vs.error) return vs;
        const put = muro_repr_map_put(acc, ks.ok, vs.ok, fun);
        if (put.error) return put;
        cur = cur.fields[1];
      }
    }
    """
  end

  defp path_eq_src do
    """
    function muro_repr_path_eq(a, b) {
      if (!Array.isArray(a) || !Array.isArray(b) || a.length !== b.length) return false;
      for (let i = 0; i < a.length; i++) if (!muro_repr_seg_eq(a[i], b[i])) return false;
      return true;
    }
    """
  end

  defp seg_eq_src do
    """
    function muro_repr_seg_eq(a, b) {
      if (typeof a === "number" && typeof b === "number") return Object.is(a, b);
      if (typeof a === "string" && typeof b === "string") return a === b;
      if (typeof a === "bigint" && typeof b === "bigint") return a === b;
      if (a === null || b === null || typeof a !== "object" || typeof b !== "object") return Object.is(a, b);
      if (a.k === "key" && b.k === "key") return muro_repr_seg_eq(a.key, b.key);
      if (typeof a.atom === "string" && typeof b.atom === "string" && Object.keys(a).length === 1 && Object.keys(b).length === 1) return a.atom === b.atom;
      return false;
    }
    """
  end

  defp else_src(keep_nat) do
    nat =
      if keep_nat do
        "if (reason && reason.k === \"nat_too_large\") return step;"
      else
        ""
      end

    """
    function muro_repr_else(step, at, incoming, fallback) {
      if (step.ok) return step;
      const reason = step.error && step.error.reason;
      if (reason && reason.k === "ambiguous_key") return step;
      #{nat}
      if (muro_repr_path_eq(step.error.path, at)) return { ok: { value: fallback, table: incoming } };
      return step;
    }
    """
  end

  defp floor_div_src do
    """
    function muro_repr_floor_div(a, b) {
      let q = a / b;
      if (a < 0n && a % b !== 0n) q -= 1n;
      return q;
    }
    """
  end

  defp days_from_civil_src do
    """
    function muro_repr_days_from_civil(y, m, d) {
      let yy = y;
      if (m <= 2n) yy -= 1n;
      const era = muro_repr_floor_div(yy, 400n);
      const yoe = yy - era * 400n;
      const mp = m + (m > 2n ? -3n : 9n);
      const doy = muro_repr_floor_div(153n * mp + 2n, 5n) + d - 1n;
      const doe = yoe * 365n + muro_repr_floor_div(yoe, 4n) - muro_repr_floor_div(yoe, 100n) + doy;
      return era * 146097n + doe - 719468n;
    }
    """
  end

  defp civil_from_days_src do
    """
    function muro_repr_civil_from_days(days) {
      const z = days + 719468n;
      const era = muro_repr_floor_div(z, 146097n);
      const doe = z - era * 146097n;
      const yoe = muro_repr_floor_div(doe - muro_repr_floor_div(doe, 1460n) + muro_repr_floor_div(doe, 36524n) - muro_repr_floor_div(doe, 146096n), 365n);
      let y = yoe + era * 400n;
      const doy = doe - (365n * yoe + muro_repr_floor_div(yoe, 4n) - muro_repr_floor_div(yoe, 100n));
      const mp = muro_repr_floor_div(5n * doy + 2n, 153n);
      const d = doy - muro_repr_floor_div(153n * mp + 2n, 5n) + 1n;
      let m = mp + (mp < 10n ? 3n : -9n);
      if (m <= 2n) y += 1n;
      return [y, m, d];
    }
    """
  end

  defp civil_seconds_src do
    """
    function muro_repr_civil_seconds(y, m, d, h, mi, s) {
      const days = muro_repr_days_from_civil(BigInt(y), BigInt(m), BigInt(d));
      return days * 86400n + BigInt(h) * 3600n + BigInt(mi) * 60n + BigInt(s);
    }
    """
  end

  defp timestamp_max_src do
    """
    function muro_repr_timestamp_max() {
      return muro_repr_civil_seconds(9999, 12, 31, 23, 59, 59);
    }
    """
  end

  defp valid_date_src do
    """
    function muro_repr_valid_date(y, m, d) {
      if (m < 1 || m > 12 || d < 1) return false;
      const leap = (y % 4 === 0 && y % 100 !== 0) || y % 400 === 0;
      const md = [0, 31, leap ? 29 : 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
      return d <= md[m];
    }
    """
  end

  defp offset_src do
    """
    function muro_repr_offset(text) {
      if (text === "Z" || text === "z") return 0n;
      const m = /^([+-])(\\d{2}):(\\d{2})$/.exec(text);
      if (!m) return null;
      const h = Number(m[2]);
      const mi = Number(m[3]);
      if (h > 23 || mi > 59) return null;
      const secs = BigInt(h * 3600 + mi * 60);
      return m[1] === "+" ? secs : -secs;
    }
    """
  end

  defp parse_timestamp_src do
    """
    function muro_repr_parse_timestamp(text) {
      const m = /^(\\d{4})-(\\d{2})-(\\d{2})T(\\d{2}):(\\d{2}):(\\d{2})(\\.\\d+)?(Z|z|[+-]\\d{2}:\\d{2})$/.exec(text);
      if (!m) return null;
      const frac = m[7];
      if (frac !== undefined && !/^\\.0+$/.test(frac)) return null;
      const y = Number(m[1]);
      const mo = Number(m[2]);
      const d = Number(m[3]);
      const h = Number(m[4]);
      const mi = Number(m[5]);
      const s = Number(m[6]);
      if (h > 23 || mi > 59 || s > 59) return null;
      if (!muro_repr_valid_date(y, mo, d)) return null;
      const off = muro_repr_offset(m[8]);
      if (off === null) return null;
      const utc = muro_repr_civil_seconds(y, mo, d, h, mi, s) - off;
      if (utc < 0n || utc > muro_repr_timestamp_max()) return null;
      return utc;
    }
    """
  end

  defp format_timestamp_src do
    """
    function muro_repr_format_timestamp(utc) {
      const days = utc / 86400n;
      let rem = utc % 86400n;
      const h = rem / 3600n;
      rem = rem % 3600n;
      const mi = rem / 60n;
      const s = rem % 60n;
      const ymd = muro_repr_civil_from_days(days);
      const p = (n) => n.toString().padStart(2, "0");
      return ymd[0].toString().padStart(4, "0") + "-" + p(ymd[1]) + "-" + p(ymd[2]) + "T" + p(h) + ":" + p(mi) + ":" + p(s) + "Z";
    }
    """
  end

  defp decode_timestamp_src do
    """
    function muro_repr_decode_timestamp(value, path, table) {
      if (typeof value !== "string") return { error: { path, reason: { k: "not_timestamp", value } } };
      const n = muro_repr_parse_timestamp(value);
      if (n === null) return { error: { path, reason: { k: "not_timestamp", value } } };
      return { ok: { value: n, table } };
    }
    """
  end

  defp encode_timestamp_src do
    """
    function muro_repr_encode_timestamp(value) {
      if (typeof value !== "bigint" || value < 0n || value > muro_repr_timestamp_max()) {
        return { error: { path: [], reason: { k: "bad_value", value } } };
      }
      return { ok: muro_repr_format_timestamp(value) };
    }
    """
  end

  defp decode_minutes_src do
    """
    function muro_repr_decode_timestamp_minutes(value, path, table) {
      if (typeof value !== "string") return { error: { path, reason: { k: "not_timestamp", value } } };
      const n = muro_repr_parse_timestamp(value);
      if (n === null || n % 60n !== 0n) return { error: { path, reason: { k: "not_timestamp", value } } };
      return { ok: { value: n / 60n, table } };
    }
    """
  end

  defp encode_minutes_src do
    """
    function muro_repr_encode_timestamp_minutes(value) {
      if (typeof value !== "bigint" || value < 0n) {
        return { error: { path: [], reason: { k: "bad_value", value } } };
      }
      return muro_repr_encode_timestamp(value * 60n);
    }
    """
  end

  defp decode_integer_string_src do
    """
    function muro_repr_decode_integer_string(value, path, table) {
      if (typeof value !== "string" || !/^[0-9]+$/.test(value)) {
        return { error: { path, reason: { k: "not_integer_string", value } } };
      }
      const n = BigInt(value);
      if (n > BigInt(muro_repr_nat_max)) return { error: { path, reason: { k: "nat_too_large", value } } };
      return { ok: { value: n, table } };
    }
    """
  end

  defp encode_integer_string_src do
    """
    function muro_repr_encode_integer_string(value) {
      if (typeof value !== "bigint" || value < 0n) {
        return { error: { path: [], reason: { k: "bad_value", value } } };
      }
      return { ok: value.toString() };
    }
    """
  end

  defp decode_str_src do
    """
    function muro_repr_decode_str(value, path, table) {
      if (!muro_repr_string_ok(value)) return { error: { path, reason: { k: "not_string", value } } };
      return { ok: { value, table } };
    }
    """
  end

  defp encode_str_src do
    """
    function muro_repr_encode_str(value) {
      if (!muro_repr_string_ok(value)) return { error: { path: [], reason: { k: "bad_value", value } } };
      return { ok: value };
    }
    """
  end

  defp le_src do
    """
    function muro_repr_le(path, ctor, index, a, b, name) {
      const aa = typeof a === "bigint" ? a : BigInt(a);
      const bb = typeof b === "bigint" ? b : BigInt(b);
      if (aa <= bb) return null;
      return { error: { path, reason: { k: "constraint", ctor, field: index, name } } };
    }
    """
  end

  defp constraint_src do
    """
    function muro_repr_constraint(path, ctor, index, name, res) {
      if (res && res.ok) return null;
      return { error: { path, reason: { k: "constraint", ctor, field: index, name } } };
    }
    """
  end

  defp check_le_src do
    """
    function muro_repr_check_le(a, b) {
      const aa = typeof a === "bigint" ? a : BigInt(a);
      const bb = typeof b === "bigint" ? b : BigInt(b);
      return aa <= bb ? { ok: true, value: null } : null;
    }
    """
  end

  defp str_len_src do
    """
    function muro_repr_str_len(s) {
      return BigInt(Array.from(s).length);
    }
    """
  end
end
