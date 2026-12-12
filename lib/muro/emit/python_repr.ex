defmodule Muro.Emit.Python.Repr do
  @moduledoc false

  # Python encode and decode for a `repr`. The plan is `Muro.Repr.plans/2`.
  # Decode returns `{"ok": {"value": ..., "table": ...}}` or
  # `{"error": {"path": ..., "reason": ...}}`. Encode returns `{"ok": wire}`
  # or `{"error": {"path": ..., "reason": ...}}`. The book value is the pytest
  # shape: a nullary constructor is its name, a constructor with fields is a
  # tuple with the name first. The host wire is a dict, a list, or a scalar.
  # `muro_repr_table_new` and `muro_repr_table_names` raise on a bad argument.
  #
  # `render/4` is not re-entrant on one process: it keeps the alias map in
  # the process dictionary while it builds the text. Helper names are
  # claimed before binders, and a book that took one gets the next suffix.

  alias Muro.Emit
  alias Muro.Emit.Name
  alias Muro.Repr

  @nat_max 1_000_000
  @json_alias "_muro_json"
  # Bound in the runtime, before any `def`, and only when a number plan is used.
  @float_alias "_muro_float"

  # Keys `helpers/1` reads while the real alias map is not installed yet.
  @scan_aliases %{
    "type" => "type",
    "hash" => "hash",
    "RuntimeError" => "RuntimeError",
    "list" => "list",
    "str" => "str",
    "json" => "json",
    "len" => "len",
    "dict" => "dict",
    "bool" => "bool",
    "int" => "int",
    "float" => "float",
    "object" => "object",
    "isinstance" => "isinstance",
    "bytes" => "bytes",
    "tuple" => "tuple"
  }

  @doc false
  def claim_names(book, taken) when is_list(book) and is_struct(taken, MapSet) do
    case Repr.plans(book, Emit.elixir_names(book)) do
      {:ok, plans} when plans != [] ->
        case unsupported(plans) do
          nil -> claim_codec_names(plans, taken)
          _ -> {%{}, taken}
        end

      _ ->
        {%{}, taken}
    end
  end

  @doc false
  def render(book, taken, aliases, renames \\ %{})

  def render(book, taken, aliases, renames)
      when is_list(book) and is_struct(taken, MapSet) and is_map(aliases) and is_map(renames) do
    case Repr.plans(book, Emit.elixir_names(book)) do
      {:ok, []} ->
        {:ok, ""}

      {:ok, plans} ->
        case unsupported(plans) do
          {name, form} -> {:error, "c:unsupported in #{name} (#{form})"}
          nil -> build(plans, taken, aliases, renames)
        end

      {:error, msg} ->
        {:error, msg}
    end
  end

  defp claim_codec_names(plans, taken) do
    names =
      [@json_alias | helper_idents() ++ plan_idents(plans)] ++
        number_claim(plans) ++ shape_claim(plans)

    Enum.reduce(Enum.uniq(names), {%{}, taken}, fn name, {map, used} ->
      {chosen, used} = Name.claim(name, used)
      {Map.put(map, name, chosen), used}
    end)
  end

  # Claimed with the codec helpers so `runtime_text/1` can bind the alias
  # before any run. `finish_names/3` only rewrites the codec text.
  defp number_claim(plans) do
    if number_plans?(plans), do: [@float_alias | number_helper_idents()], else: []
  end

  # Claimed before run binders. `finish_names/3` rewrites the codec text.
  defp shape_claim(plans) do
    Process.put(:py_repr_alias, @scan_aliases)

    try do
      text = shape_helpers(shape_feats(plans))
      if text == "", do: [], else: scan_repr_idents(text)
    after
      Process.delete(:py_repr_alias)
    end
  end

  defp plan_idents(plans) do
    Enum.flat_map(plans, fn {d, _} ->
      fun = Repr.snake_ident(d.name)
      ["muro_repr_dec_" <> fun, "muro_repr_enc_" <> fun]
    end)
  end

  defp helper_idents do
    Process.put(:py_repr_alias, @scan_aliases)

    try do
      scan_repr_idents(helpers(true)) ++ scan_repr_idents(helpers(false))
    after
      Process.delete(:py_repr_alias)
    end
  end

  defp build(plans, taken, aliases, renames) do
    {json, taken} =
      case Map.fetch(renames, @json_alias) do
        {:ok, name} -> {name, taken}
        :error -> Name.claim(@json_alias, taken)
      end

    aliases = Map.put(aliases, "json", json)

    aliases =
      case Map.fetch(renames, @float_alias) do
        {:ok, name} -> Map.put(aliases, "float", name)
        :error -> aliases
      end

    Process.put(:py_repr_alias, aliases)

    try do
      by_fun = Map.new(plans, fn {d, codec} -> {Repr.snake_ident(d.name), codec} end)
      feats = shape_feats(plans)
      funs = Enum.map_join(plans, "\n\n", &render_pair(&1, by_fun, feats))
      keep = num_fallback?(plans)
      nums = if number_plans?(plans), do: number_helpers(), else: ""
      extra = shape_helpers(feats)

      source =
        ["import json as #{json}", helpers(keep), nums, extra, funs]
        |> Enum.reject(&(&1 == ""))
        |> Enum.join("\n\n")

      {source, taken} = finish_names(source, renames, taken)

      case collide(source, taken, plans) do
        :ok -> {:ok, source}
        {:error, _} = err -> err
      end
    catch
      {:py_repr, form} ->
        {:error, "c:unsupported in #{Process.get(:py_repr_decl)} (#{form})"}
    after
      Process.delete(:py_repr_alias)
      Process.delete(:py_repr_decl)
      Process.delete(:py_repr_enc)
    end
  end

  defp render_pair({d, codec}, plans, feats) do
    Process.put(:py_repr_decl, d.name)
    fun = Repr.snake_ident(d.name)
    dec = "decode_" <> fun
    enc = "encode_" <> fun
    Process.put(:py_repr_enc, enc)

    borrow =
      if MapSet.member?(feats, :interned) do
        "muro_repr_borrow_begin()\n    "
      else
        ""
      end

    """
    def #{dec}(value, table=muro_repr_missing):
        if table is muro_repr_missing:
            table = muro_repr_table_new()
        checked = muro_repr_table_check(table, #{py_str(dec)})
        if "error" in checked:
            return checked
        #{borrow}return muro_repr_dec_#{fun}(value, [], checked["ok"])

    def muro_repr_dec_#{fun}(value, path, table):
    #{ind(dec_stmts(codec, plans))}

    def #{enc}(value, table=None):
        checked = muro_repr_table_check(table, #{py_str(enc)})
        if "error" in checked:
            return checked
        return muro_repr_enc_#{fun}(value, checked["ok"])

    def muro_repr_enc_#{fun}(value, table):
    #{ind(enc_stmts(codec, plans))}
    """
    |> String.trim()
  end

  defp dec_stmts({:const, lit, ctor}, _plans), do: const_dec(lit, ctor)
  defp dec_stmts({:tuple, ctor, comps}, plans), do: tuple_dec(ctor, comps, plans)
  defp dec_stmts({:map, open?, ctor, entries}, plans), do: map_dec(open?, ctor, entries, plans)
  defp dec_stmts({:choice, arms}, plans), do: choice_dec(arms, plans)

  defp dec_stmts({:wrap, ctor, inner}, plans),
    do:
      "return muro_repr_wrap_dec(#{dec_expr(inner, "value", "path", "table", plans)}, #{tag_lit(ctor)})"

  defp dec_stmts({:unwrap, ctor, inner}, plans),
    do:
      "return muro_repr_wrap_dec(#{dec_expr(inner, "value", "path", "table", plans)}, #{tag_lit(ctor)})"

  defp dec_stmts(codec, plans),
    do: "return " <> dec_expr(codec, "value", "path", "table", plans)

  defp const_dec(lit, ctor) do
    """
    if #{lit_guard(lit)}:
        return {"ok": {"value": #{data(ctor, [])}, "table": table}}
    return {"error": {"path": path, "reason": {"k": "expected", "literal": #{lit_shown(lit)}, "value": value}}}
    """
    |> String.trim()
  end

  defp tuple_dec(ctor, comps, plans) do
    n = length(comps)

    {lines, _} =
      Enum.reduce(Enum.with_index(comps), {[], 0}, fn
        {{:tag, lit}, idx}, {lines, fi} ->
          line = """
          step = muro_repr_expect(value[#{idx}], path + [#{idx}], #{lit_host(lit)})
          if "error" in step:
              return step
          """

          {[String.trim(line) | lines], fi}

        {{:field, codec}, idx}, {lines, fi} ->
          line = """
          step = #{dec_expr(codec, "value[#{idx}]", "path + [#{idx}]", "table", plans)}
          if "error" in step:
              return step
          f#{fi} = step["ok"]["value"]
          table = step["ok"]["table"]
          """

          {[String.trim(line) | lines], fi + 1}
      end)

    """
    if #{ty()}(value) is not #{al("list")}:
        return {"error": {"path": path, "reason": {"k": "not_tuple", "value": value}}}
    if #{al("len")}(value) != #{n}:
        return {"error": {"path": path, "reason": {"k": "wrong_tuple_size", "size": #{n}, "value": value}}}
    #{lines |> Enum.reverse() |> Enum.join("\n")}
    return {"ok": {"value": #{data(ctor, field_refs(comps))}, "table": table}}
    """
    |> String.trim()
  end

  defp map_dec(open?, ctor, entries, plans) do
    keys = Enum.map(entries, &entry_key/1)

    {lines, _} =
      Enum.reduce(entries, {[], 0}, fn
        {:tag, key, lit}, {lines, fi} ->
          line = """
          step = muro_repr_tag(value, path, #{key_expr(key)}, #{lit_host(lit)})
          if "error" in step:
              return step
          """

          {[String.trim(line) | lines], fi}

        {:field, key, codec}, {lines, fi} ->
          line = """
          step = muro_repr_fetch(value, path, #{key_expr(key)})
          if "error" in step:
              return step
          g#{fi} = step["ok"]
          step = #{dec_expr(codec, "g#{fi}", "muro_repr_path_key(path, #{key_expr(key)})", "table", plans)}
          if "error" in step:
              return step
          f#{fi} = step["ok"]["value"]
          table = step["ok"]["table"]
          """

          {[String.trim(line) | lines], fi + 1}

        {:opt, key, nothing, just, codec, mode}, {lines, fi} ->
          line = """
          step = muro_repr_decode_optional(value, path, table, #{key_expr(key)}, lambda el, p, t: #{dec_expr(codec, "el", "p", "t", plans)}, #{tag_lit(nothing)}, #{tag_lit(just)}, #{mode_py(mode)})
          if "error" in step:
              return step
          f#{fi} = step["ok"]["value"]
          table = step["ok"]["table"]
          """

          {[String.trim(line) | lines], fi + 1}
      end)

    pre =
      if open? and keys != [] do
        """
        step = muro_repr_ambiguous(value, path, [#{Enum.map_join(keys, ", ", &key_expr/1)}])
        if "error" in step:
            return step
        """
        |> String.trim()
      else
        ""
      end

    post =
      if open? do
        ""
      else
        """
        step = muro_repr_no_extra(value, path, [#{Enum.map_join(keys, ", ", &key_expr/1)}])
        if "error" in step:
            return step
        """
        |> String.trim()
      end

    """
    if not muro_repr_is_map(value):
        return {"error": {"path": path, "reason": {"k": "not_map", "value": value}}}
    #{pre}
    #{lines |> Enum.reverse() |> Enum.join("\n")}
    #{post}
    return {"ok": {"value": #{data(ctor, field_refs(entries))}, "table": table}}
    """
    |> String.trim()
  end

  defp choice_dec(arms, plans) do
    body =
      Enum.map_join(arms, "\n", fn arm ->
        """
        if #{class_guard(arm, plans, MapSet.new())}:
        #{ind(arm_dec(arm, plans))}
        """
        |> String.trim()
      end)

    names = Enum.map_join(arms, ", ", fn arm -> tag_lit(arm_ctor(arm)) end)

    """
    #{body}
    return {"error": {"path": path, "reason": {"k": "no_variant", "names": [#{names}], "value": value}}}
    """
    |> String.trim()
  end

  defp arm_dec({:const, lit, ctor}, _plans), do: const_dec(lit, ctor)
  defp arm_dec({:unwrap, ctor, inner}, plans), do: dec_stmts({:unwrap, ctor, inner}, plans)
  defp arm_dec({:wrap, ctor, inner}, plans), do: dec_stmts({:wrap, ctor, inner}, plans)
  defp arm_dec({:tuple, ctor, comps}, plans), do: tuple_dec(ctor, comps, plans)
  defp arm_dec({:map, open?, ctor, entries}, plans), do: map_dec(open?, ctor, entries, plans)
  defp arm_dec(other, plans), do: dec_stmts(other, plans)

  defp dec_expr({:nat}, v, p, t, _plans), do: "muro_repr_decode_nat(#{v}, #{p}, #{t})"
  defp dec_expr({:bool}, v, p, t, _plans), do: "muro_repr_decode_bool(#{v}, #{p}, #{t})"
  defp dec_expr({:call, fun}, v, p, t, _plans), do: "muro_repr_dec_#{fun}(#{v}, #{p}, #{t})"

  defp dec_expr({:list, nil_c, cons, el}, v, p, t, plans) do
    "muro_repr_list_decode(#{v}, #{p}, #{t}, lambda el, p, t: #{dec_expr(el, "el", "p", "t", plans)}, #{tag_lit(nil_c)}, #{tag_lit(cons)})"
  end

  defp dec_expr({:nullable, nothing, just, inner}, v, p, t, plans) do
    "muro_repr_decode_nullable(#{v}, #{p}, #{t}, #{tag_lit(nothing)}, #{tag_lit(just)}, lambda el, p, t: #{dec_expr(inner, "el", "p", "t", plans)})"
  end

  defp dec_expr({:else, inner, fb}, v, p, t, plans) do
    "muro_repr_else(#{dec_expr(inner, v, p, t, plans)}, #{p}, #{t}, #{fallback_py(fb)})"
  end

  defp dec_expr({:wrap, ctor, inner}, v, p, t, plans) do
    "muro_repr_wrap_dec(#{dec_expr(inner, v, p, t, plans)}, #{tag_lit(ctor)})"
  end

  defp dec_expr({:unwrap, ctor, inner}, v, p, t, plans) do
    "muro_repr_wrap_dec(#{dec_expr(inner, v, p, t, plans)}, #{tag_lit(ctor)})"
  end

  defp dec_expr({:num, wire, scale, max}, v, p, t, _plans) do
    "muro_repr_decode_num(#{v}, #{p}, #{t}, #{wire_py(wire)}, #{scale}, #{max_py(max)}, False)"
  end

  defp dec_expr({:signed_num, neg, pos, {:num, wire, scale, max}}, v, p, t, _plans) do
    "muro_repr_decode_signed(#{v}, #{p}, #{t}, #{tag_lit(neg)}, #{tag_lit(pos)}, #{wire_py(wire)}, #{scale}, #{max_py(max)})"
  end

  defp dec_expr({:timestamp}, v, p, t, _plans),
    do: "muro_repr_decode_timestamp(#{v}, #{p}, #{t})"

  defp dec_expr({:timestamp_minutes}, v, p, t, _plans),
    do: "muro_repr_decode_timestamp_minutes(#{v}, #{p}, #{t})"

  defp dec_expr({:integer_string}, v, p, t, _plans),
    do: "muro_repr_decode_integer_string(#{v}, #{p}, #{t})"

  defp dec_expr({:interned, kind, reserved}, v, p, t, _plans) do
    "muro_repr_decode_interned(#{v}, #{p}, #{t}, #{kind_py(kind)}, #{reserved_py(reserved)})"
  end

  defp dec_expr(_codec, _v, _p, _t, _plans), do: throw({:py_repr, "repr form"})

  defp enc_stmts({:const, lit, ctor}, _plans) do
    """
    if not muro_repr_is_ctor(value, #{tag_lit(ctor)}, 0):
        return {"error": {"path": [], "reason": {"k": "bad_value", "value": value}}}
    return {"ok": #{lit_host(lit)}}
    """
    |> String.trim()
  end

  defp enc_stmts({:wrap, ctor, inner}, plans), do: enc_wrap(ctor, inner, plans)
  defp enc_stmts({:unwrap, ctor, inner}, plans), do: enc_wrap(ctor, inner, plans)

  defp enc_stmts({:tuple, ctor, comps}, plans) do
    n = field_slots(comps)

    """
    if not muro_repr_is_ctor(value, #{tag_lit(ctor)}, #{n}):
        return {"error": {"path": [], "reason": {"k": "bad_value", "value": value}}}
    #{tuple_enc_body(comps, plans)}
    """
    |> String.trim()
  end

  defp enc_stmts({:map, _open, ctor, entries}, plans) do
    n = field_slots(entries)

    """
    if not muro_repr_is_ctor(value, #{tag_lit(ctor)}, #{n}):
        return {"error": {"path": [], "reason": {"k": "bad_value", "value": value}}}
    #{map_enc_body(entries, plans)}
    """
    |> String.trim()
  end

  defp enc_stmts({:choice, arms}, plans) do
    body = Enum.map_join(arms, "\n", &enc_arm(&1, plans))

    """
    #{body}
    return {"error": {"path": [], "reason": {"k": "bad_value", "value": value}}}
    """
    |> String.trim()
  end

  defp enc_stmts(codec, plans),
    do: "return " <> enc_expr(codec, "value", "table", plans)

  defp enc_wrap(ctor, inner, plans) do
    """
    if not muro_repr_is_ctor(value, #{tag_lit(ctor)}, 1):
        return {"error": {"path": [], "reason": {"k": "bad_value", "value": value}}}
    return #{enc_expr(inner, "muro_repr_field(value, 0)", "table", plans)}
    """
    |> String.trim()
  end

  defp enc_arm({:const, lit, ctor}, _plans) do
    "if muro_repr_is_ctor(value, #{tag_lit(ctor)}, 0):\n    return {\"ok\": #{lit_host(lit)}}"
  end

  defp enc_arm({:unwrap, ctor, inner}, plans) do
    "if muro_repr_is_ctor(value, #{tag_lit(ctor)}, 1):\n    return #{enc_expr(inner, "muro_repr_field(value, 0)", "table", plans)}"
  end

  defp enc_arm({:wrap, ctor, inner}, plans) do
    "if muro_repr_is_ctor(value, #{tag_lit(ctor)}, 1):\n    return #{enc_expr(inner, "muro_repr_field(value, 0)", "table", plans)}"
  end

  defp enc_arm({:tuple, ctor, comps}, plans) do
    n = field_slots(comps)

    """
    if muro_repr_is_ctor(value, #{tag_lit(ctor)}, #{n}):
    #{ind(tuple_enc_body(comps, plans))}
    """
    |> String.trim()
  end

  defp enc_arm({:map, _open, ctor, entries}, plans) do
    n = field_slots(entries)

    """
    if muro_repr_is_ctor(value, #{tag_lit(ctor)}, #{n}):
    #{ind(map_enc_body(entries, plans))}
    """
    |> String.trim()
  end

  defp enc_arm(arm, plans), do: enc_stmts(arm, plans)

  defp tuple_enc_body(comps, plans) do
    {elems, lines, _} =
      Enum.reduce(comps, {[], [], 0}, fn
        {:tag, lit}, {elems, lines, fi} ->
          {elems ++ [lit_host(lit)], lines, fi}

        {:field, codec}, {elems, lines, fi} ->
          line = """
          step = #{enc_expr(codec, "muro_repr_field(value, #{fi})", "table", plans)}
          if "error" in step:
              return step
          w#{fi} = step["ok"]
          """

          {elems ++ ["w#{fi}"], lines ++ [String.trim(line)], fi + 1}
      end)

    """
    #{Enum.join(lines, "\n")}
    return {"ok": [#{Enum.join(elems, ", ")}]}
    """
    |> String.trim()
  end

  defp map_enc_body(entries, plans) do
    {lines, _} =
      Enum.reduce(entries, {[], 0}, fn
        {:tag, key, lit}, {lines, fi} ->
          {["entries.append([#{key_expr(key)}, #{lit_host(lit)}])" | lines], fi}

        {:field, key, codec}, {lines, fi} ->
          line = """
          step = #{enc_expr(codec, "muro_repr_field(value, #{fi})", "table", plans)}
          if "error" in step:
              return step
          entries.append([#{key_expr(key)}, step["ok"]])
          """

          {[String.trim(line) | lines], fi + 1}

        {:opt, key, nothing, just, codec, _mode}, {lines, fi} ->
          line = """
          step = muro_repr_put_optional(entries, #{key_expr(key)}, #{tag_lit(nothing)}, #{tag_lit(just)}, muro_repr_field(value, #{fi}), lambda el: #{enc_expr(codec, "el", "table", plans)})
          if "error" in step:
              return step
          """

          {[String.trim(line) | lines], fi + 1}
      end)

    """
    entries = []
    #{lines |> Enum.reverse() |> Enum.join("\n")}
    return muro_repr_finish_entries(entries)
    """
    |> String.trim()
  end

  defp enc_expr({:nat}, v, _t, _plans), do: "muro_repr_encode_nat(#{v})"
  defp enc_expr({:bool}, v, _t, _plans), do: "muro_repr_encode_bool(#{v})"
  defp enc_expr({:call, fun}, v, t, _plans), do: "muro_repr_enc_#{fun}(#{v}, #{t})"
  defp enc_expr({:else, inner, _}, v, t, plans), do: enc_expr(inner, v, t, plans)

  defp enc_expr({:list, nil_c, cons, el}, v, t, plans) do
    "muro_repr_list_encode(#{v}, #{tag_lit(nil_c)}, #{tag_lit(cons)}, lambda el: #{enc_expr(el, "el", t, plans)})"
  end

  defp enc_expr({:nullable, nothing, just, inner}, v, t, plans) do
    "muro_repr_encode_nullable(#{tag_lit(nothing)}, #{tag_lit(just)}, #{v}, lambda el: #{enc_expr(inner, "el", t, plans)})"
  end

  defp enc_expr({:wrap, ctor, inner}, v, t, plans) do
    "muro_repr_wrap_enc(#{v}, #{tag_lit(ctor)}, lambda el: #{enc_expr(inner, "el", t, plans)})"
  end

  defp enc_expr({:unwrap, ctor, inner}, v, t, plans) do
    "muro_repr_wrap_enc(#{v}, #{tag_lit(ctor)}, lambda el: #{enc_expr(inner, "el", t, plans)})"
  end

  defp enc_expr({:num, wire, scale, _max}, v, _t, _plans) do
    "muro_repr_encode_num(\"pos\", #{v}, #{wire_py(wire)}, #{scale})"
  end

  defp enc_expr({:signed_num, neg, pos, {:num, wire, scale, _max}}, v, _t, _plans) do
    "muro_repr_encode_signed_value(#{v}, #{tag_lit(neg)}, #{tag_lit(pos)}, #{wire_py(wire)}, #{scale})"
  end

  defp enc_expr({:timestamp}, v, _t, _plans), do: "muro_repr_encode_timestamp(#{v})"

  defp enc_expr({:timestamp_minutes}, v, _t, _plans),
    do: "muro_repr_encode_timestamp_minutes(#{v})"

  defp enc_expr({:integer_string}, v, _t, _plans),
    do: "muro_repr_encode_integer_string(#{v})"

  defp enc_expr({:interned, kind, reserved}, v, t, _plans) do
    fun = Process.get(:py_repr_enc)

    "muro_repr_encode_interned(#{v}, #{t}, #{kind_py(kind)}, #{reserved_py(reserved)}, #{py_str(fun)})"
  end

  defp enc_expr(_codec, _v, _t, _plans), do: throw({:py_repr, "repr form"})

  defp class_guard({:bool}, _plans, _seen), do: "(value is True or value is False)"

  defp class_guard({:nat}, _plans, _seen),
    do: "(#{ty()}(value) is #{al("int")})"

  defp class_guard({:const, lit, _}, _plans, _seen), do: "(#{lit_guard(lit)})"
  defp class_guard({:else, inner, _}, plans, seen), do: class_guard(inner, plans, seen)

  defp class_guard({:call, fun}, plans, seen) do
    if MapSet.member?(seen, fun) do
      "True"
    else
      "(" <> class_guard(Map.fetch!(plans, fun), plans, MapSet.put(seen, fun)) <> ")"
    end
  end

  defp class_guard({:list, _, _, _}, _plans, _seen),
    do: "(#{ty()}(value) is #{al("list")})"

  defp class_guard({:nullable, _, _, inner}, plans, seen) do
    "(value is None or #{class_guard(inner, plans, seen)})"
  end

  defp class_guard({:wrap, _, inner}, plans, seen), do: class_guard(inner, plans, seen)
  defp class_guard({:unwrap, _, inner}, plans, seen), do: class_guard(inner, plans, seen)

  defp class_guard({:tuple, _, comps}, _plans, _seen) do
    base = "#{ty()}(value) is #{al("list")} and #{al("len")}(value) == #{length(comps)}"

    comps
    |> Enum.with_index()
    |> Enum.reduce(base, fn
      {{:tag, lit}, i}, acc -> acc <> " and " <> lit_eq("value[#{i}]", lit)
      _, acc -> acc
    end)
  end

  defp class_guard({:map, _, _, entries}, _plans, _seen) do
    Enum.reduce(entries, "muro_repr_is_map(value)", fn
      {:tag, key, lit}, acc ->
        acc <> " and muro_repr_has_lit(value, #{key_expr(key)}, #{lit_host(lit)})"

      _, acc ->
        acc
    end)
  end

  defp class_guard({:choice, arms}, plans, seen) do
    Enum.map_join(arms, " or ", fn arm -> "(" <> class_guard(arm, plans, seen) <> ")" end)
  end

  defp class_guard({:num, wire, _, _}, _plans, _seen), do: num_guard(wire)

  defp class_guard({:signed_num, _, _, inner}, plans, seen),
    do: class_guard(inner, plans, seen)

  defp class_guard({:timestamp}, _plans, _seen),
    do: "(#{ty()}(value) is #{al("str")})"

  defp class_guard({:timestamp_minutes}, _plans, _seen),
    do: "(#{ty()}(value) is #{al("str")})"

  defp class_guard({:integer_string}, _plans, _seen),
    do: "(#{ty()}(value) is #{al("str")})"

  defp class_guard({:interned, _, reserved}, _plans, _seen) do
    Enum.reduce(reserved, "(#{ty()}(value) is #{al("str")})", fn lit, acc ->
      acc <> " and value != " <> py_str(lit)
    end)
  end

  defp class_guard(_codec, _plans, _seen), do: throw({:py_repr, "repr form"})

  # `type is`, not `isinstance`: `True` and `False` are not integers.
  # The float arm is only `0.0`, and the `and` stops before a bool is compared.
  defp num_guard(:int),
    do: "(#{ty()}(value) is #{al("int")} or (#{ty()}(value) is #{al("float")} and value == 0.0))"

  defp num_guard(:str), do: "(#{ty()}(value) is #{al("str")})"

  defp num_guard(:dec),
    do:
      "(#{ty()}(value) is #{al("int")} or #{ty()}(value) is #{al("float")} or #{ty()}(value) is #{al("str")})"

  defp num_guard(:dec_str), do: "(#{ty()}(value) is #{al("str")})"

  defp wire_py(wire) when wire in [:int, :str, :dec, :dec_str], do: py_str(Atom.to_string(wire))

  defp kind_py(:nat), do: py_str("nat")

  defp kind_py({:bin, z, d1, d2}) do
    "{\"z\": #{tag_lit(z)}, \"d1\": #{tag_lit(d1)}, \"d2\": #{tag_lit(d2)}}"
  end

  defp kind_py(_), do: throw({:py_repr, "repr form"})

  defp reserved_py(list) when is_list(list) do
    "[" <> Enum.map_join(list, ", ", &py_str/1) <> "]"
  end

  defp max_py(:wide), do: "None"
  defp max_py(n) when is_integer(n) and n >= 1, do: Integer.to_string(n)

  defp lit_eq(src, nil), do: "#{src} is None"
  defp lit_eq(src, lit) when is_binary(lit), do: "#{src} == #{py_str(lit)}"

  defp lit_eq(src, lit) when is_atom(lit),
    do: "muro_repr_lit_eq(#{src}, #{lit_host(lit)})"

  defp lit_eq(src, lit) when is_integer(lit),
    do: "#{ty()}(#{src}) is #{al("int")} and #{src} == #{lit}"

  defp lit_guard(lit), do: lit_eq("value", lit)

  defp lit_host(nil), do: "None"
  defp lit_host(lit) when is_binary(lit), do: py_str(lit)

  defp lit_host(lit) when is_atom(lit),
    do: "muro_repr_atom(#{py_str(Atom.to_string(lit))})"

  defp lit_host(n) when is_integer(n), do: Integer.to_string(n)

  defp lit_shown(nil), do: "None"
  defp lit_shown(lit) when is_binary(lit), do: py_str(lit)

  defp lit_shown(lit) when is_atom(lit),
    do: "{\"atom\": #{py_str(Atom.to_string(lit))}}"

  defp lit_shown(n) when is_integer(n), do: Integer.to_string(n)

  defp key_expr(nil), do: "None"
  defp key_expr(lit) when is_atom(lit), do: lit_host(lit)
  defp key_expr(lit) when is_binary(lit), do: lit_host(lit)
  defp key_expr(n) when is_integer(n), do: Integer.to_string(n)
  defp key_expr(_other), do: throw({:py_repr, "repr form"})

  defp fallback_py({:atom, atom}), do: data(atom, [])
  defp fallback_py({:num, n}) when is_integer(n), do: Integer.to_string(n)
  defp fallback_py(_other), do: throw({:py_repr, "repr form"})

  defp mode_py(nil), do: "\"nothing\""
  defp mode_py(:drop), do: "\"error\""
  defp mode_py(:pass), do: "\"pass\""
  defp mode_py(_other), do: throw({:py_repr, "repr form"})

  defp entry_key({:tag, key, _}), do: key
  defp entry_key({:field, key, _}), do: key
  defp entry_key({:opt, key, _, _, _, _}), do: key
  defp entry_key(_other), do: throw({:py_repr, "repr form"})

  defp arm_ctor({:const, _, ctor}), do: ctor
  defp arm_ctor({:unwrap, ctor, _}), do: ctor
  defp arm_ctor({:wrap, ctor, _}), do: ctor
  defp arm_ctor({:tuple, ctor, _}), do: ctor
  defp arm_ctor({:map, _, ctor, _}), do: ctor
  defp arm_ctor(_other), do: throw({:py_repr, "repr form"})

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

  defp data(ctor, []), do: tag_lit(ctor)

  defp data(ctor, fields), do: "(#{tag_lit(ctor)}, #{Enum.join(fields, ", ")})"

  defp tag_lit(atom) when is_atom(atom), do: py_str(Atom.to_string(atom))
  defp tag_lit(other), do: throw({:py_repr, "repr form #{inspect(other)}"})

  defp ty, do: al("type")

  defp al(key), do: Map.fetch!(Process.get(:py_repr_alias), key)

  defp ind(text) do
    text
    |> String.trim()
    |> String.split("\n")
    |> Enum.map_join("\n", fn
      "" -> ""
      line -> "    " <> line
    end)
  end

  defp py_str(s) when is_binary(s) do
    body =
      s
      |> :unicode.characters_to_list()
      |> Enum.map_join(fn
        ?\\ ->
          "\\\\"

        ?" ->
          "\\\""

        ?\n ->
          "\\n"

        ?\r ->
          "\\r"

        ?\t ->
          "\\t"

        n when n < 0x20 or n == 0x7F ->
          "\\u" <> String.pad_leading(Integer.to_string(n, 16), 4, "0")

        n ->
          <<n::utf8>>
      end)

    "\"" <> body <> "\""
  end

  defp collide(source, taken, plans) do
    hit =
      source
      |> defined()
      |> Enum.find(&MapSet.member?(taken, &1))

    if hit do
      owner =
        Enum.find(plans, fn {d, _} ->
          fun = Repr.snake_ident(d.name)
          hit in ["decode_" <> fun, "encode_" <> fun]
        end)

      d = if owner, do: elem(owner, 0), else: elem(hd(plans), 0)
      {:error, "c:unsupported in #{d.name} (#{hit})"}
    else
      :ok
    end
  end

  defp defined(source) do
    ~r/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)/m
    |> Regex.scan(source)
    |> Enum.map(fn [_, name] -> name end)
  end

  # `taken` already holds the spellings `claim_names/2` reserved. Subtract
  # those before `collide/3`, or every helper collides with itself. A name
  # the early list missed is claimed here, still against the book names.
  defp finish_names(source, renames, taken) do
    extra = source |> scan_repr_idents() |> Enum.reject(&Map.has_key?(renames, &1))

    {renames, taken} =
      Enum.reduce(extra, {renames, taken}, fn name, {map, used} ->
        {chosen, used} = Name.claim(name, used)
        {Map.put(map, name, chosen), used}
      end)

    ours = renames |> Map.values() |> MapSet.new()
    {rewrite_idents(source, renames), MapSet.difference(taken, ours)}
  end

  defp scan_repr_idents(source) do
    source
    |> collect_idents([])
    |> Enum.filter(&String.starts_with?(&1, "muro_repr_"))
    |> Enum.uniq()
  end

  defp rewrite_idents(source, renames) do
    pairs =
      renames
      |> Enum.filter(fn {from, to} -> from != to end)
      |> Map.new()

    if pairs == %{} do
      source
    else
      source
      |> rewrite_chunks(pairs, [])
      |> IO.iodata_to_binary()
    end
  end

  defp collect_idents(<<>>, acc), do: Enum.reverse(acc)

  defp collect_idents(<<"#", rest::binary>>, acc) do
    collect_idents(drop_line(rest), acc)
  end

  defp collect_idents(<<q, rest::binary>>, acc) when q in [?", ?'] do
    collect_idents(drop_string(rest, q), acc)
  end

  defp collect_idents(<<c, rest::binary>>, acc)
       when c in ?A..?Z or c in ?a..?z or c == ?_ do
    {ident, rest} = take_ident(rest, <<c>>)
    collect_idents(rest, [ident | acc])
  end

  defp collect_idents(<<_, rest::binary>>, acc), do: collect_idents(rest, acc)

  defp rewrite_chunks(<<>>, _pairs, acc), do: Enum.reverse(acc)

  defp rewrite_chunks(<<"#", rest::binary>>, pairs, acc) do
    {line, rest} = take_line(rest)
    rewrite_chunks(rest, pairs, [line, "#" | acc])
  end

  defp rewrite_chunks(<<q, rest::binary>>, pairs, acc) when q in [?", ?'] do
    {body, rest} = take_string(rest, q, [])
    rewrite_chunks(rest, pairs, [body, <<q>> | acc])
  end

  defp rewrite_chunks(<<c, rest::binary>>, pairs, acc)
       when c in ?A..?Z or c in ?a..?z or c == ?_ do
    {ident, rest} = take_ident(rest, <<c>>)
    rewrite_chunks(rest, pairs, [Map.get(pairs, ident, ident) | acc])
  end

  defp rewrite_chunks(<<c, rest::binary>>, pairs, acc) do
    rewrite_chunks(rest, pairs, [<<c>> | acc])
  end

  defp take_ident(<<c, rest::binary>>, acc)
       when c in ?A..?Z or c in ?a..?z or c in ?0..?9 or c == ?_ do
    take_ident(rest, acc <> <<c>>)
  end

  defp take_ident(rest, acc), do: {acc, rest}

  defp drop_line(<<"\n", rest::binary>>), do: rest
  defp drop_line(<<_, rest::binary>>), do: drop_line(rest)
  defp drop_line(<<>>), do: <<>>

  defp take_line(rest), do: take_line(rest, [])

  defp take_line(<<"\n", rest::binary>>, acc),
    do: {IO.iodata_to_binary(Enum.reverse(["\n" | acc])), rest}

  defp take_line(<<c, rest::binary>>, acc), do: take_line(rest, [<<c>> | acc])
  defp take_line(<<>>, acc), do: {IO.iodata_to_binary(Enum.reverse(acc)), <<>>}

  defp drop_string(<<"\\", _, rest::binary>>, q), do: drop_string(rest, q)
  defp drop_string(<<q, rest::binary>>, q), do: rest
  defp drop_string(<<_, rest::binary>>, q), do: drop_string(rest, q)
  defp drop_string(<<>>, _q), do: <<>>

  defp take_string(<<"\\", c, rest::binary>>, q, acc),
    do: take_string(rest, q, [<<?\\, c>> | acc])

  defp take_string(<<q, rest::binary>>, q, acc),
    do: {IO.iodata_to_binary(Enum.reverse([<<q>> | acc])), rest}

  defp take_string(<<c, rest::binary>>, q, acc), do: take_string(rest, q, [<<c>> | acc])
  defp take_string(<<>>, _q, acc), do: {IO.iodata_to_binary(Enum.reverse(acc)), <<>>}

  defp unsupported(plans) do
    Enum.find_value(plans, fn {d, codec} ->
      case walk_bad(codec) do
        nil -> nil
        form -> {d.name, form}
      end
    end)
  end

  defp walk_bad({:with_le, _, _}), do: "repr with_le"
  defp walk_bad({:timestamp}), do: nil
  defp walk_bad({:timestamp_minutes}), do: nil
  defp walk_bad({:integer_string}), do: nil
  defp walk_bad({:interned, _, _}), do: nil
  defp walk_bad({:map_of, _, _, _}), do: "repr map_of"
  defp walk_bad({:bool}), do: nil
  defp walk_bad({:nat}), do: nil
  defp walk_bad({:const, _, _}), do: nil
  defp walk_bad({:call, _}), do: nil
  defp walk_bad({:wrap, _, inner}), do: walk_bad(inner)
  defp walk_bad({:unwrap, _, inner}), do: walk_bad(inner)
  defp walk_bad({:list, _, _, el}), do: walk_bad(el)
  defp walk_bad({:nullable, _, _, el}), do: walk_bad(el)
  defp walk_bad({:else, inner, {:atom, _}}), do: walk_bad(inner)
  defp walk_bad({:else, inner, {:num, n}}) when is_integer(n), do: walk_bad(inner)
  defp walk_bad({:else, _, _}), do: "repr form"

  defp walk_bad({:num, wire, scale, max})
       when wire in [:int, :str, :dec, :dec_str] and is_integer(scale) and scale >= 0 and
              (max == :wide or (is_integer(max) and max >= 1)),
       do: nil

  defp walk_bad({:signed_num, neg, pos, inner}) when is_atom(neg) and is_atom(pos),
    do: walk_bad(inner)

  defp walk_bad({:tuple, _, comps}), do: walk_parts(comps)
  defp walk_bad({:map, _, _, entries}), do: walk_parts(entries)
  defp walk_bad({:choice, arms}), do: Enum.find_value(arms, &walk_bad/1)
  defp walk_bad(_), do: "repr form"

  defp walk_parts(parts) do
    Enum.find_value(parts, fn
      {:tag, _, _} -> nil
      {:tag, _} -> nil
      {:field, codec} -> walk_bad(codec)
      {:field, _key, codec} -> walk_bad(codec)
      {:opt, _, _, _, codec, mode} when mode in [nil, :drop, :pass] -> walk_bad(codec)
      _ -> "repr form"
    end)
  end

  defp num_fallback?(plans) do
    Enum.any?(plans, fn {_, codec} -> num_fb?(codec) end)
  end

  defp num_fb?({:else, _, {:num, _}}), do: true
  defp num_fb?({:else, inner, _}), do: num_fb?(inner)
  defp num_fb?({:list, _, _, el}), do: num_fb?(el)
  defp num_fb?({:nullable, _, _, el}), do: num_fb?(el)
  defp num_fb?({:wrap, _, el}), do: num_fb?(el)
  defp num_fb?({:unwrap, _, el}), do: num_fb?(el)
  defp num_fb?({:tuple, _, comps}), do: Enum.any?(comps, &num_part?/1)
  defp num_fb?({:map, _, _, entries}), do: Enum.any?(entries, &num_part?/1)
  defp num_fb?({:choice, arms}), do: Enum.any?(arms, &num_fb?/1)
  defp num_fb?({:signed_num, _, _, inner}), do: num_fb?(inner)
  defp num_fb?({:num, _, _, _}), do: false
  defp num_fb?(_), do: false

  defp num_part?({:field, codec}), do: num_fb?(codec)
  defp num_part?({:field, _, codec}), do: num_fb?(codec)
  defp num_part?({:opt, _, _, _, codec, _}), do: num_fb?(codec)
  defp num_part?(_), do: false

  defp helpers(keep_nat) do
    keep = if keep_nat, do: "True", else: "False"

    """
    muro_repr_nat_max = #{@nat_max}
    muro_repr_keep_nat = #{keep}
    muro_repr_missing = #{al("object")}()

    class muro_repr_Atom:
        __slots__ = ("atom",)
        def __init__(self, name):
            self.atom = name
        def __eq__(self, other):
            return #{ty()}(other) is muro_repr_Atom and self.atom == other.atom
        def __hash__(self):
            return #{al("hash")}(("muro_repr_atom", self.atom))

    def muro_repr_atom(name):
        return muro_repr_Atom(name)

    def muro_repr_table_new(names=None):
        if names is None:
            return {"by_name": {}, "by_index": {}}
        if #{ty()}(names) is not #{al("list")}:
            raise #{al("RuntimeError")}("muro_repr_table_new expects a list of binaries, got: " + muro_repr_inspect(names))
        by_name = {}
        by_index = {}
        i = 0
        n = #{al("len")}(names)
        while i < n:
            name = names[i]
            if #{ty()}(name) is not #{al("str")}:
                raise #{al("RuntimeError")}("muro_repr_table_new expects a binary, got: " + muro_repr_inspect(name))
            if name in by_name:
                raise #{al("RuntimeError")}("muro_repr_table_new duplicate name " + #{al("json")}.dumps(name, ensure_ascii=False, separators=(",", ":")))
            by_name[name] = i
            by_index[#{al("str")}(i)] = name
            i += 1
        return {"by_name": by_name, "by_index": by_index}

    def muro_repr_table_check(table, fun):
        message = fun + " table must be %{by_name: %{}, by_index: %{}}"
        bad = {"error": {"path": [], "reason": {"k": "bad_table", "message": message}}}
        if #{ty()}(table) is not #{al("dict")}:
            return bad
        if #{al("len")}(table) != 2 or "by_name" not in table or "by_index" not in table:
            return bad
        by_name = table["by_name"]
        by_index = table["by_index"]
        if #{ty()}(by_name) is not #{al("dict")} or #{ty()}(by_index) is not #{al("dict")}:
            return bad
        return {"ok": table}

    def muro_repr_table_names(table):
        checked = muro_repr_table_check(table, "muro_repr_table_names")
        if "error" in checked:
            raise #{al("RuntimeError")}(checked["error"]["reason"]["message"])
        by_index = checked["ok"]["by_index"]
        keys = []
        for key in by_index:
            keys.append(key)
        i = 1
        n = #{al("len")}(keys)
        while i < n:
            j = i
            while j > 0 and #{al("int")}(keys[j - 1]) > #{al("int")}(keys[j]):
                tmp = keys[j - 1]
                keys[j - 1] = keys[j]
                keys[j] = tmp
                j -= 1
            i += 1
        out = []
        for key in keys:
            out.append(by_index[key])
        return out

    def muro_repr_inspect(value):
        if #{ty()}(value) is #{al("str")}:
            return #{al("json")}.dumps(value, ensure_ascii=False, separators=(",", ":"))
        if value is True:
            return "true"
        if value is False:
            return "false"
        if value is None:
            return "nil"
        if #{ty()}(value) is #{al("int")}:
            return #{al("str")}(value)
        if #{ty()}(value) is muro_repr_Atom:
            return #{al("json")}.dumps({"atom": value.atom}, ensure_ascii=False, separators=(",", ":"))
        if #{ty()}(value) is #{al("list")}:
            parts = []
            for item in value:
                parts.append(muro_repr_inspect(item))
            return "[" + ", ".join(parts) + "]"
        if #{ty()}(value) is #{al("dict")}:
            try:
                return #{al("json")}.dumps(value, ensure_ascii=False, separators=(",", ":"))
            except #{al("RuntimeError")}:
                return #{al("str")}(value)
        return #{al("str")}(value)

    def muro_repr_is_ctor(value, tag, n):
        if n == 0:
            return value == tag
        return #{ty()}(value) is #{al("tuple")} and #{al("len")}(value) == n + 1 and value[0] == tag

    def muro_repr_field(value, i):
        return value[i + 1]

    def muro_repr_data(tag, fields):
        if #{al("len")}(fields) == 0:
            return tag
        return (tag, *fields)

    def muro_repr_is_map(value):
        return #{ty()}(value) is #{al("dict")}

    def muro_repr_show(value):
        if #{ty()}(value) is muro_repr_Atom:
            return {"atom": value.atom}
        return value

    def muro_repr_key_eq(a, b):
        if #{ty()}(a) is muro_repr_Atom or #{ty()}(b) is muro_repr_Atom:
            return #{ty()}(a) is muro_repr_Atom and #{ty()}(b) is muro_repr_Atom and a.atom == b.atom
        if #{ty()}(a) is #{al("bool")} or #{ty()}(b) is #{al("bool")}:
            return a is b
        if #{ty()}(a) is #{al("int")} and #{ty()}(b) is #{al("int")}:
            return a == b
        if #{ty()}(a) is not #{ty()}(b):
            return False
        return a == b

    def muro_repr_lit_eq(value, literal):
        if #{ty()}(literal) is muro_repr_Atom:
            return #{ty()}(value) is muro_repr_Atom and value.atom == literal.atom
        if #{ty()}(literal) is #{al("bool")} or #{ty()}(value) is #{al("bool")}:
            return value is literal
        if #{ty()}(literal) is #{al("int")}:
            return #{ty()}(value) is #{al("int")} and value == literal
        if literal is None:
            return value is None
        return value == literal and #{ty()}(value) is #{ty()}(literal)

    def muro_repr_lookup(value, key):
        if #{ty()}(value) is not #{al("dict")}:
            return {"found": False}
        if #{ty()}(key) is #{al("str")} and key in value:
            return {"found": True, "value": value[key]}
        for k in value:
            if muro_repr_key_eq(k, key):
                return {"found": True, "value": value[k]}
        return {"found": False}

    def muro_repr_keys(value):
        if #{ty()}(value) is not #{al("dict")}:
            return []
        out = []
        for key in value:
            out.append(key)
        return out

    def muro_repr_keys_have(keys, key):
        for k in keys:
            if muro_repr_key_eq(k, key):
                return True
        return False

    def muro_repr_path_key(path, key):
        return path + [muro_repr_show(key)]

    def muro_repr_has_lit(value, key, literal):
        got = muro_repr_lookup(value, key)
        return got["found"] and muro_repr_lit_eq(got["value"], literal)

    def muro_repr_fetch(value, path, key):
        got = muro_repr_lookup(value, key)
        if not got["found"]:
            return {"error": {"path": path, "reason": {"k": "missing_key", "key": muro_repr_show(key)}}}
        return {"ok": got["value"]}

    def muro_repr_tag(value, path, key, literal):
        got = muro_repr_lookup(value, key)
        if not got["found"]:
            return {"error": {"path": path, "reason": {"k": "missing_key", "key": muro_repr_show(key)}}}
        if muro_repr_lit_eq(got["value"], literal):
            return {"ok": True}
        return {"error": {"path": muro_repr_path_key(path, key), "reason": {"k": "expected", "literal": muro_repr_show(literal), "value": got["value"]}}}

    def muro_repr_expect(value, path, literal):
        if muro_repr_lit_eq(value, literal):
            return {"ok": True}
        return {"error": {"path": path, "reason": {"k": "expected", "literal": muro_repr_show(literal), "value": value}}}

    def muro_repr_atom_name(value):
        if value is None:
            return "nil"
        if value is True:
            return "true"
        if value is False:
            return "false"
        if #{ty()}(value) is muro_repr_Atom:
            return value.atom
        return ""

    def muro_repr_str_cmp(a, b):
        if a == b:
            return 0
        i = 0
        na = #{al("len")}(a)
        nb = #{al("len")}(b)
        while i < na and i < nb:
            if a[i] != b[i]:
                return -1 if a[i] < b[i] else 1
            i += 1
        if na == nb:
            return 0
        return -1 if na < nb else 1

    def muro_repr_wire_rank(value):
        if #{ty()}(value) is #{al("bool")} or value is None or #{ty()}(value) is muro_repr_Atom:
            return 1
        if #{ty()}(value) is #{al("int")}:
            return 0
        if #{ty()}(value) is #{al("list")}:
            return 2
        if muro_repr_is_map(value):
            return 3
        if #{ty()}(value) is #{al("str")}:
            return 4
        return 5

    def muro_repr_wire_cmp(a, b):
        ra = muro_repr_wire_rank(a)
        rb = muro_repr_wire_rank(b)
        if ra != rb:
            return -1 if ra < rb else 1
        if ra == 0:
            return -1 if a < b else (1 if a > b else 0)
        if ra == 1:
            return muro_repr_str_cmp(muro_repr_atom_name(a), muro_repr_atom_name(b))
        if ra == 2:
            return muro_repr_array_cmp(a, b)
        if ra == 3:
            return muro_repr_map_cmp(a, b)
        if ra == 4:
            return muro_repr_str_cmp(a, b)
        return 0

    def muro_repr_array_cmp(a, b):
        i = 0
        na = #{al("len")}(a)
        nb = #{al("len")}(b)
        n = na if na < nb else nb
        while i < n:
            c = muro_repr_wire_cmp(a[i], b[i])
            if c != 0:
                return c
            i += 1
        if na == nb:
            return 0
        return -1 if na < nb else 1

    def muro_repr_entries(value):
        out = []
        for key in value:
            out.append([key, value[key]])
        return out

    def muro_repr_sort_wire(items):
        arr = []
        for item in items:
            arr.append(item)
        return muro_repr_insertion(arr, False)

    def muro_repr_sort_pairs(items):
        arr = []
        for item in items:
            arr.append(item)
        return muro_repr_insertion(arr, True)

    def muro_repr_insertion(arr, pairs):
        i = 1
        n = #{al("len")}(arr)
        while i < n:
            j = i
            while j > 0:
                left = arr[j - 1][0] if pairs else arr[j - 1]
                right = arr[j][0] if pairs else arr[j]
                if muro_repr_wire_cmp(left, right) <= 0:
                    break
                tmp = arr[j - 1]
                arr[j - 1] = arr[j]
                arr[j] = tmp
                j -= 1
            i += 1
        return arr

    def muro_repr_map_cmp(a, b):
        ae = muro_repr_sort_pairs(muro_repr_entries(a))
        be = muro_repr_sort_pairs(muro_repr_entries(b))
        if #{al("len")}(ae) != #{al("len")}(be):
            return -1 if #{al("len")}(ae) < #{al("len")}(be) else 1
        i = 0
        while i < #{al("len")}(ae):
            ck = muro_repr_wire_cmp(ae[i][0], be[i][0])
            if ck != 0:
                return ck
            cv = muro_repr_wire_cmp(ae[i][1], be[i][1])
            if cv != 0:
                return cv
            i += 1
        return 0

    def muro_repr_no_extra(value, path, keys):
        extra = []
        for key in muro_repr_keys(value):
            if not muro_repr_keys_have(keys, key):
                extra.append(key)
        extra = muro_repr_sort_wire(extra)
        if #{al("len")}(extra) == 0:
            return {"ok": True}
        return {"error": {"path": path, "reason": {"k": "unexpected_key", "key": muro_repr_show(extra[0])}}}

    def muro_repr_ambiguous(value, path, keys):
        host = muro_repr_keys(value)
        atoms = {}
        for key in host:
            if #{ty()}(key) is muro_repr_Atom:
                atoms[key.atom] = key
        for key in keys:
            if #{ty()}(key) is #{al("str")}:
                atom = atoms.get(key)
                if atom is not None and not muro_repr_keys_have(keys, atom):
                    return {"error": {"path": path, "reason": {"k": "ambiguous_key", "key": muro_repr_show(atom)}}}
            elif #{ty()}(key) is muro_repr_Atom:
                name = key.atom
                if muro_repr_keys_have(host, name) and not muro_repr_keys_have(keys, name):
                    return {"error": {"path": path, "reason": {"k": "ambiguous_key", "key": name}}}
        return {"ok": True}

    def muro_repr_decode_nat(value, path, table):
        if #{ty()}(value) is not #{al("int")}:
            return {"error": {"path": path, "reason": {"k": "not_integer", "value": value}}}
        if value < 0:
            return {"error": {"path": path, "reason": {"k": "negative_integer", "value": value}}}
        if value > muro_repr_nat_max:
            return {"error": {"path": path, "reason": {"k": "nat_too_large", "value": value}}}
        return {"ok": {"value": value, "table": table}}

    def muro_repr_encode_nat(value):
        if #{ty()}(value) is not #{al("int")} or value < 0:
            return {"error": {"path": [], "reason": {"k": "bad_value", "value": value}}}
        return {"ok": value}

    def muro_repr_decode_bool(value, path, table):
        if value is True:
            return {"ok": {"value": "true", "table": table}}
        if value is False:
            return {"ok": {"value": "false", "table": table}}
        return {"error": {"path": path, "reason": {"k": "not_boolean", "value": value}}}

    def muro_repr_encode_bool(value):
        if muro_repr_is_ctor(value, "true", 0):
            return {"ok": True}
        if muro_repr_is_ctor(value, "false", 0):
            return {"ok": False}
        return {"error": {"path": [], "reason": {"k": "bad_value", "value": value}}}

    def muro_repr_decode_optional(value, path, table, key, fun, nothing, just, mode):
        got = muro_repr_lookup(value, key)
        if not got["found"]:
            return {"ok": {"value": nothing, "table": table}}
        if got["value"] is None and mode == "nothing":
            return {"ok": {"value": nothing, "table": table}}
        if got["value"] is None and mode == "error":
            return {"error": {"path": muro_repr_path_key(path, key), "reason": {"k": "nil_not_allowed", "value": None}}}
        step = fun(got["value"], muro_repr_path_key(path, key), table)
        if "error" in step:
            return step
        return {"ok": {"value": (just, step["ok"]["value"]), "table": step["ok"]["table"]}}

    def muro_repr_put_optional(entries, key, nothing, just, value, fun):
        if muro_repr_is_ctor(value, nothing, 0):
            return {"ok": entries}
        if not muro_repr_is_ctor(value, just, 1):
            return {"error": {"path": [], "reason": {"k": "bad_value", "value": value}}}
        step = fun(muro_repr_field(value, 0))
        if "error" in step:
            return step
        entries.append([key, step["ok"]])
        return {"ok": entries}

    def muro_repr_decode_nullable(value, path, table, nothing, just, fun):
        if value is None:
            return {"ok": {"value": nothing, "table": table}}
        step = fun(value, path, table)
        if "error" in step:
            return step
        return {"ok": {"value": (just, step["ok"]["value"]), "table": step["ok"]["table"]}}

    def muro_repr_encode_nullable(nothing, just, value, fun):
        if muro_repr_is_ctor(value, nothing, 0):
            return {"ok": None}
        if not muro_repr_is_ctor(value, just, 1):
            return {"error": {"path": [], "reason": {"k": "bad_value", "value": value}}}
        return fun(muro_repr_field(value, 0))

    def muro_repr_list_decode(value, path, table, fun, nil_ctor, cons):
        if #{ty()}(value) is not #{al("list")}:
            return {"error": {"path": path, "reason": {"k": "not_list", "value": value}}}
        acc = []
        i = 0
        n = #{al("len")}(value)
        while i < n:
            step = fun(value[i], path + [i], table)
            if "error" in step:
                return step
            acc.append(step["ok"]["value"])
            table = step["ok"]["table"]
            i += 1
        packed = nil_ctor
        i = #{al("len")}(acc) - 1
        while i >= 0:
            packed = (cons, acc[i], packed)
            i -= 1
        return {"ok": {"value": packed, "table": table}}

    def muro_repr_list_encode(value, nil_ctor, cons, fun):
        out = []
        cur = value
        while True:
            if muro_repr_is_ctor(cur, nil_ctor, 0):
                return {"ok": out}
            if not muro_repr_is_ctor(cur, cons, 2):
                return {"error": {"path": [], "reason": {"k": "bad_value", "value": value}}}
            step = fun(muro_repr_field(cur, 0))
            if "error" in step:
                return step
            out.append(step["ok"])
            cur = muro_repr_field(cur, 1)

    def muro_repr_wrap_dec(step, tag):
        if "error" in step:
            return step
        return {"ok": {"value": muro_repr_data(tag, [step["ok"]["value"]]), "table": step["ok"]["table"]}}

    def muro_repr_wrap_enc(value, tag, fun):
        if not muro_repr_is_ctor(value, tag, 1):
            return {"error": {"path": [], "reason": {"k": "bad_value", "value": value}}}
        return fun(muro_repr_field(value, 0))

    def muro_repr_finish_entries(entries):
        out = {}
        for key, val in entries:
            out[key] = val
        return {"ok": out}

    def muro_repr_seg_eq(a, b):
        if #{ty()}(a) is #{al("int")} and #{ty()}(b) is #{al("int")}:
            return a == b
        if #{ty()}(a) is #{al("str")} and #{ty()}(b) is #{al("str")}:
            return a == b
        if a is None or b is None:
            return a is b
        if #{ty()}(a) is #{al("dict")} and #{ty()}(b) is #{al("dict")}:
            if a.get("k") == "key" and b.get("k") == "key":
                return muro_repr_seg_eq(a.get("key"), b.get("key"))
            if "atom" in a and "atom" in b and #{al("len")}(a) == 1 and #{al("len")}(b) == 1:
                return a["atom"] == b["atom"]
            return False
        if #{ty()}(a) is muro_repr_Atom and #{ty()}(b) is muro_repr_Atom:
            return a.atom == b.atom
        return a is b

    def muro_repr_path_eq(a, b):
        if #{ty()}(a) is not #{al("list")} or #{ty()}(b) is not #{al("list")} or #{al("len")}(a) != #{al("len")}(b):
            return False
        i = 0
        while i < #{al("len")}(a):
            if not muro_repr_seg_eq(a[i], b[i]):
                return False
            i += 1
        return True

    def muro_repr_else(step, at, incoming, fallback):
        if "ok" in step:
            return step
        reason = step["error"].get("reason") if "error" in step else None
        if #{ty()}(reason) is #{al("dict")} and reason.get("k") == "ambiguous_key":
            return step
        if muro_repr_keep_nat and #{ty()}(reason) is #{al("dict")} and reason.get("k") == "nat_too_large":
            return step
        if "error" in step and muro_repr_path_eq(step["error"]["path"], at):
            return {"ok": {"value": fallback, "table": incoming}}
        return step
    """
    |> String.trim()
  end

  # `{:num, n}` is the else fallback, a 2-tuple. A number codec is the 4-tuple.
  defp number_plans?(plans) do
    Enum.any?(plans, fn {_, codec} -> number_codec?(codec) end)
  end

  defp number_codec?({:num, wire, scale, max})
       when wire in [:int, :str, :dec, :dec_str] and is_integer(scale) and scale >= 0 and
              (max == :wide or (is_integer(max) and max >= 1)),
       do: true

  defp number_codec?({:signed_num, _, _, inner}), do: number_codec?(inner)
  defp number_codec?(t) when is_tuple(t), do: number_codec?(Tuple.to_list(t))
  defp number_codec?(t) when is_list(t), do: Enum.any?(t, &number_codec?/1)
  defp number_codec?(_), do: false

  defp number_helper_idents do
    Process.put(:py_repr_alias, @scan_aliases)

    try do
      scan_repr_idents(number_helpers())
    after
      Process.delete(:py_repr_alias)
    end
  end

  # Exact integer arithmetic. `float` only reads a host float64 and checks
  # that a fraction's shortest decimal round-trips. `type is` rejects bool.
  defp number_helpers do
    i = al("int")
    s = al("str")
    f = al("float")
    n = al("len")

    """
    def muro_repr_decode_num(value, path, table, wire, scale, maxn, signed):
        got = muro_repr_take_num(value, wire, scale)
        if "error" in got:
            return {"error": {"path": path, "reason": {"k": got["error"], "value": value}}}
        if got["sign"] == "neg" and not signed:
            return {"error": {"path": path, "reason": {"k": "negative_integer", "value": value}}}
        if maxn is not None and got["mag"] > maxn:
            return {"error": {"path": path, "reason": {"k": "nat_too_large", "value": value}}}
        if wire == "dec" and not muro_repr_exact_dec(got["mag"], scale):
            return {"error": {"path": path, "reason": {"k": "not_exact_decimal", "value": value}}}
        if signed:
            return {"ok": {"sign": got["sign"], "mag": got["mag"], "table": table}}
        return {"ok": {"value": got["mag"], "table": table}}

    def muro_repr_decode_signed(value, path, table, neg, pos, wire, scale, maxn):
        step = muro_repr_decode_num(value, path, table, wire, scale, maxn, True)
        if "error" in step:
            return step
        sign = step["ok"]["sign"]
        mag = step["ok"]["mag"]
        tag = neg if sign == "neg" else pos
        return {"ok": {"value": (tag, mag), "table": step["ok"]["table"]}}

    def muro_repr_encode_num(sign, mag, wire, scale):
        if #{ty()}(mag) is not #{i} or mag < 0:
            return {"error": {"path": [], "reason": {"k": "bad_value", "value": mag}}}
        if mag == 0:
            sign = "pos"
        if wire == "int":
            return {"ok": muro_repr_signed_int(sign, mag)}
        if wire == "str":
            return {"ok": muro_repr_signed_text(sign, muro_repr_digits_text(mag))}
        if wire == "dec_str":
            return {"ok": muro_repr_signed_text(sign, muro_repr_fixed_text(mag, scale))}
        if wire == "dec":
            text = muro_repr_shortest_text(mag, scale)
            if "." in text:
                if not muro_repr_exact_dec(mag, scale):
                    return {"error": {"path": [], "reason": {"k": "not_exact_decimal", "value": mag}}}
                host = #{f}(muro_repr_signed_text(sign, text))
                if not muro_repr_finite(host):
                    return {"error": {"path": [], "reason": {"k": "not_exact_decimal", "value": mag}}}
                return {"ok": host}
            return {"ok": muro_repr_signed_int(sign, muro_repr_digits_int(text))}
        return {"error": {"path": [], "reason": {"k": "bad_value", "value": mag}}}

    def muro_repr_encode_signed_value(value, neg, pos, wire, scale):
        if muro_repr_is_ctor(value, neg, 1):
            mag = muro_repr_field(value, 0)
            if #{ty()}(mag) is #{i} and mag >= 0:
                return muro_repr_encode_num("neg", mag, wire, scale)
        if muro_repr_is_ctor(value, pos, 1):
            mag = muro_repr_field(value, 0)
            if #{ty()}(mag) is #{i} and mag >= 0:
                return muro_repr_encode_num("pos", mag, wire, scale)
        return {"error": {"path": [], "reason": {"k": "bad_value", "value": value}}}

    def muro_repr_take_num(value, wire, scale):
        if wire == "int":
            return muro_repr_take_int(value)
        if wire == "str":
            return muro_repr_take_int_string(value)
        if wire == "dec" or wire == "dec_str":
            return muro_repr_take_dec(value, wire, scale)
        return {"error": "not_integer"}

    def muro_repr_take_int(value):
        kind = #{ty()}(value)
        if kind is #{al("bool")}:
            return {"error": "not_integer"}
        if kind is #{i}:
            if value < 0:
                return {"ok": True, "sign": "neg", "mag": -value}
            return {"ok": True, "sign": "pos", "mag": value}
        if kind is #{f} and value == 0.0:
            return {"ok": True, "sign": "pos", "mag": 0}
        return {"error": "not_integer"}

    def muro_repr_take_int_string(value):
        if #{ty()}(value) is not #{s}:
            return {"error": "not_integer_string"}
        parts = muro_repr_split_sign(value)
        if parts is None or parts["body"] == "" or not muro_repr_num_digits(parts["body"]):
            return {"error": "not_integer_string"}
        mag = muro_repr_digits_int(parts["body"])
        return {"ok": True, "sign": muro_repr_sign_of(parts["sign"], mag), "mag": mag}

    def muro_repr_take_dec(value, wire, scale):
        kind = #{ty()}(value)
        if kind is #{s}:
            return muro_repr_user_dec(value, scale)
        if wire == "dec_str":
            return {"error": "not_decimal"}
        if kind is #{al("bool")}:
            return {"error": "not_decimal"}
        if kind is #{i}:
            if value < 0:
                mag = (-value) * muro_repr_pow10(scale)
                return {"ok": True, "sign": muro_repr_sign_of("neg", mag), "mag": mag}
            mag = value * muro_repr_pow10(scale)
            return {"ok": True, "sign": "pos", "mag": mag}
        if kind is #{f}:
            return muro_repr_take_float(value, scale)
        return {"error": "not_decimal"}

    def muro_repr_take_float(value, scale):
        if #{ty()}(value) is not #{f} or not muro_repr_finite(value):
            return {"error": "not_decimal"}
        parsed = muro_repr_parse_host(#{s}(value))
        if parsed is None:
            return {"error": "not_decimal"}
        if #{n}(parsed["frac"]) > scale:
            return {"error": "too_many_decimal_places"}
        mag = muro_repr_scaled(parsed["int"], parsed["frac"], scale)
        return {"ok": True, "sign": muro_repr_sign_of(parsed["sign"], mag), "mag": mag}

    def muro_repr_finite(value):
        inf = #{f}("inf")
        return value == value and value < inf and value > -inf

    def muro_repr_split_sign(text):
        if text == "" or text == "-" or text.startswith("+"):
            return None
        if text.startswith("-"):
            return {"sign": "neg", "body": text[1:]}
        return {"sign": "pos", "body": text}

    def muro_repr_sign_of(sign, mag):
        if mag == 0:
            return "pos"
        return sign

    def muro_repr_num_digits(text):
        if text == "":
            return False
        i = 0
        size = #{n}(text)
        while i < size:
            c = text[i]
            if c < "0" or c > "9":
                return False
            i += 1
        return True

    def muro_repr_user_dec(text, scale):
        parts = muro_repr_split_sign(text)
        if parts is None:
            return {"error": "not_decimal"}
        body = muro_repr_dec_body(parts["body"])
        if body is None:
            return {"error": "not_decimal"}
        if #{n}(body["frac"]) > scale:
            return {"error": "too_many_decimal_places"}
        mag = muro_repr_scaled(body["int"], body["frac"], scale)
        return {"ok": True, "sign": muro_repr_sign_of(parts["sign"], mag), "mag": mag}

    def muro_repr_dec_body(body):
        i = 0
        size = #{n}(body)
        while i < size and body[i] >= "0" and body[i] <= "9":
            i += 1
        if i == 0:
            return None
        int_digits = body[:i]
        rest = body[i:]
        if rest == "":
            return {"int": int_digits, "frac": ""}
        if #{n}(rest) < 2 or rest[0] != ".":
            return None
        frac = rest[1:]
        if not muro_repr_num_digits(frac):
            return None
        return {"int": int_digits, "frac": frac}

    def muro_repr_scaled(int_digits, frac_digits, scale):
        pad = scale - #{n}(frac_digits)
        if pad < 0:
            pad = 0
        return muro_repr_digits_int(int_digits + frac_digits + ("0" * pad))

    def muro_repr_pow10(count):
        p = 1
        i = 0
        while i < count:
            p *= 10
            i += 1
        return p

    def muro_repr_parse_host(text):
        parts = muro_repr_split_sign(text)
        if parts is None:
            return None
        split = muro_repr_split_exp(parts["body"])
        body = muro_repr_dec_body(split["sig"])
        if body is None:
            return None
        exp = muro_repr_exp_int(split["exp"])
        if exp is None:
            return None
        shifted = muro_repr_shift_point(body["int"], body["frac"], exp)
        trimmed = muro_repr_trim_dec(shifted["int"], shifted["frac"])
        sign = parts["sign"]
        if trimmed["int"] == "0" and trimmed["frac"] == "":
            sign = "pos"
        return {"sign": sign, "int": trimmed["int"], "frac": trimmed["frac"]}

    def muro_repr_split_exp(body):
        i = 0
        size = #{n}(body)
        while i < size:
            c = body[i]
            if c == "e" or c == "E":
                return {"sig": body[:i], "exp": body[i + 1:]}
            i += 1
        return {"sig": body, "exp": ""}

    def muro_repr_exp_int(exp):
        if exp == "":
            return 0
        sign = 1
        rest = exp
        if exp[0] == "+" or exp[0] == "-":
            if exp[0] == "-":
                sign = -1
            rest = exp[1:]
        if not muro_repr_num_digits(rest):
            return None
        return sign * #{i}(rest)

    def muro_repr_shift_point(int_digits, frac_digits, exp):
        digits = int_digits + frac_digits
        point = #{n}(int_digits) + exp
        size = #{n}(digits)
        if point >= size:
            return {"int": digits + ("0" * (point - size)), "frac": ""}
        if point <= 0:
            return {"int": "0", "frac": ("0" * (-point)) + digits}
        return {"int": digits[:point], "frac": digits[point:]}

    def muro_repr_trim_dec(int_digits, frac_digits):
        int_digits = int_digits.lstrip("0")
        if int_digits == "":
            int_digits = "0"
        return {"int": int_digits, "frac": frac_digits.rstrip("0")}

    def muro_repr_exact_dec(mag, scale):
        text = muro_repr_shortest_text(mag, scale)
        if "." not in text:
            return True
        host = #{f}(text)
        if not muro_repr_finite(host):
            return False
        return muro_repr_norm_text(text) == muro_repr_norm_text(#{s}(host))

    def muro_repr_norm_text(text):
        parsed = muro_repr_parse_host(text)
        if parsed is None:
            return text
        if parsed["frac"] == "":
            return parsed["int"]
        return parsed["int"] + "." + parsed["frac"]

    def muro_repr_shortest_text(mag, scale):
        if scale == 0:
            return muro_repr_digits_text(mag)
        fixed = muro_repr_fixed_text(mag, scale)
        dot = fixed.rfind(".")
        frac = fixed[dot + 1:].rstrip("0")
        if frac == "":
            return fixed[:dot]
        return fixed[:dot] + "." + frac

    def muro_repr_fixed_text(mag, scale):
        digits = muro_repr_digits_text(mag)
        while #{n}(digits) < scale + 1:
            digits = "0" + digits
        cut = #{n}(digits) - scale
        return digits[:cut] + "." + digits[cut:]

    # Python 3.11 and later refuse int() on a decimal string, and str() on
    # an int, past 4,300 digits by default. Long digit strings are converted
    # in 1,000-digit chunks, so the global limit is left alone.
    def muro_repr_digits_int(text):
        text = text.lstrip("0")
        if text == "":
            return 0
        size = #{n}(text)
        if size <= 4000:
            return #{i}(text)
        acc = 0
        start = 0
        while start < size:
            chunk = text[start:start + 1000]
            acc = acc * muro_repr_pow10(#{n}(chunk)) + #{i}(chunk)
            start += 1000
        return acc

    def muro_repr_digits_text(mag):
        if mag.bit_length() < 13000:
            return #{s}(mag)
        base = muro_repr_pow10(1000)
        parts = []
        while mag >= base:
            rest = mag // base
            chunk = #{s}(mag - rest * base)
            while #{n}(chunk) < 1000:
                chunk = "0" + chunk
            parts.append(chunk)
            mag = rest
        text = #{s}(mag)
        i = #{n}(parts)
        while i > 0:
            i -= 1
            text += parts[i]
        return text

    def muro_repr_signed_int(sign, mag):
        if sign == "neg":
            return -mag
        return mag

    def muro_repr_signed_text(sign, text):
        if sign == "neg":
            return "-" + text
        return text
    """
    |> String.trim()
  end

  defp shape_feats(plans) do
    Enum.reduce(plans, MapSet.new(), fn {_, codec}, acc -> shape_walk(codec, acc) end)
  end

  defp shape_walk({:timestamp}, acc), do: MapSet.put(acc, :timestamp)

  defp shape_walk({:timestamp_minutes}, acc) do
    acc |> MapSet.put(:timestamp) |> MapSet.put(:minutes)
  end

  defp shape_walk({:integer_string}, acc), do: MapSet.put(acc, :integer_string)

  defp shape_walk({:interned, :nat, _}, acc) do
    acc |> MapSet.put(:interned) |> MapSet.put(:interned_nat)
  end

  defp shape_walk({:interned, {:bin, _, _, _}, _}, acc) do
    acc |> MapSet.put(:interned) |> MapSet.put(:interned_bin)
  end

  defp shape_walk({:list, _, _, el}, acc), do: shape_walk(el, acc)
  defp shape_walk({:nullable, _, _, el}, acc), do: shape_walk(el, acc)
  defp shape_walk({:wrap, _, el}, acc), do: shape_walk(el, acc)
  defp shape_walk({:unwrap, _, el}, acc), do: shape_walk(el, acc)
  defp shape_walk({:else, inner, _}, acc), do: shape_walk(inner, acc)
  defp shape_walk({:signed_num, _, _, inner}, acc), do: shape_walk(inner, acc)

  defp shape_walk({:tuple, _, comps}, acc), do: Enum.reduce(comps, acc, &shape_part/2)
  defp shape_walk({:map, _, _, entries}, acc), do: Enum.reduce(entries, acc, &shape_part/2)
  defp shape_walk({:choice, arms}, acc), do: Enum.reduce(arms, acc, &shape_walk/2)
  defp shape_walk(_, acc), do: acc

  defp shape_part({:field, codec}, acc), do: shape_walk(codec, acc)
  defp shape_part({:field, _, codec}, acc), do: shape_walk(codec, acc)
  defp shape_part({:opt, _, _, _, codec, _}, acc), do: shape_walk(codec, acc)
  defp shape_part(_, acc), do: acc

  # Only a book that uses the shape carries these helpers.
  defp shape_helpers(feats) do
    [
      if(MapSet.member?(feats, :timestamp), do: timestamp_helpers()),
      if(MapSet.member?(feats, :minutes), do: minutes_helpers()),
      if(MapSet.member?(feats, :integer_string), do: integer_string_helpers()),
      if(MapSet.member?(feats, :interned), do: interned_helpers(feats))
    ]
    |> Enum.reject(&is_nil/1)
    |> Enum.join("\n\n")
  end

  # 253402300799 is 9999-12-31T23:59:59Z. A fraction is kept only when every
  # digit is 0. The parser is written out so the module does not import re.
  defp timestamp_helpers do
    i = al("int")
    s = al("str")
    n = al("len")

    """
    muro_repr_timestamp_max = 253402300799

    def muro_repr_decode_timestamp(value, path, table):
        if #{ty()}(value) is not #{s}:
            return {"error": {"path": path, "reason": {"k": "not_timestamp", "value": value}}}
        got = muro_repr_parse_timestamp(value)
        if got is None:
            return {"error": {"path": path, "reason": {"k": "not_timestamp", "value": value}}}
        return {"ok": {"value": got, "table": table}}

    def muro_repr_encode_timestamp(value):
        if #{ty()}(value) is not #{i} or value < 0 or value > muro_repr_timestamp_max:
            return {"error": {"path": [], "reason": {"k": "bad_value", "value": value}}}
        return {"ok": muro_repr_format_timestamp(value)}

    def muro_repr_parse_timestamp(text):
        if #{ty()}(text) is not #{s} or #{n}(text) < 20:
            return None
        if not muro_repr_digits_at(text, 0, 4):
            return None
        if text[4] != "-" or text[7] != "-" or text[10] != "T":
            return None
        if text[13] != ":" or text[16] != ":":
            return None
        if not muro_repr_digits_at(text, 5, 2):
            return None
        if not muro_repr_digits_at(text, 8, 2):
            return None
        if not muro_repr_digits_at(text, 11, 2):
            return None
        if not muro_repr_digits_at(text, 14, 2):
            return None
        if not muro_repr_digits_at(text, 17, 2):
            return None
        y = #{i}(text[0:4])
        mo = #{i}(text[5:7])
        d = #{i}(text[8:10])
        h = #{i}(text[11:13])
        mi = #{i}(text[14:16])
        sec = #{i}(text[17:19])
        i = 19
        size = #{n}(text)
        if i < size and text[i] == ".":
            i += 1
            if i >= size or text[i] < "0" or text[i] > "9":
                return None
            while i < size and text[i] >= "0" and text[i] <= "9":
                if text[i] != "0":
                    return None
                i += 1
        off = muro_repr_offset(text[i:])
        if off is None:
            return None
        if h > 23 or mi > 59 or sec > 59:
            return None
        if not muro_repr_valid_date(y, mo, d):
            return None
        utc = muro_repr_civil_seconds(y, mo, d, h, mi, sec) - off
        if utc < 0 or utc > muro_repr_timestamp_max:
            return None
        return utc

    def muro_repr_offset(text):
        if text == "Z" or text == "z":
            return 0
        if #{n}(text) != 6:
            return None
        sign = text[0]
        if sign != "+" and sign != "-":
            return None
        if text[3] != ":":
            return None
        if not muro_repr_digits_at(text, 1, 2) or not muro_repr_digits_at(text, 4, 2):
            return None
        hh = #{i}(text[1:3])
        mm = #{i}(text[4:6])
        if hh > 23 or mm > 59:
            return None
        secs = hh * 3600 + mm * 60
        if sign == "+":
            return secs
        return -secs

    def muro_repr_digits_at(text, start, count):
        if start < 0 or start + count > #{n}(text):
            return False
        i = start
        end = start + count
        while i < end:
            c = text[i]
            if c < "0" or c > "9":
                return False
            i += 1
        return True

    def muro_repr_valid_date(y, m, d):
        if m < 1 or m > 12 or d < 1:
            return False
        leap = (y % 4 == 0 and y % 100 != 0) or (y % 400 == 0)
        if m == 2:
            last = 29 if leap else 28
        elif m == 4 or m == 6 or m == 9 or m == 11:
            last = 30
        else:
            last = 31
        return d <= last

    def muro_repr_days_from_civil(y, m, d):
        yy = y
        if m <= 2:
            yy -= 1
        era = yy // 400
        yoe = yy - era * 400
        if m > 2:
            mp = m - 3
        else:
            mp = m + 9
        doy = (153 * mp + 2) // 5 + d - 1
        doe = yoe * 365 + yoe // 4 - yoe // 100 + doy
        return era * 146097 + doe - 719468

    def muro_repr_civil_from_days(days):
        z = days + 719468
        era = z // 146097
        doe = z - era * 146097
        yoe = (doe - doe // 1460 + doe // 36524 - doe // 146096) // 365
        y = yoe + era * 400
        doy = doe - (365 * yoe + yoe // 4 - yoe // 100)
        mp = (5 * doy + 2) // 153
        d = doy - (153 * mp + 2) // 5 + 1
        if mp < 10:
            m = mp + 3
        else:
            m = mp - 9
        if m <= 2:
            y += 1
        return (y, m, d)

    def muro_repr_civil_seconds(y, m, d, h, mi, s):
        return muro_repr_days_from_civil(y, m, d) * 86400 + h * 3600 + mi * 60 + s

    def muro_repr_format_timestamp(utc):
        days = utc // 86400
        rem = utc % 86400
        h = rem // 3600
        rem = rem % 3600
        mi = rem // 60
        sec = rem % 60
        y, m, d = muro_repr_civil_from_days(days)
        return muro_repr_pad(y, 4) + "-" + muro_repr_pad(m, 2) + "-" + muro_repr_pad(d, 2) + "T" + muro_repr_pad(h, 2) + ":" + muro_repr_pad(mi, 2) + ":" + muro_repr_pad(sec, 2) + "Z"

    def muro_repr_pad(num, width):
        text = #{s}(num)
        while #{n}(text) < width:
            text = "0" + text
        return text
    """
    |> String.trim()
  end

  defp minutes_helpers do
    i = al("int")

    """
    def muro_repr_decode_timestamp_minutes(value, path, table):
        step = muro_repr_decode_timestamp(value, path, table)
        if "error" in step:
            return step
        n = step["ok"]["value"]
        if n % 60 != 0:
            return {"error": {"path": path, "reason": {"k": "not_timestamp", "value": value}}}
        return {"ok": {"value": n // 60, "table": step["ok"]["table"]}}

    def muro_repr_encode_timestamp_minutes(value):
        if #{ty()}(value) is not #{i} or value < 0:
            return {"error": {"path": [], "reason": {"k": "bad_value", "value": value}}}
        return muro_repr_encode_timestamp(value * 60)
    """
    |> String.trim()
  end

  # Digits only: no sign and no leading "+". The decode cap is muro_repr_nat_max.
  # Encode writes the canonical digits and does not apply that cap. Long digit
  # strings are not passed to int() or str() whole, past the 4,300 digit guard.
  defp integer_string_helpers do
    i = al("int")
    s = al("str")
    n = al("len")

    """
    def muro_repr_decode_integer_string(value, path, table):
        if #{ty()}(value) is not #{s} or not muro_repr_integer_digits(value):
            return {"error": {"path": path, "reason": {"k": "not_integer_string", "value": value}}}
        text = value.lstrip("0")
        cap = #{s}(muro_repr_nat_max)
        if text == "":
            got = 0
        elif #{n}(text) > #{n}(cap) or (#{n}(text) == #{n}(cap) and text > cap):
            return {"error": {"path": path, "reason": {"k": "nat_too_large", "value": value}}}
        else:
            got = #{i}(text)
        return {"ok": {"value": got, "table": table}}

    def muro_repr_encode_integer_string(value):
        if #{ty()}(value) is not #{i} or value < 0:
            return {"error": {"path": [], "reason": {"k": "bad_value", "value": value}}}
        return {"ok": muro_repr_integer_text(value)}

    def muro_repr_integer_digits(value):
        if #{n}(value) == 0:
            return False
        i = 0
        size = #{n}(value)
        while i < size:
            c = value[i]
            if c < "0" or c > "9":
                return False
            i += 1
        return True

    def muro_repr_integer_text(mag):
        if mag.bit_length() < 13000:
            return #{s}(mag)
        base = 10 ** 1000
        parts = []
        while mag >= base:
            rest = mag // base
            chunk = #{s}(mag - rest * base)
            while #{n}(chunk) < 1000:
                chunk = "0" + chunk
            parts.append(chunk)
            mag = rest
        text = #{s}(mag)
        i = #{n}(parts)
        while i > 0:
            i -= 1
            text += parts[i]
        return text
    """
    |> String.trim()
  end

  # One private copy per public decode. The mark is not a key of the table:
  # table_check rejects any key besides by_name and by_index.
  defp interned_helpers(feats) do
    nat? = MapSet.member?(feats, :interned_nat)
    bin? = MapSet.member?(feats, :interned_bin)
    i = al("int")
    s = al("str")
    n = al("len")
    d = al("dict")
    j = al("json")

    """
    muro_repr_borrow = 0
    muro_repr_owned_borrow = -1
    muro_repr_owned_table = None
    muro_repr_owned_size = 0

    def muro_repr_borrow_begin():
        global muro_repr_borrow
        muro_repr_borrow += 1

    def muro_repr_table_copy(table):
        return {"by_name": #{d}(table["by_name"]), "by_index": #{d}(table["by_index"])}

    def muro_repr_string_ok(value):
        if #{ty()}(value) is not #{s}:
            return False
        i = 0
        size = #{n}(value)
        while i < size:
            c = value[i]
            if c >= "\\ud800" and c <= "\\udfff":
                return False
            i += 1
        return True

    def muro_repr_decode_interned(value, path, table, kind, reserved):
        if (not muro_repr_string_ok(value)) or value in reserved:
            return {"error": {"path": path, "reason": {"k": "not_string", "value": value}}}
        return muro_repr_intern_index(value, path, table, kind)

    def muro_repr_intern_index(name, path, table, kind):
        global muro_repr_owned_borrow, muro_repr_owned_table, muro_repr_owned_size
        by_name = table["by_name"]
        if name in by_name:
            i = by_name[name]
            if #{ty()}(i) is not #{i}:
                return {"error": {"path": path, "reason": {"k": "bad_value", "value": i}}}
            return {"ok": {"value": muro_repr_name_term(i, kind), "table": table}}
        if muro_repr_owned_table is not table or muro_repr_owned_borrow != muro_repr_borrow:
            table = muro_repr_table_copy(table)
            muro_repr_owned_table = table
            muro_repr_owned_borrow = muro_repr_borrow
            muro_repr_owned_size = #{n}(table["by_name"])
        i = muro_repr_owned_size
        if i > muro_repr_nat_max:
            return {"error": {"path": path, "reason": {"k": "too_many_names", "max": muro_repr_nat_max}}}
        table["by_name"][name] = i
        table["by_index"][muro_repr_index_text(i)] = name
        muro_repr_owned_size = i + 1
        return {"ok": {"value": muro_repr_name_term(i, kind), "table": table}}

    #{name_term_py(nat?, bin?)}

    #{name_index_py(nat?, bin?)}

    def muro_repr_encode_interned(term, table, kind, reserved, fun):
        idx = muro_repr_name_index(term, kind)
        if "error" in idx:
            return idx
        i = idx["ok"]
        key = muro_repr_index_text(i)
        by_index = table["by_index"]
        if key not in by_index:
            message = fun + ": no name for index " + key
            return {"error": {"path": [], "reason": {"k": "no_name", "index": i, "message": message}}}
        name = by_index[key]
        if name in reserved:
            if #{ty()}(name) is #{s}:
                shown = #{j}.dumps(name, ensure_ascii=False, separators=(",", ":"))
            else:
                shown = muro_repr_inspect(name)
            message = fun + ": name " + shown + " is reserved by a sibling constructor"
            return {"error": {"path": [], "reason": {"k": "reserved_name", "name": name, "message": message}}}
        return {"ok": name}

    def muro_repr_index_text(mag):
        if mag.bit_length() < 13000:
            return #{s}(mag)
        base = 10 ** 1000
        parts = []
        while mag >= base:
            rest = mag // base
            chunk = #{s}(mag - rest * base)
            while #{n}(chunk) < 1000:
                chunk = "0" + chunk
            parts.append(chunk)
            mag = rest
        text = #{s}(mag)
        i = #{n}(parts)
        while i > 0:
            i -= 1
            text += parts[i]
        return text
    #{if(bin?, do: bin_helpers_py(), else: "")}
    """
    |> String.trim()
  end

  defp name_term_py(true, true) do
    """
    def muro_repr_name_term(i, kind):
        if kind == "nat":
            return i
        return muro_repr_bin_from(i, kind)
    """
    |> String.trim()
  end

  defp name_term_py(true, false) do
    """
    def muro_repr_name_term(i, kind):
        return i
    """
    |> String.trim()
  end

  defp name_term_py(false, true) do
    """
    def muro_repr_name_term(i, kind):
        return muro_repr_bin_from(i, kind)
    """
    |> String.trim()
  end

  defp name_index_py(true, true) do
    i = al("int")

    """
    def muro_repr_name_index(term, kind):
        if kind == "nat":
            if #{ty()}(term) is not #{i} or term < 0:
                return {"error": {"path": [], "reason": {"k": "bad_value", "value": term}}}
            return {"ok": term}
        return muro_repr_bin_index(term, kind)
    """
    |> String.trim()
  end

  defp name_index_py(true, false) do
    i = al("int")

    """
    def muro_repr_name_index(term, kind):
        if #{ty()}(term) is not #{i} or term < 0:
            return {"error": {"path": [], "reason": {"k": "bad_value", "value": term}}}
        return {"ok": term}
    """
    |> String.trim()
  end

  defp name_index_py(false, true) do
    """
    def muro_repr_name_index(term, kind):
        return muro_repr_bin_index(term, kind)
    """
    |> String.trim()
  end

  defp bin_helpers_py do
    """
    def muro_repr_bin_from(i, kind):
        if i == 0:
            return kind["z"]
        digits = []
        n = i
        while n > 0:
            if n % 2 == 1:
                digits.append(kind["d1"])
                n = (n - 1) // 2
            else:
                digits.append(kind["d2"])
                n = (n - 2) // 2
        acc = kind["z"]
        k = #{al("len")}(digits) - 1
        while k >= 0:
            acc = (digits[k], acc)
            k -= 1
        return acc

    def muro_repr_bin_index(term, kind):
        digits = []
        cur = term
        while True:
            if muro_repr_is_ctor(cur, kind["z"], 0):
                break
            if muro_repr_is_ctor(cur, kind["d1"], 1):
                digits.append(1)
                cur = muro_repr_field(cur, 0)
                continue
            if muro_repr_is_ctor(cur, kind["d2"], 1):
                digits.append(2)
                cur = muro_repr_field(cur, 0)
                continue
            return {"error": {"path": [], "reason": {"k": "bad_value", "value": term}}}
        digits.reverse()
        acc = 0
        for digit in digits:
            acc = acc * 2 + digit
        return {"ok": acc}
    """
    |> String.trim()
  end
end
