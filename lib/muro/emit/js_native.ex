defmodule Muro.Emit.JS.Native do
  @moduledoc false

  # Host wrappers beside the run image. `plus` stays the image export.
  # `plus__js` takes and returns JavaScript values and calls `plus`.
  # A `repr` is the boundary for that type. A book with no `repr` still
  # wraps `Nat`, declared `Bool`, `List`, kernel `String`, and a `Name`
  # whose constructors are `nobits`, `bit0`, and `bit1`.
  #
  # A wrapper is omitted when the declaration cannot name the host shape:
  # an opaque type, a function, a stream, a session stepper, an erased
  # value parameter, a `repr` wire this file cannot spell, or a name that
  # is already bound in the module. Nothing is typed as `unknown`.
  # A bad host value throws `TypeError`. The image export is unchanged.

  alias Muro.Emit
  alias Muro.Emit.JS
  alias Muro.Repr

  @order ~w(
    unwrap string_ok nat_in nat_out bool_in bool_out str_in str_out
    name_in name_out list_in list_out pair_in pair_out opt_in opt_out
    unit atom bytes word wbool id dec enc
  )a

  @doc false
  def render(book, compiled, types, taken)
      when is_list(book) and is_list(compiled) and is_map(types) and is_struct(taken, MapSet) do
    case Repr.plans(book, Emit.elixir_names(book)) do
      {:ok, plans} -> {:ok, build(book, compiled, types, taken, plans)}
      {:error, msg} -> {:error, msg}
    end
  end

  defp build(book, compiled, types, taken, plans) do
    ctx = %{
      book: book,
      types: types,
      reprs: Map.new(plans, fn {d, codec} -> {d.name, codec} end),
      snakes: Map.new(plans, fn {d, _} -> {d.name, Repr.snake_ident(d.name)} end),
      by_snake: Map.new(plans, fn {d, codec} -> {Repr.snake_ident(d.name), codec} end)
    }

    wrappers =
      Enum.flat_map(compiled, fn rec ->
        case wrapper(rec, ctx, taken) do
          :skip -> []
          {:ok, w} -> [w]
        end
      end)

    case wrappers do
      [] ->
        nil

      _ ->
        needed =
          Enum.reduce(wrappers, MapSet.new([:unwrap]), fn w, acc ->
            MapSet.union(acc, w.needs)
          end)

        helper_names = MapSet.new(Enum.map(needed, &hname/1))

        if MapSet.disjoint?(helper_names, taken) do
          helpers =
            @order
            |> Enum.filter(&MapSet.member?(needed, &1))
            |> Enum.map_join("\n\n", &helper/1)

          %{
            source:
              [header(), helpers, Enum.map_join(wrappers, "\n\n", & &1.source)]
              |> Enum.reject(&(&1 == ""))
              |> Enum.join("\n\n"),
            dts: [dts_header(), Enum.map_join(wrappers, "\n", & &1.dts)] |> Enum.join("\n\n"),
            names: Enum.map(wrappers, & &1.name),
            clauses: Enum.map(wrappers, & &1.clause)
          }
        else
          nil
        end
    end
  end

  defp wrapper(rec, ctx, taken) do
    js = rec.name <> "__js"

    cond do
      generated?(rec) or rec.fun.export != true ->
        :skip

      MapSet.member?(taken, js) ->
        :skip

      true ->
        case JS.host_sig(ctx.book, rec.fun, ctx.types) do
          nil -> :skip
          %{erased: true} -> :skip
          sig -> assemble(rec, js, sig, ctx)
        end
    end
  end

  defp assemble(rec, js, sig, ctx) do
    ctx = Map.put(ctx, :tyvars, Map.new(sig.generics))

    with {:ok, inputs} <- classes(sig.lays, ctx),
         {:ok, _in_c, out_c, ret} <- classify(sig.ret, ctx) do
      convs = Enum.map(inputs, fn {:ok, i, _o, _t} -> i end)
      types = Enum.map(inputs, fn {:ok, _i, _o, t} -> render_wire(t) end)
      params = rec.params
      locals = locals(length(params), uses_repr?(convs) or uses_repr?(out_c))
      param_names = Enum.map(params, fn {_src, rn, _lay} -> rn end)

      if length(params) == length(sig.lays) and disjoint?(locals, param_names) do
        table? = uses_repr?(convs) or uses_repr?(out_c)
        needs = Enum.reduce([out_c | convs], MapSet.new(), &needs/2)

        {:ok,
         %{
           name: js,
           source: fun_text(js, rec.name, params, convs, out_c, table?),
           dts: dts_fun(js, params, types, render_wire(ret), sig.generics),
           clause: "export function #{js}(#{arg_names(params)})",
           needs: needs
         }}
      else
        :skip
      end
    else
      :error -> :skip
    end
  end

  defp classes(lays, ctx) do
    Enum.reduce_while(lays, {:ok, []}, fn lay, {:ok, acc} ->
      case classify(lay, ctx) do
        {:ok, _, _, _} = one -> {:cont, {:ok, acc ++ [one]}}
        :error -> {:halt, :error}
      end
    end)
  end

  defp locals(0, table?), do: ["muro__js_ret", "muro__js_out"] ++ table_local(table?)

  defp locals(n, table?) when n > 0 do
    ["muro__js_ret", "muro__js_out"] ++
      table_local(table?) ++ Enum.map(0..(n - 1), &"muro__js_#{&1}")
  end

  defp table_local(true), do: ["muro__js_t"]
  defp table_local(false), do: []

  defp disjoint?(locals, params), do: Enum.all?(locals, &(&1 not in params))

  defp generated?(rec), do: Map.get(rec.fun, :generated, false) == true

  # -- classification --------------------------------------------------------

  defp classify(:nat, ctx) do
    if Map.has_key?(ctx.reprs, "Nat") do
      repr_class("Nat", ctx)
    else
      {:ok, {:nat_in}, {:nat_out}, :nat}
    end
  end

  defp classify(:unit, _ctx), do: {:ok, {:unit}, {:unit}, :null}
  defp classify(:wbool, _ctx), do: {:ok, {:wbool}, {:wbool}, :bool}
  defp classify(k, _ctx) when k in [:u8, :u32, :u64, :i64], do: {:ok, {:word}, {:word}, :bigint}
  defp classify(:string, _ctx), do: {:ok, {:str_in}, {:str_out}, :string}
  defp classify(k, _ctx) when k in [:bytes, :slice], do: {:ok, {:bytes}, {:bytes}, :bytes}

  defp classify({:tyvar, name}, ctx) do
    case Map.get(ctx.tyvars, name) do
      spell when is_binary(spell) -> {:ok, {:id}, {:id}, {:var, spell}}
      _ -> :error
    end
  end

  defp classify({:pair, a, b}, ctx) do
    with {:ok, ai, ao, at} <- classify(a, ctx),
         {:ok, bi, bo, bt} <- classify(b, ctx) do
      {:ok, {:pair_in, ai, bi}, {:pair_out, ao, bo}, {:tuple, [at, bt]}}
    end
  end

  defp classify({:opt, a}, ctx) do
    with {:ok, i, o, t} <- classify(a, ctx) do
      wire =
        {:union,
         [
           {:obj, [{"k", :req, {:lit, "none"}}]},
           {:obj, [{"k", :req, {:lit, "some"}}, {"v", :req, t}]}
         ]}

      {:ok, {:opt_in, i}, {:opt_out, o}, wire}
    end
  end

  defp classify({:data, "Atom"}, ctx) do
    if data(ctx.book, "Atom"),
      do: classify_data("Atom", nil, ctx),
      else: {:ok, {:atom}, {:atom}, :string}
  end

  defp classify({:data, name}, ctx), do: classify_data(name, nil, ctx)
  defp classify({:data, name, args}, ctx), do: classify_data(name, args, ctx)
  defp classify(_lay, _ctx), do: :error

  defp classify_data(name, args, ctx) do
    cond do
      bare?(args) and Map.has_key?(ctx.reprs, name) -> repr_class(name, ctx)
      true -> builtin_data(name, args, ctx)
    end
  end

  defp bare?(nil), do: true
  defp bare?([]), do: true
  defp bare?(_), do: false

  defp repr_class(name, ctx) do
    snake = Map.fetch!(ctx.snakes, name)

    case wire(Map.fetch!(ctx.reprs, name), ctx.by_snake, MapSet.new()) do
      :error -> :error
      w -> {:ok, {:dec, snake}, {:enc, snake}, w}
    end
  end

  defp builtin_data("Bool", args, ctx) when args in [nil, []] do
    if bool_data?(data(ctx.book, "Bool")), do: {:ok, {:bool_in}, {:bool_out}, :bool}, else: :error
  end

  defp builtin_data("Name", args, ctx) when args in [nil, []] do
    case name_tags(data(ctx.book, "Name")) do
      {z, b0, b1} -> {:ok, {:name_in, z, b0, b1}, {:name_out, z, b0, b1}, :string}
      nil -> :error
    end
  end

  defp builtin_data("List", [elem], ctx) do
    case list_tags(data(ctx.book, "List")) do
      {nil_c, cons_c} ->
        with {:ok, i, o, t} <- classify(elem, ctx) do
          {:ok, {:list_in, nil_c, cons_c, i}, {:list_out, nil_c, cons_c, o}, {:list, t}}
        end

      nil ->
        :error
    end
  end

  defp builtin_data(_, _, _), do: :error

  defp bool_data?(nil), do: false

  defp bool_data?(data) do
    names = data.ctors |> Enum.map(& &1.name) |> Enum.sort()

    plain?(data) and names == ["false", "true"] and
      Enum.all?(data.ctors, &(ctor_fields(data, &1) == []))
  end

  defp name_tags(nil), do: nil

  defp name_tags(data) do
    if plain?(data) and length(data.ctors) == 3 do
      by = Map.new(data.ctors, fn c -> {c.name, ctor_fields(data, c)} end)

      with [] <- Map.get(by, "nobits"),
           [self0] <- Map.get(by, "bit0"),
           [self1] <- Map.get(by, "bit1"),
           true <- self_name?(self0) and self_name?(self1) do
        {"nobits", "bit0", "bit1"}
      else
        _ -> nil
      end
    end
  end

  defp self_name?(field), do: field in [{:ty, "Name"}, {:def, "Name"}, {:var, "Name"}]

  defp list_tags(nil), do: nil

  defp list_tags(data) do
    case Map.get(data, :params, []) do
      [{_, pname, _}] ->
        case Enum.map(data.ctors, fn c -> %{name: c.name, fields: ctor_fields(data, c)} end) do
          [%{name: n1, fields: []}, %{name: n2, fields: [a, b]}] ->
            if list_fields?(a, b, pname), do: {n1, n2}

          [%{name: n1, fields: [a, b]}, %{name: n2, fields: []}] ->
            if list_fields?(a, b, pname), do: {n2, n1}

          _ ->
            nil
        end

      _ ->
        nil
    end
  end

  defp list_fields?({:param, p}, {:app, head, {:param, p}}, p) do
    head in [{:ty, "List"}, {:def, "List"}, {:var, "List"}]
  end

  defp list_fields?(_, _, _), do: false

  defp plain?(data) do
    Map.get(data, :params, []) == [] and Map.get(data, :indices, []) == []
  end

  defp data(book, name) do
    Enum.find(book, &(Map.get(&1, :kind) == :data and &1.name == name))
  end

  defp ctor_fields(data, ctor) do
    pnames = Enum.map(Map.get(data, :params, []), fn {_, x, _} -> x end)
    {fields, _} = split_named(ctor.type, pnames)
    fields
  end

  defp split_named({:ann, t, _}, pnames), do: split_named(t, pnames)

  # Same skip as `Muro.Repr.split_named/2`: an erased proof on `cons`
  # must not stop `List` from being a host list.
  defp split_named({:pi, q, a, _, b}, pnames) do
    {fs, ret} = split_named(b, pnames)

    if q == :erased do
      {fs, ret}
    else
      {[norm_named(a, pnames) | fs], ret}
    end
  end

  defp split_named(ret, pnames), do: {[], norm_named(ret, pnames)}

  defp norm_named({:var, n}, pnames) when is_binary(n) do
    if n in pnames, do: {:param, n}, else: {:ty, n}
  end

  defp norm_named({:app, f, a}, pnames), do: {:app, norm_named(f, pnames), norm_named(a, pnames)}
  defp norm_named({:ann, t, _}, pnames), do: norm_named(t, pnames)
  defp norm_named(other, _pnames), do: other

  # -- repr wires ------------------------------------------------------------

  defp wire({:bool}, _plans, _seen), do: :bool
  defp wire({:nat}, _plans, _seen), do: :nat
  defp wire({:timestamp}, _plans, _seen), do: :string
  defp wire({:timestamp_minutes}, _plans, _seen), do: :string
  defp wire({:integer_string}, _plans, _seen), do: :string
  defp wire({:num, :int, _, _}, _plans, _seen), do: :nat
  defp wire({:num, :str, _, _}, _plans, _seen), do: :string
  defp wire({:num, :dec_str, _, _}, _plans, _seen), do: :string
  defp wire({:num, wire, _, _}, _plans, _seen) when wire in [:dec, :dec_round], do: :decimal
  defp wire({:signed_num, _, _, inner}, plans, seen), do: wire(inner, plans, seen)
  defp wire({:with_le, inner, _}, plans, seen), do: wire(inner, plans, seen)
  defp wire({:const, lit, _}, _plans, _seen), do: const_wire(lit)
  defp wire({:wrap, _, inner}, plans, seen), do: wire(inner, plans, seen)
  defp wire({:unwrap, _, inner}, plans, seen), do: wire(inner, plans, seen)
  defp wire({:else, inner, _}, plans, seen), do: wire(inner, plans, seen)
  defp wire({:interned, _, _}, _plans, _seen), do: :string

  defp wire({:call, fun}, plans, seen) do
    cond do
      MapSet.member?(seen, fun) -> :error
      codec = plans[fun] -> wire(codec, plans, MapSet.put(seen, fun))
      true -> :error
    end
  end

  defp wire({:tuple, _, comps}, plans, seen) do
    parts =
      Enum.map(comps, fn
        {:tag, lit} -> const_wire(lit)
        {:field, codec} -> wire(codec, plans, seen)
        _ -> :error
      end)

    if :error in parts, do: :error, else: {:tuple, parts}
  end

  defp wire({:map, true, _, _}, _plans, _seen), do: :error

  defp wire({:map, false, _, entries}, plans, seen) do
    fields = Enum.map(entries, &map_field(&1, plans, seen))
    if :error in fields, do: :error, else: {:obj, fields}
  end

  defp wire({:choice, arms}, plans, seen) do
    parts = Enum.map(arms, &wire(&1, plans, seen))
    if parts == [] or :error in parts, do: :error, else: {:union, parts}
  end

  defp wire({:list, _, _, el}, plans, seen) do
    case wire(el, plans, seen) do
      :error -> :error
      t -> {:list, t}
    end
  end

  defp wire({:nullable, _, _, el}, plans, seen) do
    case wire(el, plans, seen) do
      :error -> :error
      t -> {:union, [t, :null]}
    end
  end

  defp wire({:map_of, key, val, _}, plans, seen) do
    with kt when kt != :error <- wire(key, plans, seen),
         true <- stringish?(kt),
         vt when vt != :error <- wire(val, plans, seen) do
      {:index, vt}
    else
      _ -> :error
    end
  end

  defp wire(_codec, _plans, _seen), do: :error

  defp map_field({:tag, key, lit}, _plans, _seen) when is_binary(key) do
    case const_wire(lit) do
      :error -> :error
      t -> {key, :req, t}
    end
  end

  defp map_field({:field, key, codec}, plans, seen) when is_binary(key) do
    case wire(codec, plans, seen) do
      :error -> :error
      t -> {key, :req, t}
    end
  end

  defp map_field({:opt, key, _, _, codec, _}, plans, seen) when is_binary(key) do
    case wire(codec, plans, seen) do
      :error -> :error
      t -> {key, :opt, t}
    end
  end

  defp map_field(_, _, _), do: :error

  defp const_wire(nil), do: :null
  defp const_wire(text) when is_binary(text), do: {:lit, text}
  defp const_wire(_), do: :error

  defp stringish?(:string), do: true
  defp stringish?({:lit, _}), do: true
  defp stringish?({:union, arms}), do: arms != [] and Enum.all?(arms, &stringish?/1)
  defp stringish?(_), do: false

  # -- TypeScript ------------------------------------------------------------

  defp render_wire(:bool), do: "boolean"
  defp render_wire(:nat), do: "number | bigint"
  defp render_wire(:decimal), do: "number | bigint | string"
  defp render_wire(:null), do: "null"
  defp render_wire(:string), do: "string"
  defp render_wire(:bigint), do: "bigint"
  defp render_wire(:bytes), do: "Uint8Array"
  defp render_wire({:var, name}), do: name
  defp render_wire({:lit, text}), do: js(text)

  defp render_wire({:tuple, xs}), do: "readonly [#{Enum.map_join(xs, ", ", &paren/1)}]"

  defp render_wire({:obj, fields}) do
    "{ #{Enum.map_join(fields, "; ", &render_field/1)} }"
  end

  defp render_wire({:union, xs}), do: Enum.map_join(xs, " | ", &paren/1)
  defp render_wire({:list, x}), do: "readonly #{paren(x)}[]"
  defp render_wire({:index, v}), do: "{ readonly [key: string]: #{paren(v)} }"

  defp render_field({key, :req, w}), do: "readonly #{prop(key)}: #{render_wire(w)}"
  defp render_field({key, :opt, w}), do: "readonly #{prop(key)}?: #{render_wire(w)}"

  defp paren(w) do
    text = render_wire(w)
    if simple?(w), do: text, else: "(" <> text <> ")"
  end

  defp simple?(:bool), do: true
  defp simple?(:null), do: true
  defp simple?(:string), do: true
  defp simple?(:bigint), do: true
  defp simple?(:bytes), do: true
  defp simple?({:var, _}), do: true
  defp simple?({:lit, _}), do: true
  defp simple?(_), do: false

  defp prop(key) do
    if Regex.match?(~r/^[A-Za-z_$][A-Za-z0-9_$]*$/, key), do: key, else: js(key)
  end

  defp dts_fun(name, params, types, ret, generics) do
    shown =
      params
      |> Enum.zip(types)
      |> Enum.map_join(", ", fn {{_src, rn, _lay}, ts} -> "#{rn}: #{ts}" end)

    "export function #{name}#{angle(generics)}(#{shown}): #{ret};"
  end

  defp angle([]), do: ""
  defp angle(pairs), do: "<" <> Enum.map_join(pairs, ", ", &elem(&1, 1)) <> ">"

  # -- JavaScript ------------------------------------------------------------

  defp fun_text(name, image, params, convs, out, table?) do
    {lines, table} =
      if table? do
        {["const muro__js_t = muro_repr_table_new();"], "muro__js_t"}
      else
        {[], "null"}
      end

    {lines, table} =
      params
      |> Enum.zip(convs)
      |> Enum.with_index()
      |> Enum.reduce({lines, table}, fn {{{_src, rn, _lay}, conv}, i}, {lines, table} ->
        step = "muro__js_#{i}"
        line = "const #{step} = muro__js_unwrap(#{js(name)}, #{call_conv(conv, rn, table)});"
        {lines ++ [line], step <> ".table"}
      end)

    call =
      params
      |> Enum.with_index()
      |> Enum.map_join(", ", fn {_, i} -> "muro__js_#{i}.value" end)

    lines =
      lines ++
        [
          "const muro__js_ret = #{image}(#{call});",
          "const muro__js_out = muro__js_unwrap(#{js(name)}, #{call_conv(out, "muro__js_ret", table)});",
          "return muro__js_out.value;"
        ]

    block("export function #{name}(#{arg_names(params)})", lines)
  end

  defp call_conv({:nat_in}, value, table), do: "muro__js_nat_in(#{value}, #{table})"
  defp call_conv({:nat_out}, value, table), do: "muro__js_nat_out(#{value}, #{table})"
  defp call_conv({:bool_in}, value, table), do: "muro__js_bool_in(#{value}, #{table})"
  defp call_conv({:bool_out}, value, table), do: "muro__js_bool_out(#{value}, #{table})"
  defp call_conv({:str_in}, value, table), do: "muro__js_str_in(#{value}, #{table})"
  defp call_conv({:str_out}, value, table), do: "muro__js_str_out(#{value}, #{table})"

  defp call_conv({:name_in, z, b0, b1}, value, table),
    do: "muro__js_name_in(#{value}, #{table}, #{tags(z, b0, b1)})"

  defp call_conv({:name_out, z, b0, b1}, value, table),
    do: "muro__js_name_out(#{value}, #{table}, #{tags(z, b0, b1)})"

  defp call_conv({:list_in, n, c, e}, value, table),
    do: "muro__js_list_in(#{value}, #{table}, #{js(n)}, #{js(c)}, #{fn_expr(e)})"

  defp call_conv({:list_out, n, c, e}, value, table),
    do: "muro__js_list_out(#{value}, #{table}, #{js(n)}, #{js(c)}, #{fn_expr(e)})"

  defp call_conv({:pair_in, a, b}, value, table),
    do: "muro__js_pair_in(#{value}, #{table}, #{fn_expr(a)}, #{fn_expr(b)})"

  defp call_conv({:pair_out, a, b}, value, table),
    do: "muro__js_pair_out(#{value}, #{table}, #{fn_expr(a)}, #{fn_expr(b)})"

  defp call_conv({:opt_in, e}, value, table),
    do: "muro__js_opt_in(#{value}, #{table}, #{fn_expr(e)})"

  defp call_conv({:opt_out, e}, value, table),
    do: "muro__js_opt_out(#{value}, #{table}, #{fn_expr(e)})"

  defp call_conv({:unit}, value, table), do: "muro__js_unit(#{value}, #{table})"
  defp call_conv({:atom}, value, table), do: "muro__js_atom(#{value}, #{table})"
  defp call_conv({:bytes}, value, table), do: "muro__js_bytes(#{value}, #{table})"
  defp call_conv({:word}, value, table), do: "muro__js_word(#{value}, #{table})"
  defp call_conv({:wbool}, value, table), do: "muro__js_wbool(#{value}, #{table})"
  defp call_conv({:id}, value, table), do: "muro__js_id(#{value}, #{table})"
  defp call_conv({:dec, fun}, value, table), do: "muro__js_dec(decode_#{fun}, #{value}, #{table})"
  defp call_conv({:enc, fun}, value, table), do: "muro__js_enc(encode_#{fun}, #{value}, #{table})"

  defp fn_expr({:nat_in}), do: "muro__js_nat_in"
  defp fn_expr({:nat_out}), do: "muro__js_nat_out"
  defp fn_expr({:bool_in}), do: "muro__js_bool_in"
  defp fn_expr({:bool_out}), do: "muro__js_bool_out"
  defp fn_expr({:str_in}), do: "muro__js_str_in"
  defp fn_expr({:str_out}), do: "muro__js_str_out"
  defp fn_expr({:unit}), do: "muro__js_unit"
  defp fn_expr({:atom}), do: "muro__js_atom"
  defp fn_expr({:bytes}), do: "muro__js_bytes"
  defp fn_expr({:word}), do: "muro__js_word"
  defp fn_expr({:wbool}), do: "muro__js_wbool"
  defp fn_expr({:id}), do: "muro__js_id"
  defp fn_expr(other), do: "(value, table) => " <> call_conv(other, "value", "table")

  defp tags(z, b0, b1), do: "{ z: #{js(z)}, b0: #{js(b0)}, b1: #{js(b1)} }"

  defp uses_repr?(convs) when is_list(convs), do: Enum.any?(convs, &uses_repr?/1)
  defp uses_repr?({:dec, _}), do: true
  defp uses_repr?({:enc, _}), do: true
  defp uses_repr?({:list_in, _, _, e}), do: uses_repr?(e)
  defp uses_repr?({:list_out, _, _, e}), do: uses_repr?(e)
  defp uses_repr?({:pair_in, a, b}), do: uses_repr?(a) or uses_repr?(b)
  defp uses_repr?({:pair_out, a, b}), do: uses_repr?(a) or uses_repr?(b)
  defp uses_repr?({:opt_in, e}), do: uses_repr?(e)
  defp uses_repr?({:opt_out, e}), do: uses_repr?(e)
  defp uses_repr?(_), do: false

  defp needs({:nat_in}, acc), do: MapSet.put(acc, :nat_in)
  defp needs({:nat_out}, acc), do: MapSet.put(acc, :nat_out)
  defp needs({:bool_in}, acc), do: MapSet.put(acc, :bool_in)
  defp needs({:bool_out}, acc), do: MapSet.put(acc, :bool_out)
  defp needs({:str_in}, acc), do: acc |> MapSet.put(:str_in) |> MapSet.put(:string_ok)
  defp needs({:str_out}, acc), do: acc |> MapSet.put(:str_out) |> MapSet.put(:string_ok)

  defp needs({:name_in, _, _, _}, acc), do: acc |> MapSet.put(:name_in) |> MapSet.put(:string_ok)

  defp needs({:name_out, _, _, _}, acc),
    do: acc |> MapSet.put(:name_out) |> MapSet.put(:string_ok)

  defp needs({:list_in, _, _, e}, acc), do: needs(e, MapSet.put(acc, :list_in))
  defp needs({:list_out, _, _, e}, acc), do: needs(e, MapSet.put(acc, :list_out))
  defp needs({:pair_in, a, b}, acc), do: needs(b, needs(a, MapSet.put(acc, :pair_in)))
  defp needs({:pair_out, a, b}, acc), do: needs(b, needs(a, MapSet.put(acc, :pair_out)))
  defp needs({:opt_in, e}, acc), do: needs(e, MapSet.put(acc, :opt_in))
  defp needs({:opt_out, e}, acc), do: needs(e, MapSet.put(acc, :opt_out))
  defp needs({:unit}, acc), do: MapSet.put(acc, :unit)
  defp needs({:atom}, acc), do: acc |> MapSet.put(:atom) |> MapSet.put(:string_ok)
  defp needs({:bytes}, acc), do: MapSet.put(acc, :bytes)
  defp needs({:word}, acc), do: MapSet.put(acc, :word)
  defp needs({:wbool}, acc), do: MapSet.put(acc, :wbool)
  defp needs({:id}, acc), do: MapSet.put(acc, :id)
  defp needs({:dec, _}, acc), do: MapSet.put(acc, :dec)
  defp needs({:enc, _}, acc), do: MapSet.put(acc, :enc)

  defp hname(:unwrap), do: "muro__js_unwrap"
  defp hname(:string_ok), do: "muro__js_string_ok"
  defp hname(:nat_in), do: "muro__js_nat_in"
  defp hname(:nat_out), do: "muro__js_nat_out"
  defp hname(:bool_in), do: "muro__js_bool_in"
  defp hname(:bool_out), do: "muro__js_bool_out"
  defp hname(:str_in), do: "muro__js_str_in"
  defp hname(:str_out), do: "muro__js_str_out"
  defp hname(:name_in), do: "muro__js_name_in"
  defp hname(:name_out), do: "muro__js_name_out"
  defp hname(:list_in), do: "muro__js_list_in"
  defp hname(:list_out), do: "muro__js_list_out"
  defp hname(:pair_in), do: "muro__js_pair_in"
  defp hname(:pair_out), do: "muro__js_pair_out"
  defp hname(:opt_in), do: "muro__js_opt_in"
  defp hname(:opt_out), do: "muro__js_opt_out"
  defp hname(:unit), do: "muro__js_unit"
  defp hname(:atom), do: "muro__js_atom"
  defp hname(:bytes), do: "muro__js_bytes"
  defp hname(:word), do: "muro__js_word"
  defp hname(:wbool), do: "muro__js_wbool"
  defp hname(:id), do: "muro__js_id"
  defp hname(:dec), do: "muro__js_dec"
  defp hname(:enc), do: "muro__js_enc"

  defp block(head, lines) do
    inner = Enum.map_join(lines, "\n", fn line -> "  " <> line end)
    head <> " {\n" <> inner <> "\n}"
  end

  defp arg_names(params), do: Enum.map_join(params, ", ", fn {_src, rn, _lay} -> rn end)

  defp header do
    """
    // JavaScript values.
    // A name__js function takes and returns host values and calls the image export of that name.
    // Nat is a number when it is an integer in 0..Number.MAX_SAFE_INTEGER, and a bigint when it is larger.
    // A number that is not an integer in that range is refused. A negative value is refused.
    // A bad shape throws TypeError.
    // The image exports above this line are unchanged.
    """
    |> String.trim()
  end

  defp dts_header do
    """
    // JavaScript values.
    // name__js is the host value boundary.
    // Nat is number | bigint. A number is an integer from 0 through Number.MAX_SAFE_INTEGER. A larger Nat is a bigint.
    // The image export above keeps the run image.
    """
    |> String.trim()
  end

  defp js(s) when is_binary(s) do
    body =
      s
      |> :unicode.characters_to_list()
      |> Enum.map_join(fn
        ?\\ -> "\\\\"
        ?" -> "\\\""
        ?\n -> "\\n"
        ?\r -> "\\r"
        0x2028 -> "\\u2028"
        0x2029 -> "\\u2029"
        n when n < 0x20 or n == 0x7F -> "\\u{" <> Integer.to_string(n, 16) <> "}"
        n -> <<n::utf8>>
      end)

    "\"" <> body <> "\""
  end

  defp helper(:unwrap) do
    """
    function muro__js_unwrap(name, step) {
      if (step && typeof step === "object" && Object.hasOwn(step, "ok")) return step.ok;
      const reason = step && step.error && step.error.reason;
      const k = reason && reason.k;
      throw new TypeError(name + ": " + (typeof k === "string" ? k : "bad_value"));
    }
    """
    |> String.trim()
  end

  defp helper(:string_ok) do
    """
    function muro__js_string_ok(value) {
      if (typeof value !== "string") return false;
      if (typeof value.isWellFormed === "function") return value.isWellFormed();
      for (let i = 0; i < value.length; i++) {
        const c = value.charCodeAt(i);
        if (c >= 0xD800 && c <= 0xDBFF) {
          const n = value.charCodeAt(i + 1);
          if (!(n >= 0xDC00 && n <= 0xDFFF)) return false;
          i++;
        } else if (c >= 0xDC00 && c <= 0xDFFF) {
          return false;
        }
      }
      return true;
    }
    """
    |> String.trim()
  end

  defp helper(:nat_in) do
    """
    function muro__js_nat_in(value, table) {
      if (typeof value === "bigint") {
        if (value < 0n) return { error: { reason: { k: "negative_integer" } } };
        return { ok: { value: value, table: table } };
      }
      if (typeof value === "number" && Number.isInteger(value) && Math.abs(value) <= Number.MAX_SAFE_INTEGER) {
        if (value < 0) return { error: { reason: { k: "negative_integer" } } };
        return { ok: { value: BigInt(value), table: table } };
      }
      return { error: { reason: { k: "not_integer" } } };
    }
    """
    |> String.trim()
  end

  defp helper(:nat_out) do
    """
    function muro__js_nat_out(value, table) {
      if (typeof value !== "bigint" || value < 0n) return { error: { reason: { k: "bad_value" } } };
      if (value <= BigInt(Number.MAX_SAFE_INTEGER)) return { ok: { value: Number(value), table: table } };
      return { ok: { value: value, table: table } };
    }
    """
    |> String.trim()
  end

  defp helper(:bool_in) do
    """
    function muro__js_bool_in(value, table) {
      if (value === true) return { ok: { value: { tag: "true", fields: [] }, table: table } };
      if (value === false) return { ok: { value: { tag: "false", fields: [] }, table: table } };
      return { error: { reason: { k: "not_boolean" } } };
    }
    """
    |> String.trim()
  end

  defp helper(:bool_out) do
    """
    function muro__js_bool_out(value, table) {
      if (value && typeof value === "object" && Array.isArray(value.fields) && value.fields.length === 0) {
        if (value.tag === "true") return { ok: { value: true, table: table } };
        if (value.tag === "false") return { ok: { value: false, table: table } };
      }
      return { error: { reason: { k: "bad_value" } } };
    }
    """
    |> String.trim()
  end

  defp helper(:str_in) do
    """
    function muro__js_str_in(value, table) {
      if (!muro__js_string_ok(value)) return { error: { reason: { k: "not_string" } } };
      return { ok: { value: { string: value }, table: table } };
    }
    """
    |> String.trim()
  end

  defp helper(:str_out) do
    """
    function muro__js_str_out(value, table) {
      if (!value || typeof value !== "object" || !muro__js_string_ok(value.string)) {
        return { error: { reason: { k: "bad_value" } } };
      }
      return { ok: { value: value.string, table: table } };
    }
    """
    |> String.trim()
  end

  defp helper(:name_in) do
    """
    function muro__js_name_in(value, table, tags) {
      if (!muro__js_string_ok(value)) return { error: { reason: { k: "not_string" } } };
      const bytes = new TextEncoder().encode(value);
      let node = { tag: tags.z, fields: [] };
      for (let i = bytes.length - 1; i >= 0; i--) {
        const b = bytes[i];
        for (let bit = 0; bit < 8; bit++) {
          node = { tag: (b & (1 << bit)) !== 0 ? tags.b1 : tags.b0, fields: [node] };
        }
      }
      return { ok: { value: node, table: table } };
    }
    """
    |> String.trim()
  end

  defp helper(:name_out) do
    """
    function muro__js_name_out(value, table, tags) {
      const bits = [];
      let node = value;
      while (true) {
        if (!node || typeof node !== "object" || !Array.isArray(node.fields)) {
          return { error: { reason: { k: "bad_name" } } };
        }
        if (node.tag === tags.z && node.fields.length === 0) break;
        if ((node.tag === tags.b0 || node.tag === tags.b1) && node.fields.length === 1) {
          bits.push(node.tag === tags.b1 ? 1 : 0);
          node = node.fields[0];
          continue;
        }
        return { error: { reason: { k: "bad_name" } } };
      }
      if (bits.length % 8 !== 0) return { error: { reason: { k: "bad_name" } } };
      const bytes = new Uint8Array(bits.length / 8);
      for (let i = 0; i < bytes.length; i++) {
        let b = 0;
        for (let bit = 0; bit < 8; bit++) if (bits[i * 8 + bit]) b |= 1 << (7 - bit);
        bytes[i] = b;
      }
      try {
        const text = new TextDecoder("utf-8", { fatal: true }).decode(bytes);
        if (!muro__js_string_ok(text)) return { error: { reason: { k: "bad_name" } } };
        return { ok: { value: text, table: table } };
      } catch (_e) {
        return { error: { reason: { k: "bad_name" } } };
      }
    }
    """
    |> String.trim()
  end

  defp helper(:list_in) do
    """
    function muro__js_list_in(value, table, nil, cons, elem) {
      if (!Array.isArray(value)) return { error: { reason: { k: "not_list" } } };
      const decoded = [];
      let t = table;
      for (let i = 0; i < value.length; i++) {
        const step = elem(value[i], t);
        if (!step || typeof step !== "object" || !Object.hasOwn(step, "ok")) return step;
        decoded.push(step.ok.value);
        t = step.ok.table;
      }
      let spine = { tag: nil, fields: [] };
      for (let i = decoded.length - 1; i >= 0; i--) {
        spine = { tag: cons, fields: [decoded[i], spine] };
      }
      return { ok: { value: spine, table: t } };
    }
    """
    |> String.trim()
  end

  defp helper(:list_out) do
    """
    function muro__js_list_out(value, table, nil, cons, elem) {
      const out = [];
      let t = table;
      let node = value;
      while (true) {
        if (!node || typeof node !== "object" || typeof node.tag !== "string" || !Array.isArray(node.fields)) {
          return { error: { reason: { k: "bad_value" } } };
        }
        if (node.tag === nil && node.fields.length === 0) return { ok: { value: out, table: t } };
        if (node.tag === cons && node.fields.length === 2) {
          const step = elem(node.fields[0], t);
          if (!step || typeof step !== "object" || !Object.hasOwn(step, "ok")) return step;
          out.push(step.ok.value);
          t = step.ok.table;
          node = node.fields[1];
          continue;
        }
        return { error: { reason: { k: "bad_value" } } };
      }
    }
    """
    |> String.trim()
  end

  defp helper(:pair_in) do
    """
    function muro__js_pair_in(value, table, left, right) {
      if (!Array.isArray(value) || value.length !== 2) return { error: { reason: { k: "not_tuple" } } };
      const a = left(value[0], table);
      if (!a || typeof a !== "object" || !Object.hasOwn(a, "ok")) return a;
      const b = right(value[1], a.ok.table);
      if (!b || typeof b !== "object" || !Object.hasOwn(b, "ok")) return b;
      return { ok: { value: [a.ok.value, b.ok.value], table: b.ok.table } };
    }
    """
    |> String.trim()
  end

  defp helper(:pair_out) do
    """
    function muro__js_pair_out(value, table, left, right) {
      if (!Array.isArray(value) || value.length !== 2) return { error: { reason: { k: "not_tuple" } } };
      const a = left(value[0], table);
      if (!a || typeof a !== "object" || !Object.hasOwn(a, "ok")) return a;
      const b = right(value[1], a.ok.table);
      if (!b || typeof b !== "object" || !Object.hasOwn(b, "ok")) return b;
      return { ok: { value: [a.ok.value, b.ok.value], table: b.ok.table } };
    }
    """
    |> String.trim()
  end

  defp helper(:opt_in) do
    """
    function muro__js_opt_in(value, table, elem) {
      if (!value || typeof value !== "object" || Array.isArray(value)) {
        return { error: { reason: { k: "bad_value" } } };
      }
      if (value.k === "none") return { ok: { value: { k: "none" }, table: table } };
      if (value.k === "some") {
        const step = elem(value.v, table);
        if (!step || typeof step !== "object" || !Object.hasOwn(step, "ok")) return step;
        return { ok: { value: { k: "some", v: step.ok.value }, table: step.ok.table } };
      }
      return { error: { reason: { k: "bad_value" } } };
    }
    """
    |> String.trim()
  end

  defp helper(:opt_out) do
    """
    function muro__js_opt_out(value, table, elem) {
      if (!value || typeof value !== "object" || Array.isArray(value)) {
        return { error: { reason: { k: "bad_value" } } };
      }
      if (value.k === "none") return { ok: { value: { k: "none" }, table: table } };
      if (value.k === "some") {
        const step = elem(value.v, table);
        if (!step || typeof step !== "object" || !Object.hasOwn(step, "ok")) return step;
        return { ok: { value: { k: "some", v: step.ok.value }, table: step.ok.table } };
      }
      return { error: { reason: { k: "bad_value" } } };
    }
    """
    |> String.trim()
  end

  defp helper(:unit) do
    """
    function muro__js_unit(value, table) {
      if (value !== null) return { error: { reason: { k: "not_null" } } };
      return { ok: { value: null, table: table } };
    }
    """
    |> String.trim()
  end

  defp helper(:atom) do
    """
    function muro__js_atom(value, table) {
      if (!muro__js_string_ok(value)) return { error: { reason: { k: "not_string" } } };
      return { ok: { value: value, table: table } };
    }
    """
    |> String.trim()
  end

  defp helper(:bytes) do
    """
    function muro__js_bytes(value, table) {
      if (typeof Uint8Array !== "function" || !(value instanceof Uint8Array)) {
        return { error: { reason: { k: "not_bytes" } } };
      }
      return { ok: { value: value, table: table } };
    }
    """
    |> String.trim()
  end

  defp helper(:word) do
    """
    function muro__js_word(value, table) {
      if (typeof value !== "bigint") return { error: { reason: { k: "not_integer" } } };
      return { ok: { value: value, table: table } };
    }
    """
    |> String.trim()
  end

  defp helper(:wbool) do
    """
    function muro__js_wbool(value, table) {
      if (typeof value !== "boolean") return { error: { reason: { k: "not_boolean" } } };
      return { ok: { value: value, table: table } };
    }
    """
    |> String.trim()
  end

  defp helper(:id) do
    """
    function muro__js_id(value, table) {
      return { ok: { value: value, table: table } };
    }
    """
    |> String.trim()
  end

  defp helper(:dec) do
    """
    function muro__js_dec(decode, value, table) {
      const step = decode(value, table === null ? undefined : table);
      if (!step || typeof step !== "object" || !Object.hasOwn(step, "ok")) {
        const reason = step && step.error && step.error.reason;
        const k = reason && reason.k;
        return { error: { reason: { k: typeof k === "string" ? k : "bad_value" } } };
      }
      return { ok: { value: step.ok.value, table: step.ok.table } };
    }
    """
    |> String.trim()
  end

  defp helper(:enc) do
    """
    function muro__js_enc(encode, value, table) {
      const step = encode(value, table);
      if (!step || typeof step !== "object" || !Object.hasOwn(step, "ok")) {
        const reason = step && step.error && step.error.reason;
        const k = reason && reason.k;
        return { error: { reason: { k: typeof k === "string" ? k : "bad_value" } } };
      }
      return { ok: { value: step.ok, table: table } };
    }
    """
    |> String.trim()
  end
end
