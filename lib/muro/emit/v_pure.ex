defmodule Muro.Emit.V.Pure do
  @moduledoc false

  alias Muro.Emit.Name
  alias Muro.Emit.NatPrim
  alias Muro.Emit.V.Contracts
  alias Muro.IR
  alias Muro.IR.Rep

  @letters ~w(T U V W S R Q P)
  @u64_max 18_446_744_073_709_551_615

  @doc false
  def compile(book) when is_list(book), do: compile(book, nil)

  def compile(book, contracts) when is_list(book) do
    has_run = Enum.any?(book, &(Map.get(&1, :mode) == :run))

    case IR.elaborate(if(has_run, do: book, else: strip_runs(book)),
           closures: true,
           refuse_f32: true,
           opt_payload: true,
           match_args: true
         ) do
      {:ok, funs} ->
        book = Muro.Emit.QuotientRaw.prune(book, funs: funs)
        data = Enum.filter(book, &(Map.get(&1, :kind) == :data))

        with :ok <- params_ok(data) do
          funs = funs |> Enum.map(&IR.normalize_fun/1) |> NatPrim.refine_funs(book)
          build(book, data, funs, contracts)
        end

      {:error, reason} ->
        {:error, elab_error(reason)}
    end
  end

  defp strip_runs(book), do: Enum.reject(book, &(Map.get(&1, :mode) == :run))

  defp elab_error({:named, "nat:" <> _ = reason, _name}), do: reason
  defp elab_error("nat:" <> _ = reason), do: reason

  defp elab_error({:named, reason, name}) when is_binary(reason),
    do: "v: #{label(reason)} in #{name}"

  defp elab_error(reason) when is_binary(reason), do: "v: #{label(reason)}"
  defp elab_error(_), do: "v: unsupported"

  defp label("c:" <> rest), do: rest
  defp label(other), do: other

  defp params_ok(data) do
    case Enum.find(data, &(not type_params_only?(&1))) do
      nil ->
        case Enum.find(data, &(length(type_param_names(&1)) > length(@letters))) do
          nil -> :ok
          d -> {:error, "v: more than #{length(@letters)} type parameters in #{d.name}"}
        end

      d ->
        {:error, "v: unsupported in #{d.name}"}
    end
  end

  defp type_params_only?(d) do
    Enum.all?(Map.get(d, :params, []), fn
      {_q, x, a} when is_binary(x) -> type_type?(a)
      _ -> false
    end)
  end

  defp type_type?(:typ), do: true
  defp type_type?({:ann, t, _}), do: type_type?(t)
  defp type_type?(_), do: false

  defp type_param_names(d) do
    Enum.flat_map(Map.get(d, :params, []), fn
      {_q, x, a} when is_binary(x) -> if type_type?(a), do: [x], else: []
      _ -> []
    end)
  end

  defp build(book, data, funs, contracts) do
    contracts = if is_map(contracts), do: contracts, else: %{}
    used0 = reserved()
    {types, used} = claim_types(data, book, used0)
    {ctors, used} = claim_ctors(data, book, types, used)
    tparams = Map.new(data, fn d -> {d.name, letters(type_param_names(d))} end)

    with :ok <- check_recursion(data, ctors, tparams) do
      ctors = mark_boxed_fields(ctors)
      {names, used} = claim_funs(funs, used)
      shapes = shapes(book, data, ctors)
      fun_by = Map.new(funs, &{fun_key(&1), &1})
      builders = builders_of(funs)

      st = %{
        book: book,
        funs: funs,
        fun_by: fun_by,
        types: types,
        ctors: ctors,
        shapes: shapes,
        tparams: tparams,
        names: names,
        builders: builders,
        used: used,
        local_used: used,
        locals: %{},
        erased: MapSet.new(),
        n: 0,
        needs: MapSet.new(),
        lits: %{},
        lit_order: [],
        boxed: MapSet.new(),
        fun: nil,
        mode: :value,
        expect: nil,
        out: "muro__out",
        ret: nil,
        contracts: contracts,
        contracted: false
      }

      with {:ok, data_src, st} <- emit_data(data, st),
           {:ok, fun_src, st} <- emit_funs(funs, st) do
        {:ok,
         %{
           empty: data == [] and funs == [],
           used: st.used,
           consts: consts_src(st),
           runtime: runtime_src(st.needs),
           data: data_src,
           helpers: helpers_src(st.needs),
           funs: fun_src,
           contracted: st.contracted
         }}
      end
    end
  end

  defp reserved do
    MapSet.new([
      "MuroUnit",
      "MuroOpt",
      "MuroPair",
      "MuroStream",
      "muro__out",
      "muro__box",
      "muro__nat_add",
      "muro__nat_mul",
      "muro__wadd",
      "muro__wsub",
      "muro__wmul",
      "muro__str_len"
      | MapSet.to_list(Muro.Emit.V.forbidden())
    ])
  end

  defp claim_types(data, book, used) do
    names = Enum.map(data, & &1.name)
    atoms = if Muro.Ast.atoms(book) == [], do: [], else: ["Atom"]

    Enum.reduce(names ++ atoms, {%{}, used}, fn name, {map, used} ->
      spelled = Name.spell(name, Muro.Emit.V.forbidden(), &bad_ident?/1)
      {v, used} = Name.claim(Muro.Emit.V.type_base(spelled), used)
      {Map.put(map, name, v), used}
    end)
  end

  defp claim_ctors(data, book, _types, used) do
    reps = Rep.of_book(book)

    rows =
      Enum.flat_map(data, fn d ->
        Enum.map(d.ctors, &{d.name, &1.name})
      end)

    rows = rows ++ Enum.map(Muro.Ast.atoms(book), &{"Atom", &1})

    Enum.reduce(rows, {%{}, used}, fn {dname, cname}, {map, used} ->
      spelled = Name.spell(cname, Muro.Emit.V.forbidden(), &bad_ident?/1)
      # Enum fields cannot contain uppercase. A sum constructor is a struct.
      base =
        if match?({:enum, _}, Map.get(reps, dname)) or dname == "Atom" do
          Muro.Emit.V.fn_base(spelled)
        else
          Muro.Emit.V.type_base(spelled)
        end

      {v, used} = Name.claim(base, used)
      fields = live_fields(book, dname, cname)
      {map |> Map.put({dname, cname}, %{v: v, fields: fields}), used}
    end)
  end

  defp claim_funs(funs, used) do
    {src, gen} = Enum.split_with(funs, &(not generated?(&1)))

    {map, used} =
      Enum.reduce(src, {%{}, used}, fn fun, {map, used} ->
        base = Name.spell(fun.name, Muro.Emit.V.forbidden(), &bad_ident?/1)
        {v, used} = Name.claim(Muro.Emit.V.fn_base(base), used)
        {Map.put(map, fun.name, v), used}
      end)

    Enum.reduce(gen, {map, used}, fn fun, {map, used} ->
      {v, used} = Name.claim(Name.gen("step_" <> fun.name), used)
      {Map.put(map, {:gen, fun.name}, v), used}
    end)
  end

  defp generated?(fun), do: Map.get(fun, :generated, false) == true
  defp fun_key(fun), do: if(generated?(fun), do: {:gen, fun.name}, else: fun.name)

  defp bad_ident?(<<c>>), do: c in ?A..?Z
  defp bad_ident?(_), do: false

  defp letters(names) do
    Enum.map(names, fn name -> {name, Enum.at(@letters, length_index(names, name))} end)
  end

  defp length_index(names, name), do: Enum.find_index(names, &(&1 == name)) || 0

  defp shapes(book, data, ctors) do
    reps = Rep.of_book(book)

    Map.new(data, fn d ->
      rep = Map.fetch!(reps, d.name)
      {d.name, shape_of(book, d.name, rep, ctors)}
    end)
    |> maybe_atom(book, ctors)
  end

  defp maybe_atom(shapes, book, ctors) do
    atoms = Muro.Ast.atoms(book)

    if atoms == [] do
      shapes
    else
      Map.put(shapes, "Atom", {:enum, Enum.map(atoms, &Map.fetch!(ctors, {"Atom", &1}).v)})
    end
  end

  defp shape_of(_book, name, {:enum, cnames}, ctors) do
    {:enum, Enum.map(cnames, &Map.fetch!(ctors, {name, &1}).v)}
  end

  defp shape_of(_book, _name, {_, []}, _ctors), do: :empty

  defp shape_of(_book, name, {_, [{cname, _}]}, ctors) do
    info = Map.fetch!(ctors, {name, cname})
    {:struct, info.v, info.fields}
  end

  defp shape_of(_book, name, {_, listed}, ctors) do
    {:sum,
     Enum.map(listed, fn {cn, _} ->
       info = Map.fetch!(ctors, {name, cn})
       {info.v, info.fields}
     end)}
  end

  # A field that can reach its own enclosing data type closes an inline
  # value cycle in V. Holding that field as a single-element slice `[]T`
  # breaks both direct and mutual cycles (including through pairs,
  # options, streams, and generic type arguments) while keeping V's
  # structural `==` and `str()` intact.
  defp mark_boxed_fields(ctors) do
    Map.new(ctors, fn {{dname, _cname} = key, info} ->
      fields =
        Enum.map(info.fields, fn field ->
          boxed = lay_reaches?(dname, field.lay, ctors, MapSet.new([dname]))
          %{field | boxed: boxed}
        end)

      {key, %{info | fields: fields}}
    end)
  end

  # V monomorphizes generic types eagerly. A recursive type whose cycle
  # instantiates a cycle member with a compound argument that mentions a
  # type parameter (such as `Nest (A × A)`) grows without bound.
  defp check_recursion(data, ctors, tparams) do
    case Enum.find(data, &non_regular_data?(&1, ctors, tparams)) do
      nil -> :ok
      d -> {:error, "v: non-regular recursive data in #{d.name}"}
    end
  end

  defp non_regular_data?(d, ctors, tparams) do
    if Map.get(tparams, d.name, []) == [] do
      false
    else
      ctors
      |> Enum.filter(fn {{n, _}, _} -> n == d.name end)
      |> Enum.any?(fn {_, info} ->
        Enum.any?(info.fields, fn field ->
          non_regular_lay?(d.name, field.lay, ctors, tparams)
        end)
      end)
    end
  end

  defp non_regular_lay?(origin, {:data, target, args}, ctors, tparams) do
    target_params = Map.get(tparams, target, [])
    type_args = Enum.take(args, length(target_params))

    bad_here =
      in_cycle?(origin, target, ctors) and Enum.any?(type_args, &growing_arg?/1)

    bad_here or Enum.any?(args, &non_regular_lay?(origin, &1, ctors, tparams))
  end

  defp non_regular_lay?(origin, {:pair, a, b}, ctors, tparams),
    do: non_regular_lay?(origin, a, ctors, tparams) or non_regular_lay?(origin, b, ctors, tparams)

  defp non_regular_lay?(origin, {:opt, p}, ctors, tparams),
    do: non_regular_lay?(origin, p, ctors, tparams)

  defp non_regular_lay?(origin, {:stream, s}, ctors, tparams),
    do: non_regular_lay?(origin, s, ctors, tparams)

  defp non_regular_lay?(origin, {:stream, s, e}, ctors, tparams),
    do: non_regular_lay?(origin, s, ctors, tparams) or non_regular_lay?(origin, e, ctors, tparams)

  defp non_regular_lay?(_origin, _lay, _ctors, _tparams), do: false

  defp in_cycle?(origin, target, ctors),
    do: target == origin or data_reaches?(origin, target, ctors, MapSet.new([origin]))

  defp growing_arg?({:tparam, _}), do: false
  defp growing_arg?(lay), do: has_tparam?(lay)

  defp has_tparam?({:tparam, _}), do: true
  defp has_tparam?({:data, _n, args}), do: Enum.any?(args, &has_tparam?/1)
  defp has_tparam?({:pair, a, b}), do: has_tparam?(a) or has_tparam?(b)
  defp has_tparam?({:opt, p}), do: has_tparam?(p)
  defp has_tparam?({:stream, s}), do: has_tparam?(s)
  defp has_tparam?({:stream, s, e}), do: has_tparam?(s) or has_tparam?(e)
  defp has_tparam?(_), do: false

  defp data_reaches?(origin, name, ctors, seen) do
    if MapSet.member?(seen, name) do
      false
    else
      seen = MapSet.put(seen, name)

      ctors
      |> Enum.filter(fn {{n, _}, _} -> n == name end)
      |> Enum.any?(fn {_, info} ->
        Enum.any?(info.fields, fn field ->
          lay_reaches?(origin, field.lay, ctors, seen)
        end)
      end)
    end
  end

  defp lay_reaches?(origin, {:data, name}, ctors, seen),
    do: name == origin or data_reaches?(origin, name, ctors, seen)

  defp lay_reaches?(origin, {:data, name, args}, ctors, seen),
    do:
      name == origin or
        Enum.any?(args, &lay_reaches?(origin, &1, ctors, seen)) or
        data_reaches?(origin, name, ctors, seen)

  defp lay_reaches?(origin, {:pair, a, b}, ctors, seen),
    do: lay_reaches?(origin, a, ctors, seen) or lay_reaches?(origin, b, ctors, seen)

  defp lay_reaches?(origin, {:opt, p}, ctors, seen),
    do: lay_reaches?(origin, p, ctors, seen)

  defp lay_reaches?(origin, {:stream, s}, ctors, seen),
    do: lay_reaches?(origin, s, ctors, seen)

  defp lay_reaches?(origin, {:stream, s, e}, ctors, seen),
    do: lay_reaches?(origin, s, ctors, seen) or lay_reaches?(origin, e, ctors, seen)

  defp lay_reaches?(_origin, _lay, _ctors, _seen), do: false

  defp live_fields(book, dname, cname) do
    d = Enum.find(book, &(Map.get(&1, :kind) == :data and &1.name == dname))

    if d == nil do
      []
    else
      ctor = Enum.find(d.ctors, &(&1.name == cname))
      params = type_param_names(d)

      ctor.type
      |> telescope()
      |> Enum.with_index()
      |> Enum.flat_map(fn
        {{:erased, _, _}, _} ->
          []

        {{_q, a, x}, i} ->
          [%{src: x, lay: lay_of(book, a, params), idx: i, v: nil, boxed: false}]
      end)
    end
  end

  defp telescope(t), do: telescope(t, [])
  defp telescope({:pi, q, a, x, b}, acc), do: telescope(b, [{q, a, x} | acc])
  defp telescope(_, acc), do: Enum.reverse(acc)

  defp lay_of(book, {:var, name} = t, params) do
    case Enum.find_index(params, &(&1 == name)) do
      nil -> IR.type_layout(book, t, %{}, nil, refuse_f32: true)
      i -> {:tparam, i}
    end
  end

  defp lay_of(book, {:def, name}, params), do: lay_of(book, {:var, name}, params)

  defp lay_of(book, {:app, _, _} = t, params) do
    {head, args} = spine(t, [])

    case head do
      {tag, name} when tag in [:var, :def] ->
        case Enum.find(book, &(Map.get(&1, :kind) == :data and &1.name == name)) do
          nil ->
            IR.type_layout(book, t, %{}, nil, refuse_f32: true)

          d ->
            n_params = length(type_param_names(d))

            if n_params == 0 do
              {:data, name}
            else
              {:data, name, args |> Enum.take(n_params) |> Enum.map(&lay_of(book, &1, params))}
            end
        end

      _ ->
        IR.type_layout(book, t, %{}, nil, refuse_f32: true)
    end
  end

  defp lay_of(book, {:prod, a, b}, params),
    do: {:pair, lay_of(book, a, params), lay_of(book, b, params)}

  defp lay_of(book, {:word, :opt, [a]}, params), do: {:opt, lay_of(book, a, params)}
  defp lay_of(book, {:stream, a}, params), do: {:stream, lay_of(book, a, params)}
  defp lay_of(book, {:ann, e, _}, params), do: lay_of(book, e, params)
  defp lay_of(book, other, _params), do: IR.type_layout(book, other, %{}, nil, refuse_f32: true)

  defp spine({:app, f, a}, acc), do: spine(f, [a | acc])
  defp spine(head, acc), do: {head, acc}

  defp builders_of(funs) do
    Enum.reduce_while(0..(length(funs) + 1), MapSet.new(), fn _, acc ->
      next =
        Enum.reduce(funs, acc, fn fun, acc ->
          if fun.ret == :slice and builds?(fun.body, acc),
            do: MapSet.put(acc, fun_key(fun)),
            else: acc
        end)

      if next == acc, do: {:halt, next}, else: {:cont, next}
    end)
  end

  defp builds?({:bcat, _, _}, _), do: true
  defp builds?({:sbytes, _}, _), do: true
  defp builds?({:bfold, _, _, _, _}, _), do: true
  defp builds?({:call, name, _}, set), do: MapSet.member?(set, name)
  defp builds?({:let, _, _, _, _, body}, set), do: builds?(body, set)
  defp builds?({:letp, _, _, _, body}, set), do: builds?(body, set)
  defp builds?({:letp, _, _, _lay, _, body}, set), do: builds?(body, set)

  defp builds?({:match, _, _, arms}, set),
    do: Enum.any?(arms, fn {:arm, _, _, body} -> builds?(body, set) end)

  defp builds?({:match, _, arms}, set),
    do: Enum.any?(arms, fn {:arm, _, _, body} -> builds?(body, set) end)

  defp builds?(_, _), do: false

  defp emit_data(data, st) do
    {chunks, st} =
      Enum.map_reduce(data, st, fn d, st ->
        {:ok, src, st} = emit_one_data(d, st)
        {src, st}
      end)

    atom = atom_src(st)
    {:ok, Enum.join(Enum.reject([atom | chunks], &(&1 == "")), "\n\n"), st}
  end

  defp atom_src(st) do
    case Map.get(st.shapes, "Atom") do
      {:enum, fields} ->
        type = Map.fetch!(st.types, "Atom")
        "pub enum #{type} {\n" <> Enum.map_join(fields, "\n", &"\t#{&1}") <> "\n}"

      _ ->
        ""
    end
  end

  defp emit_one_data(d, st) do
    type = Map.fetch!(st.types, d.name)
    params = Map.get(st.tparams, d.name, [])
    param_s = param_list(params)
    shape = Map.fetch!(st.shapes, d.name)

    case shape do
      :empty ->
        {:ok, "pub struct #{type}#{param_s} {}", st}

      {:enum, fields} ->
        body = Enum.map_join(fields, "\n", &"\t#{&1}")
        {:ok, "pub enum #{type}#{param_s} {\n#{body}\n}", st}

      {:struct, ctor, fields} ->
        {body, st} = struct_fields(fields, ctor, st)
        {:ok, "pub struct #{type}#{param_s} {\n#{body}}", st}

      {:sum, variants} ->
        {vars, st} =
          Enum.map_reduce(variants, st, fn {v, fields}, st ->
            {body, st} = struct_fields(fields, v, st)
            {"pub struct #{v}#{param_s} {\n#{body}}", st}
          end)

        alts =
          Enum.map_join(variants, " | ", fn {v, _} ->
            if params == [], do: v, else: "#{v}#{param_s}"
          end)

        {:ok, Enum.join(vars, "\n\n") <> "\n\npub type #{type}#{param_s} = #{alts}", st}
    end
  end

  defp param_list([]), do: ""

  defp param_list(params) do
    "[" <> Enum.map_join(params, ", ", fn {_src, letter} -> letter end) <> "]"
  end

  defp struct_fields([], _ctor, st), do: {"", st}

  defp struct_fields(fields, ctor, st) do
    {named, st} = name_fields(fields, ctor, st)
    body = Enum.map_join(named, "\n", fn {fname, ty} -> "\t#{fname} #{ty}" end)
    {"pub:\n" <> body <> "\n", st}
  end

  defp name_fields(fields, ctor, st) do
    Enum.map_reduce(fields, st, fn %{src: src, lay: lay, idx: i, boxed: boxed}, st ->
      {fname, used} = field_name_claim(src, i, st.used)
      {ty, st} = typ(lay, %{st | used: used})
      ty = if boxed, do: "[]" <> ty, else: ty
      {{fname, ty, src, i}, st}
    end)
    |> then(fn {named, st} ->
      {Enum.map(named, fn {fname, ty, _, _} -> {fname, ty} end), remember_fields(named, ctor, st)}
    end)
  end

  defp remember_fields(named, ctor, st) do
    ctors =
      Map.new(st.ctors, fn {key, info} ->
        if info.v == ctor do
          fields =
            Enum.map(info.fields, fn %{src: src, idx: i} = field ->
              case Enum.find(named, fn {_, _, s, n} -> s == src and n == i end) do
                {fname, _, _, _} -> %{field | v: fname}
                nil -> field
              end
            end)

          {key, %{info | fields: fields}}
        else
          {key, info}
        end
      end)

    shapes =
      Map.new(st.shapes, fn
        {name, {:struct, v, _}} ->
          {name, {:struct, v, fields_of(ctors, name)}}

        {name, {:sum, vars}} ->
          {name,
           {:sum,
            Enum.map(vars, fn {v, _} ->
              {v, sum_fields(ctors, name, v)}
            end)}}

        other ->
          other
      end)

    %{st | ctors: ctors, shapes: shapes, used: st.used}
  end

  defp fields_of(ctors, name) do
    case Enum.find(ctors, fn {{n, _}, _} -> n == name end) do
      {_, info} -> info.fields
      nil -> []
    end
  end

  defp sum_fields(ctors, name, v) do
    case Enum.find(ctors, fn {{n, _}, info} -> n == name and info.v == v end) do
      {_, info} -> info.fields
      nil -> []
    end
  end

  defp field_name_claim(src, i, used) when src in [nil, "_"],
    do: Name.claim(Name.gen("f", i), used)

  defp field_name_claim(src, _i, used) do
    spelled = Name.spell(to_string(src), Muro.Emit.V.forbidden(), &bad_ident?/1)
    Name.claim(Muro.Emit.V.fn_base(spelled), used)
  end

  defp emit_funs(funs, st) do
    {chunks, st} =
      Enum.map_reduce(funs, st, fn fun, st ->
        case emit_fun(fun, st) do
          {:ok, src, st} -> {src, st}
          {:error, msg} -> throw({:fun, msg})
        end
      end)

    {:ok, Enum.join(chunks, "\n\n"), st}
  catch
    {:fun, msg} -> {:error, msg}
  end

  defp emit_fun(fun, st0) do
    case nat_op(fun, st0) do
      {:ok, op} -> emit_nat_fun(op, fun, st0)
      :error -> emit_fun_body(fun, st0)
    end
  end

  defp nat_op(fun, st) do
    if generated?(fun) or Map.get(fun, :fold) == true do
      :error
    else
      NatPrim.op_of(fun.name, st.book)
    end
  end

  defp emit_nat_fun(op, fun, st0) do
    st = fun_state(fun, st0)
    {params, st} = bind_params(fun, st)
    # Parameter names, before a body let can shadow one.
    env = st.locals
    {head, st} = sig(fun, params, st, false)
    args = Enum.map(params, fn {v, _} -> v end)
    {body, st} = nat_text(op, args, st)
    rendered = "\treturn #{body}"
    {lines, st} = contract_lines(fun, params, env, st, false, rendered)
    src = fn_src(alloc_comment(MapSet.new()), head, rendered, lines)
    {:ok, src, share(st0, st)}
  end

  defp nat_text(:pred, [x], st), do: {"if #{x} == u64(0) { u64(0) } else { #{x} - u64(1) }", st}

  defp nat_text(:plus, [x, y], st),
    do: {"muro__nat_add(#{x}, #{y})", need(st, :nat_add)}

  defp nat_text(:max, [x, y], st), do: {"if #{x} > #{y} { #{x} } else { #{y} }", st}
  defp nat_text(:min, [x, y], st), do: {"if #{x} < #{y} { #{x} } else { #{y} }", st}

  defp nat_text(:minus, [x, y], st),
    do: {"if #{x} > #{y} { #{x} - #{y} } else { u64(0) }", st}

  defp nat_text(:times, [x, y], st),
    do: {"muro__nat_mul(#{x}, #{y})", need(st, :nat_mul)}

  defp nat_text(:quot, [x, y], st),
    do: {"if #{y} == u64(0) { u64(0) } else { #{x} / #{y} }", st}

  defp nat_text(:rem, [x, y], st),
    do: {"if #{y} == u64(0) { u64(0) } else { #{x} % #{y} }", st}

  defp nat_text(:compare, [x, y], st) do
    with {:ok, lt} <- ctor_value(st, "Ordering", "lt"),
         {:ok, eq} <- ctor_value(st, "Ordering", "eq"),
         {:ok, gt} <- ctor_value(st, "Ordering", "gt") do
      {"if #{x} < #{y} { #{lt} } else if #{x} == #{y} { #{eq} } else { #{gt} }", st}
    else
      _ -> throw({:fun, "v: unsupported in #{st.fun}"})
    end
  end

  defp emit_fun_body(fun, st0) do
    st = fun_state(fun, st0)
    builder = MapSet.member?(st.builders, fun_key(fun))
    st = %{st | mode: if(builder, do: :append, else: :value), expect: fun.ret, ret: fun.ret}
    {params, st} = bind_params(fun, st)
    # Parameter names, before a body let can shadow one.
    env = st.locals

    with {:ok, part, st} <- emit_tm(fun.body, st, 1),
         {head, st} <- sig(fun, params, st, builder) do
      body = fn_body(part, builder)
      {lines, st} = contract_lines(fun, params, env, st, builder, body)
      note = alloc_comment(st.boxed)
      {:ok, fn_src(note, head, body, lines), share(st0, st)}
    end
  end

  defp contract_lines(_fun, _params, _env, st, true, _body), do: {[], st}

  # Clauses stay off unless the emitted body is one v verify can check.
  # Dropping them leaves the body text unchanged.
  defp contract_lines(fun, params, env, st, false, body) do
    spec =
      if generated?(fun) or Map.get(fun, :export, true) == false do
        nil
      else
        Map.get(st.contracts, fun.name)
      end

    lines =
      case spec do
        nil ->
          []

        spec ->
          drafted = Contracts.lines(spec, env, params, fun.ret)

          if drafted != [] and Contracts.provable?(body, drafted, params, fun.ret),
            do: drafted,
            else: []
      end

    st = if lines == [], do: st, else: %{st | contracted: true}
    {lines, st}
  end

  defp fn_src(note, head, body, []) do
    "#{note}\n#{head} {\n#{body}\n}"
  end

  defp fn_src(note, head, body, lines) do
    block = Enum.map_join(lines, "\n", &("\t" <> &1))
    "#{note}\n#{head}\n#{block}\n{\n#{body}\n}"
  end

  defp fun_state(fun, st) do
    %{
      st
      | locals: %{},
        erased: MapSet.new(),
        n: 0,
        boxed: MapSet.new(),
        fun: fun.name,
        local_used: st.used,
        mode: :value,
        expect: fun.ret,
        ret: fun.ret
    }
  end

  defp share(base, st) do
    %{
      base
      | needs: st.needs,
        lits: st.lits,
        lit_order: st.lit_order,
        used: st.used,
        ctors: st.ctors,
        shapes: st.shapes,
        contracted: base.contracted or st.contracted
    }
  end

  defp bind_params(fun, st) do
    Enum.flat_map_reduce(fun.params, st, fn p, st ->
      src = IR.param_name(p)
      lay = IR.param_lay(p)

      if lay == :erased or IR.param_grade(p) == :erased do
        {[], %{st | erased: MapSet.put(st.erased, src)}}
      else
        {v, st} =
          if free?(src, fun.body), do: claim_local(st, src), else: unused_local(st)

        {[{v, lay}], put_local(st, src, v, lay)}
      end
    end)
  end

  defp sig(fun, params, st, builder?) do
    {args, st} =
      Enum.map_reduce(params, st, fn {v, lay}, st ->
        {ty, st} = typ(lay, st)
        {"#{v} #{ty}", st}
      end)

    args =
      if builder? do
        ["mut muro__out []u8" | args]
      else
        args
      end

    vname = Map.fetch!(st.names, fun_key(fun))
    vis = if Map.get(fun, :export, true) == false, do: "", else: "pub "
    {ret, st} = if builder?, do: {"", st}, else: typ(fun.ret, st)
    ret_s = if builder?, do: "", else: " #{ret}"
    {"#{vis}fn #{vname}(#{Enum.join(args, ", ")})#{ret_s}", st}
  end

  defp fn_body(%{expr: :halt, lines: lines}, _builder), do: render_lines(lines)

  defp fn_body(%{expr: :appended, lines: lines}, true), do: render_lines(lines)

  defp fn_body(%{lines: lines, expr: expr}, false) do
    render_lines(lines ++ [{1, "return #{expr}"}])
  end

  defp fn_body(%{lines: lines, expr: expr, lay: :slice}, true) do
    render_lines(lines ++ [{1, "muro__out << #{expr}"}])
  end

  defp render_lines(lines) do
    Enum.map_join(lines, "\n", fn {i, text} -> String.duplicate("\t", i) <> text end)
  end

  defp alloc_comment(boxed) do
    case boxed |> MapSet.to_list() |> Enum.sort() do
      [] -> "// alloc: none"
      [one] -> "// alloc: boxed #{one}"
      many -> "// alloc: boxed #{Enum.join(many, ", ")}"
    end
  end

  defp emit_tm(tm, %{mode: :append} = st, ind), do: emit_append(tm, st, ind)
  defp emit_tm(tm, st, ind), do: emit_value(tm, st, ind)

  defp emit_append({:bcat, a, b}, st, ind) do
    with {:ok, pa, st} <- emit_append(a, st, ind),
         {:ok, pb, st} <- emit_append(b, st, ind) do
      {:ok, %{lines: pa.lines ++ pb.lines, expr: :appended, lay: :slice}, st}
    end
  end

  defp emit_append({:byt, bin}, st, ind) when is_binary(bin) do
    {expr, st} = byte_expr(bin, st)
    {:ok, %{lines: [{ind, "#{st.out} << #{expr}"}], expr: :appended, lay: :slice}, st}
  end

  defp emit_append({:var, name}, st, ind) do
    case lookup(st, name) do
      {:ok, v, :slice} ->
        {:ok, %{lines: [{ind, "#{st.out} << #{v}"}], expr: :appended, lay: :slice}, st}

      {:ok, _, _} ->
        emit_value_then_append({:var, name}, st, ind)

      :erased ->
        {:error, "v: erased in #{st.fun}"}

      :error ->
        {:error, "v: unsupported in #{st.fun}"}
    end
  end

  defp emit_append({:call, name, args} = tm, st, ind) do
    if MapSet.member?(st.builders, name) do
      emit_call(name, args, st, ind)
    else
      emit_value_then_append(tm, st, ind)
    end
  end

  defp emit_append({:let, name, lay, grade, val, body}, st, ind),
    do: emit_let(name, lay, grade, val, body, st, ind)

  defp emit_append({:letp, a, b, e, body}, st, ind),
    do: emit_letp(a, b, e, body, nil, st, ind)

  defp emit_append({:letp, a, b, lay, e, body}, st, ind),
    do: emit_letp(a, b, e, body, lay, st, ind)

  defp emit_append({:match, scrut, kind, arms}, st, ind),
    do: emit_match(scrut, kind, arms, st, ind)

  defp emit_append({:match, scrut, arms}, st, ind),
    do: emit_match(scrut, nil, arms, st, ind)

  defp emit_append(tm, st, ind), do: emit_value_then_append(tm, st, ind)

  defp emit_value_then_append(tm, st, ind) do
    with {:ok, p, st} <- emit_value(tm, %{st | mode: :value}, ind) do
      if p.expr == :halt do
        {:ok, p, st}
      else
        line = {ind, "#{st.out} << #{p.expr}"}
        {:ok, %{lines: p.lines ++ [line], expr: :appended, lay: :slice}, st}
      end
    end
  end

  defp emit_value(:ze, st, _ind), do: ok_expr("u64(0)", :nat, st)
  defp emit_value(:tt, st, _ind), do: ok_expr("MuroUnit{}", :unit, need(st, :unit))

  defp emit_value(:abort, st, ind) do
    {:ok, %{lines: [{ind, "panic('muro abort')"}], expr: :halt, lay: :never}, st}
  end

  defp emit_value({:nat, n}, _st, _ind) when is_integer(n) and n > @u64_max,
    do: {:error, NatPrim.numeral_error()}

  defp emit_value({:nat, n}, st, _ind) when is_integer(n) and n >= 0,
    do: ok_expr("u64(#{n})", :nat, st)

  defp emit_value({:su, u}, st, ind) do
    with {:ok, p, st} <- emit_value(u, st, ind) do
      cont(p, "muro__nat_add(#{p.expr}, u64(1))", :nat, need(st, :nat_add))
    end
  end

  defp emit_value({:var, name}, st, _ind) do
    case lookup(st, name) do
      {:ok, v, lay} -> ok_expr(v, lay, st)
      :erased -> {:error, "v: erased in #{st.fun}"}
      :error -> {:error, "v: unsupported in #{st.fun}"}
    end
  end

  defp emit_value({:call, name, args}, st, ind), do: emit_call(name, args, st, ind)

  defp emit_value({:con, "Atom", name, []}, st, _ind) do
    case Map.get(st.ctors, {"Atom", name}) do
      %{v: v} -> ok_expr("#{Map.fetch!(st.types, "Atom")}.#{v}", {:data, "Atom"}, st)
      nil -> {:error, "v: unsupported in #{st.fun}"}
    end
  end

  defp emit_value({:con, dname, cname, args}, st, ind),
    do: emit_con(dname, cname, args, st, ind)

  defp emit_value({:pair, a, b}, st, ind) do
    saved_expect = st.expect
    {ea, eb} = pair_expect(saved_expect)

    with {:ok, pa, st} <- emit_value(a, %{st | expect: ea}, ind),
         {:ok, pb, st} <- emit_value(b, %{st | expect: eb}, ind) do
      st = %{st | expect: saved_expect}

      if pa.expr == :halt or pb.expr == :halt do
        {:ok, %{lines: pa.lines ++ pb.lines, expr: :halt, lay: :never}, st}
      else
        {ta, st} = typ(pa.lay, st)
        {tb, st} = typ(pb.lay, st)
        expr = "MuroPair[#{ta}, #{tb}]{fst: #{pa.expr}, snd: #{pb.expr}}"

        cont(
          %{lines: pa.lines ++ pb.lines, expr: expr},
          expr,
          {:pair, pa.lay, pb.lay},
          need(st, :pair)
        )
      end
    end
  end

  defp emit_value({:let, name, lay, grade, val, body}, st, ind),
    do: emit_let(name, lay, grade, val, body, st, ind)

  defp emit_value({:letp, a, b, e, body}, st, ind),
    do: emit_letp(a, b, e, body, nil, st, ind)

  defp emit_value({:letp, a, b, lay, e, body}, st, ind),
    do: emit_letp(a, b, e, body, lay, st, ind)

  defp emit_value({:match, scrut, kind, arms}, st, ind),
    do: emit_match(scrut, kind, arms, st, ind)

  defp emit_value({:match, scrut, arms}, st, ind), do: emit_match(scrut, nil, arms, st, ind)

  defp emit_value({:wrd, k, op, args}, st, ind), do: emit_wrd(k, op, args, st, ind)

  defp emit_value({:str, bin}, st, _ind) when is_binary(bin) do
    if String.valid?(bin),
      do: ok_expr(v_string(bin), :string, st),
      else: {:error, refuse(st, "unsupported")}
  end

  defp emit_value({:scat, a, b}, st, ind) do
    with {:ok, pa, st} <- emit_value(a, st, ind),
         {:ok, pb, st} <- emit_value(b, st, ind) do
      cont_bin(pa, pb, "(#{pa.expr} + #{pb.expr})", :string, mark_box(st, "string"))
    end
  end

  defp emit_value({:slen, a}, st, ind) do
    with {:ok, p, st} <- emit_value(a, st, ind) do
      cont(p, "muro__str_len(#{p.expr})", :nat, need(st, :str_len))
    end
  end

  defp emit_value({:seq, a, b}, st, ind) do
    with {:ok, pa, st} <- emit_value(a, st, ind),
         {:ok, pb, st} <- emit_value(b, st, ind) do
      cont_bin(pa, pb, "(#{pa.expr} == #{pb.expr})", :wbool, st)
    end
  end

  defp emit_value({:byt, bin}, st, _ind) when is_binary(bin) do
    {expr, st} = byte_expr(bin, st)
    ok_expr(expr, :slice, st)
  end

  defp emit_value({:bcat, a, b}, st, ind) do
    {tmp, st} = fresh(st, "b")
    st = mark_box(st, "[]u8")
    inner = %{st | mode: :append, out: tmp}

    with {:ok, p, st} <- emit_append({:bcat, a, b}, inner, ind) do
      lines = [{ind, "mut #{tmp} := []u8{}"} | p.lines]
      {:ok, %{lines: lines, expr: tmp, lay: :slice}, %{st | mode: :value, out: "muro__out"}}
    end
  end

  defp emit_value({:blen, a}, st, ind) do
    with {:ok, p, st} <- emit_value(a, st, ind) do
      cont(p, "u64(#{p.expr}.len)", :u64, st)
    end
  end

  defp emit_value({:beq, a, b}, st, ind) do
    with {:ok, pa, st} <- emit_value(a, st, ind),
         {:ok, pb, st} <- emit_value(b, st, ind) do
      cont_bin(pa, pb, "(#{pa.expr} == #{pb.expr})", :wbool, st)
    end
  end

  defp emit_value({:bsub, s, off, len}, st, ind),
    do: emit_helper_call(:bsub, [s, off, len], :slice, st, ind)

  defp emit_value({:bget, s, i}, st, ind),
    do: emit_helper_call(:bget, [s, i], {:opt, :u8}, st, ind)

  defp emit_value({:btil, s, b}, st, ind),
    do: emit_helper_call(:btil, [s, b], :slice, st, ind)

  defp emit_value({:baft, s, b}, st, ind),
    do: emit_helper_call(:baft, [s, b], :slice, st, ind)

  defp emit_value({:sbytes, s}, st, ind) do
    with {:ok, p, st} <- emit_value(s, st, ind) do
      cont(p, "#{p.expr}.bytes()", :slice, mark_box(st, "[]u8"))
    end
  end

  defp emit_value({:bunc, s}, st, ind), do: emit_bunc(s, st, ind)

  defp emit_value({:bfold, step, caps, z, s}, st, ind),
    do: emit_bfold(step, caps, z, s, st, ind)

  defp emit_value({:stream, seed, caps, step}, st, ind),
    do: emit_stream(seed, caps, step, st, ind)

  defp emit_value({:uncons, e}, st, ind), do: emit_uncons(e, st, ind)

  defp emit_value({:f32, op, _}, st, _ind) do
    name = if is_binary(st.fun), do: st.fun, else: "run"
    {:error, Muro.Emit.F32Refuse.line(:v, {name, op})}
  end

  defp emit_value({:lam, _, _, _, _}, st, _ind), do: {:error, refuse(st, "lambda")}
  defp emit_value({:appv, _, _}, st, _ind), do: {:error, refuse(st, "lambda")}
  defp emit_value({:fn, _, _}, st, _ind), do: {:error, refuse(st, "lambda")}
  defp emit_value(_tm, st, _ind), do: {:error, refuse(st, "unsupported")}

  defp pair_expect({:pair, a, b}), do: {a, b}
  defp pair_expect(_), do: {nil, nil}

  defp emit_call(name, args, st, ind) do
    case Map.get(st.fun_by, name) do
      nil ->
        {:error, refuse(st, "unsupported")}

      fun ->
        params = Enum.map(fun.params, &IR.param_lay/1)

        if length(params) != length(args) do
          {:error, refuse(st, "unsupported")}
        else
          with {:ok, parts, st} <- emit_args(args, params, st, ind) do
            if Enum.any?(parts, &(&1.expr == :halt)) do
              {:ok, %{lines: Enum.flat_map(parts, & &1.lines), expr: :halt, lay: :never}, st}
            else
              vname = Map.fetch!(st.names, name)
              exprs = Enum.map(parts, & &1.expr)
              lines = Enum.flat_map(parts, & &1.lines)
              builder = MapSet.member?(st.builders, name)
              call_args = Enum.join(exprs, ", ")

              cond do
                builder and st.mode == :append ->
                  arg_s = if call_args == "", do: "", else: ", #{call_args}"
                  line = {ind, "#{vname}(mut #{st.out}#{arg_s})"}
                  {:ok, %{lines: lines ++ [line], expr: :appended, lay: :slice}, st}

                builder ->
                  {tmp, st} = fresh(st, "b")
                  st = mark_box(st, "[]u8")
                  arg_s = if call_args == "", do: "", else: ", #{call_args}"

                  more = [
                    {ind, "mut #{tmp} := []u8{}"},
                    {ind, "#{vname}(mut #{tmp}#{arg_s})"}
                  ]

                  {:ok, %{lines: lines ++ more, expr: tmp, lay: :slice}, st}

                st.mode == :append ->
                  call = "#{vname}(#{call_args})"

                  {:ok,
                   %{
                     lines: lines ++ [{ind, "#{st.out} << #{call}"}],
                     expr: :appended,
                     lay: :slice
                   }, st}

                true ->
                  {:ok, %{lines: lines, expr: "#{vname}(#{call_args})", lay: fun.ret}, st}
              end
            end
          end
        end
    end
  end

  defp emit_args(args, lays, st, ind) do
    saved_mode = st.mode
    saved_expect = st.expect

    Enum.zip(args, lays)
    |> Enum.reduce_while({:ok, [], st}, fn {tm, lay}, {:ok, acc, st} ->
      case emit_value(tm, %{st | mode: :value, expect: lay}, ind) do
        {:ok, p, st} ->
          {:cont, {:ok, acc ++ [p], %{st | mode: saved_mode, expect: saved_expect}}}

        {:error, _} = err ->
          {:halt, err}
      end
    end)
  end

  defp emit_con(dname, cname, args, st, ind) do
    case Map.get(st.ctors, {dname, cname}) do
      nil ->
        {:error, refuse(st, "unsupported")}

      %{v: v, fields: fields} ->
        if length(fields) != length(args) do
          {:error, refuse(st, "unsupported")}
        else
          with {:ok, parts, targs, st} <- emit_con_parts(dname, fields, args, st, ind) do
            if Enum.any?(parts, &(&1.expr == :halt)) do
              {:ok, %{lines: Enum.flat_map(parts, & &1.lines), expr: :halt, lay: :never}, st}
            else
              shape = Map.fetch!(st.shapes, dname)
              lines = Enum.flat_map(parts, & &1.lines)
              {expr, st} = con_expr(st, dname, v, fields, parts, shape, targs)

              st =
                if match?({:sum, _}, shape) or Enum.any?(fields, & &1.boxed),
                  do: mark_box(st, Map.fetch!(st.types, dname)),
                  else: st

              {:ok, %{lines: lines, expr: expr, lay: data_lay(dname, targs)}, st}
            end
          end
        end
    end
  end

  # Field expects are substituted with the instantiation we already
  # know. After the arguments are emitted, a parameter learned from an
  # argument replaces that guess, and the arguments are emitted again
  # from the initial state so a nullary tail is `List[u8](Lnil[u8]{})`
  # rather than `List[T]` and discarded pass-1 state does not leak.
  defp emit_con_parts(dname, fields, args, st, ind) do
    k = param_count(dname, st)
    slots = ground_slot_args(st.expect, dname, k, st)
    initial_lays = field_lays(fields, slots)

    with {:ok, parts, st1} <- emit_args(args, initial_lays, st, ind) do
      targs = resolve_targs(st, dname, fields, parts)
      learned = field_lays(fields, targs)

      if targs != [] and learned != initial_lays and
           not Enum.any?(parts, &(&1.expr == :halt)) do
        with {:ok, parts, st2} <- emit_args(args, learned, st, ind) do
          again = resolve_targs(st, dname, fields, parts)
          {:ok, parts, if(again == [], do: targs, else: again), st2}
        end
      else
        {:ok, parts, targs, st1}
      end
    end
  end

  defp field_lays(fields, args) do
    Enum.map(fields, fn %{lay: lay} -> subst(lay, args) end)
  end

  defp con_expr(st, dname, v, _fields, _parts, {:enum, _}, _targs) do
    {"#{Map.fetch!(st.types, dname)}.#{v}", st}
  end

  defp con_expr(st, dname, _v, fields, parts, {:struct, _, _}, targs) do
    struct_lit(st, Map.fetch!(st.types, dname), dname, fields, parts, targs)
  end

  defp con_expr(st, dname, v, fields, parts, {:sum, _}, targs) do
    {lit, st} = struct_lit(st, v, dname, fields, parts, targs)
    {thead, st} = generic_head(st, Map.fetch!(st.types, dname), dname, targs)
    {"#{thead}(#{lit})", st}
  end

  defp struct_lit(st, head, dname, fields, parts, targs) do
    {head, st} = generic_head(st, head, dname, targs)

    {inits, st} =
      fields
      |> Enum.zip(parts)
      |> Enum.map_reduce(st, fn {%{v: fv, boxed: boxed}, p}, st ->
        if boxed do
          {"#{fv}: muro__box(#{p.expr})", need(st, :box)}
        else
          {"#{fv}: #{p.expr}", st}
        end
      end)

    {"#{head}{#{Enum.join(inits, ", ")}}", st}
  end

  # Constructor arguments are this value's instantiation. A match
  # result type fills only parameters those arguments leave open.
  # A ground argument replaces the expected one, so `lcons (toU8 1)`
  # under an expected `List Nat` is `Lcons[u8]`. An erased parameter
  # is `:opaque` and still prints (`MuroUnit`). A bare letter does
  # not: it would be `List[T]` with `T` out of scope.
  defp resolve_targs(st, dname, fields, parts) do
    k = param_count(dname, st)

    if k == 0 do
      []
    else
      inferred =
        fields
        |> Enum.zip(parts)
        |> Enum.reduce(%{}, fn {%{lay: flay}, p}, acc ->
          learn_tparam(flay, p.lay, acc, st)
        end)

      expected = ground_slot_map(st.expect, dname, k, st)
      merged = Map.merge(expected, inferred, fn _i, _from_expect, from_arg -> from_arg end)

      if Enum.all?(0..(k - 1), &Map.has_key?(merged, &1)) do
        Enum.map(0..(k - 1), &Map.fetch!(merged, &1))
      else
        []
      end
    end
  end

  defp learn_tparam({:tparam, i}, lay, acc, st) do
    if ground_lay?(lay, st),
      do: Map.update(acc, i, lay, &prefer_lay(&1, lay, st)),
      else: acc
  end

  defp learn_tparam({:pair, a, b}, {:pair, la, lb}, acc, st),
    do: acc |> learn_tparam(a, la, st) |> learn_tparam(b, lb, st)

  defp learn_tparam({:opt, p}, {:opt, lp}, acc, st), do: learn_tparam(p, lp, acc, st)

  defp learn_tparam({:data, n, as}, {:data, n, las}, acc, st)
       when is_list(as) and is_list(las) and length(as) <= length(las) do
    Enum.zip(as, las)
    |> Enum.reduce(acc, fn {a, la}, acc -> learn_tparam(a, la, acc, st) end)
  end

  defp learn_tparam({:stream, s}, {:stream, ls}, acc, st), do: learn_tparam(s, ls, acc, st)

  defp learn_tparam({:stream, s, e}, {:stream, ls, le}, acc, st),
    do: acc |> learn_tparam(s, ls, st) |> learn_tparam(e, le, st)

  defp learn_tparam(_, _, acc, _st), do: acc

  defp ground_slot_map(expect, dname, k, st) do
    expect
    |> ground_slot_args(dname, k, st)
    |> Enum.with_index()
    |> Enum.reduce(%{}, fn
      {nil, _i}, acc -> acc
      {lay, i}, acc -> Map.put(acc, i, lay)
    end)
  end

  defp ground_slot_args({:data, dname, args}, dname, k, st) when is_list(args) do
    taken =
      args
      |> Enum.take(k)
      |> Enum.map(fn lay -> if slot_arg?(lay, st), do: lay, else: nil end)

    pad_slots(taken, k)
  end

  defp ground_slot_args(_, _, k, _st), do: List.duplicate(nil, k)

  # `:opaque` is the image of an erased parameter. A free `{:tparam, i}`
  # is not a slot: printing it names a letter that this function does
  # not bind.
  defp slot_arg?(k, _st)
       when k in [:nat, :unit, :string, :slice, :wbool, :u8, :u32, :u64, :i64, :opaque],
       do: true

  defp slot_arg?({:opt, p}, st), do: slot_arg?(p, st)
  defp slot_arg?({:pair, a, b}, st), do: slot_arg?(a, st) and slot_arg?(b, st)
  defp slot_arg?({:data, n}, st) when is_binary(n), do: not generic?(n, st)

  defp slot_arg?({:data, n, args}, st) when is_binary(n) and is_list(args) do
    length(args) >= param_count(n, st) and Enum.all?(args, &slot_arg?(&1, st))
  end

  defp slot_arg?({:stream, a}, st), do: slot_arg?(a, st)
  defp slot_arg?({:stream, a, b}, st), do: slot_arg?(a, st) and slot_arg?(b, st)
  defp slot_arg?(_, _), do: false

  defp pad_slots(list, k) when length(list) >= k, do: Enum.take(list, k)
  defp pad_slots(list, k), do: list ++ List.duplicate(nil, k - length(list))

  defp generic_head(st, head, dname, targs) do
    params = Map.get(st.tparams, dname, [])

    if params != [] and length(targs) >= length(params) do
      {rendered, st} =
        targs
        |> Enum.take(length(params))
        |> Enum.map_reduce(st, fn lay, st -> typ(lay, st) end)

      {"#{head}[#{Enum.join(rendered, ", ")}]", st}
    else
      {head, st}
    end
  end

  defp data_lay(dname, [_ | _] = targs), do: {:data, dname, targs}
  defp data_lay(dname, _), do: {:data, dname}

  defp expect_args({:data, dname, args}, dname), do: args
  defp expect_args(_, _), do: []

  defp subst({:tparam, i}, args), do: Enum.at(args, i, {:tparam, i})
  defp subst({:pair, a, b}, args), do: {:pair, subst(a, args), subst(b, args)}
  defp subst({:opt, p}, args), do: {:opt, subst(p, args)}
  defp subst({:data, n, as}, args), do: {:data, n, Enum.map(as, &subst(&1, args))}
  defp subst({:stream, s}, args), do: {:stream, subst(s, args)}
  defp subst({:stream, s, e}, args), do: {:stream, subst(s, args), subst(e, args)}
  defp subst(other, _), do: other

  defp emit_let(name, :erased, _grade, _val, body, st, ind) do
    emit_tm(body, %{st | erased: MapSet.put(st.erased, name)}, ind)
  end

  defp emit_let(name, lay, _grade, val, body, st, ind) do
    saved_mode = st.mode
    saved_expect = st.expect

    with {:ok, p, st} <- emit_value(val, %{st | mode: :value, expect: lay}, ind) do
      st = %{st | mode: saved_mode, expect: saved_expect}

      if p.expr == :halt do
        {:ok, p, st}
      else
        saved = st.locals
        used = free?(name, body)
        {v, st} = if used, do: claim_local(st, name), else: unused_local(st)
        st = if used, do: put_local(st, name, v, better_lay(p.lay, lay)), else: st
        # A local may not start with `_`. The blank `_` still evaluates
        # the binding, which is what an unused `let` has to do.
        line = {ind, "#{if used, do: v, else: "_"} := #{p.expr}"}

        with {:ok, b, st} <- emit_tm(body, st, ind) do
          {:ok, %{b | lines: p.lines ++ [line | b.lines]}, %{st | locals: saved}}
        end
      end
    end
  end

  defp better_lay({:data, n}, {:data, n, args}) when is_list(args), do: {:data, n, args}
  defp better_lay({:opt, a}, {:opt, b}), do: {:opt, better_lay(a, b)}
  defp better_lay(:opaque, lay) when lay not in [nil, :opaque, :fallback], do: lay
  defp better_lay(:fallback, lay) when lay not in [nil, :opaque, :fallback], do: lay
  defp better_lay(nil, lay), do: lay
  defp better_lay(play, _lay), do: play

  # Uses of the two binders under the body's expected type name the
  # scrutinee. A half the body does not use has no such use. The
  # layout stored on the pair open is that half's instantiation, so
  # a nullary `lnil` is still `List[u8](Lnil[u8]{})`. A later match
  # result is not that layout.
  defp emit_letp(a, b, e, body, scrut_lay, st, ind) do
    saved_mode = st.mode
    saved_expect = st.expect

    scrut_expect =
      letp_scrut_expect(a, b, body, saved_expect, st)
      |> fill_scrut_lay(scrut_lay, st)

    with {:ok, p, st} <- emit_value(e, %{st | mode: :value, expect: scrut_expect}, ind) do
      st = %{st | mode: saved_mode, expect: saved_expect}

      if p.expr == :halt do
        {:ok, p, st}
      else
        saved = st.locals
        {pv, st} = fresh(st, "p")
        {la, lb} = pair_halves(p.lay)
        a_used = a != b and free?(a, body)
        b_used = free?(b, body)
        {va, st} = if a_used, do: claim_local(st, a), else: unused_local(st)
        {vb, st} = if b_used, do: claim_local(st, b), else: unused_local(st)
        st = if a_used, do: put_local(st, a, va, la), else: st
        st = if b_used, do: put_local(st, b, vb, lb), else: st
        # Same blank as `emit_let`: V rejects `_muro__u_N` as a local.
        fa = if a_used, do: va, else: "_"
        fb = if b_used, do: vb, else: "_"

        lines = [
          {ind, "#{pv} := #{p.expr}"},
          {ind, "#{fa} := #{pv}.fst"},
          {ind, "#{fb} := #{pv}.snd"}
        ]

        with {:ok, body_p, st} <- emit_tm(body, st, ind) do
          {:ok, %{body_p | lines: p.lines ++ lines ++ body_p.lines}, %{st | locals: saved}}
        end
      end
    end
  end

  defp pair_halves({:pair, a, b}), do: {a, b}
  defp pair_halves(_), do: {:opaque, :opaque}

  defp letp_scrut_expect(a, b, body, expect, st) do
    found = demand_lays(body, expect, %{}, MapSet.new(), st)
    pair_demand(found, a, b)
  end

  # When both binders share one name (`let (x, x) = e in body`), the
  # second binder shadows the first, so the first half has no use in
  # `body` and keeps `nil` for `fill_scrut_lay/3` to fill.
  defp pair_demand(found, a, b) do
    la = if a == b, do: nil, else: Map.get(found, a)
    pair_or_nil(la, Map.get(found, b))
  end

  # A missing half is a hole, not a payload. Callers still pass the
  # pair through so the known half keeps its type. The hole is filled
  # from the scrutinee layout, not from a later match result. A
  # constructor field can still name a parameter the layout left open.
  defp pair_or_nil(nil, nil), do: nil
  defp pair_or_nil(a, b), do: {:pair, a, b}

  defp fill_scrut_lay(expect, nil, _st), do: expect

  defp fill_scrut_lay(nil, stored, st) do
    if ground_lay?(stored, st), do: stored, else: nil
  end

  defp fill_scrut_lay({:pair, a, b}, {:pair, sa, sb}, st) do
    {:pair, fill_hole(a, sa, st), fill_hole(b, sb, st)}
  end

  defp fill_scrut_lay(expect, _stored, _st), do: expect

  defp fill_hole(nil, stored, st) do
    if ground_lay?(stored, st), do: stored, else: nil
  end

  defp fill_hole(found, _stored, _st), do: found

  defp demand_lays({:var, name}, lay, acc, shadowed, st) do
    note_lay(acc, name, lay, shadowed, st)
  end

  defp demand_lays({:pair, x, y}, {:pair, ex, ey}, acc, shadowed, st) do
    acc = demand_lays(x, ex, acc, shadowed, st)
    demand_lays(y, ey, acc, shadowed, st)
  end

  defp demand_lays({:pair, x, y}, _expect, acc, shadowed, st) do
    acc = demand_lays(x, nil, acc, shadowed, st)
    demand_lays(y, nil, acc, shadowed, st)
  end

  defp demand_lays({:let, name, lay, _grade, val, body}, expect, acc, shadowed, st) do
    acc = demand_lays(val, lay, acc, shadowed, st)
    demand_lays(body, expect, acc, MapSet.put(shadowed, name), st)
  end

  # A nested pair open's binders hide an outer name of the same
  # spelling. Uses in its body type this scrutinee. The scrutinee
  # itself is still outside those binders.
  defp demand_lays({:letp, a, b, _lay, e, body}, expect, acc, shadowed, st) do
    demand_lays({:letp, a, b, e, body}, expect, acc, shadowed, st)
  end

  defp demand_lays({:letp, a, b, e, body}, expect, acc, shadowed, st) do
    open = shadowed |> MapSet.delete(a) |> MapSet.delete(b)
    found = demand_lays(body, expect, %{}, open, st)
    acc = demand_lays(e, pair_demand(found, a, b), acc, shadowed, st)
    found = Map.drop(found, [a, b])
    Map.merge(found, acc, fn _name, inner, outer -> prefer_lay(outer, inner, st) end)
  end

  defp demand_lays({:lam, name, _lay, _grade, body}, expect, acc, shadowed, st) do
    ret =
      case expect do
        {:fn, _, r} -> r
        _ -> nil
      end

    demand_lays(body, ret, acc, MapSet.put(shadowed, name), st)
  end

  defp demand_lays({:wrd, _k, :some, [arg]}, {:opt, inner}, acc, shadowed, st) do
    demand_lays(arg, inner, acc, shadowed, st)
  end

  defp demand_lays({:wrd, _k, _op, args}, _expect, acc, shadowed, st) when is_list(args) do
    Enum.reduce(args, acc, &demand_lays(&1, nil, &2, shadowed, st))
  end

  defp demand_lays({:call, name, args}, _expect, acc, shadowed, st) do
    lays =
      case Map.get(st.fun_by, name) do
        nil -> []
        fun -> Enum.map(fun.params, &IR.param_lay/1)
      end

    zip_demand(args, lays, acc, shadowed, st)
  end

  defp demand_lays({:con, dname, cname, args}, expect, acc, shadowed, st) do
    lays =
      case Map.get(st.ctors, {dname, cname}) do
        %{fields: fields} ->
          eargs = expect_args(expect, dname)
          Enum.map(fields, fn %{lay: lay} -> subst(lay, eargs) end)

        _ ->
          []
      end

    zip_demand(args, lays, acc, shadowed, st)
  end

  # The V image stores a concrete data scrutinee as `{:data, Name, args}`.
  # A bare `{:data, Name}` or an `{:opt, :opaque}` still has no payload.
  # Arm binders recover that instantiation. The match result does not:
  # `List Nat` does not turn a `List U8` scrutinee into `List[u64]`.
  # A ground kind argument stays, including when the only use is a
  # binder hidden by an outer name (`toNat` and `eqi` do not name it).
  # An open kind is not a stand-in for that use. `unshadow` still reads
  # the arm when the kind is not concrete.
  defp demand_lays({:match, scrut, kind, arms}, expect, acc, shadowed, st) do
    lay = binder_scrut_lay(scrut, kind, arms, expect, shadowed, st)
    acc = demand_lays(scrut, lay, acc, shadowed, st)
    demand_arms(arms, expect, acc, shadowed, st)
  end

  defp demand_lays({:match, scrut, arms}, expect, acc, shadowed, st) when is_list(arms) do
    demand_lays({:match, scrut, nil, arms}, expect, acc, shadowed, st)
  end

  defp demand_lays(_tm, _expect, acc, _shadowed, _st), do: acc

  defp zip_demand(args, lays, acc, shadowed, st) do
    pad = List.duplicate(nil, max(length(args) - length(lays), 0))

    args
    |> Enum.zip(lays ++ pad)
    |> Enum.reduce(acc, fn {arg, lay}, acc -> demand_lays(arg, lay, acc, shadowed, st) end)
  end

  defp demand_arms(arms, expect, acc, shadowed, st) do
    Enum.reduce(arms, acc, fn {:arm, _, binders, body}, acc ->
      sh = Enum.reduce(binders, shadowed, &MapSet.put(&2, &1))
      demand_lays(body, expect, acc, sh, st)
    end)
  end

  defp scrut_lay(lay) when lay in [:nat, :wbool, :string, :slice, :unit], do: lay
  defp scrut_lay({:opt, _} = lay), do: lay
  defp scrut_lay({:data, _, _} = lay), do: lay
  defp scrut_lay({:data, name}) when is_binary(name), do: {:data, name}
  defp scrut_lay(_), do: nil

  # An argument-less `{:data, Name}` is a finished layout only when
  # Name has no type parameters. A generic Name stays open so a later
  # `{:data, Name, args}` with ground arguments can replace it.
  defp ground_lay?(k, _st)
       when k in [:nat, :unit, :string, :slice, :wbool, :u8, :u32, :u64, :i64],
       do: true

  defp ground_lay?({:opt, p}, st), do: ground_lay?(p, st)
  defp ground_lay?({:pair, a, b}, st), do: ground_lay?(a, st) and ground_lay?(b, st)
  defp ground_lay?({:data, n}, st) when is_binary(n), do: not generic?(n, st)

  defp ground_lay?({:data, n, args}, st) when is_binary(n) and is_list(args) do
    length(args) >= param_count(n, st) and Enum.all?(args, &ground_lay?(&1, st))
  end

  defp ground_lay?({:stream, a}, st), do: ground_lay?(a, st)
  defp ground_lay?({:stream, a, b}, st), do: ground_lay?(a, st) and ground_lay?(b, st)
  defp ground_lay?(_, _st), do: false

  defp generic?(name, st), do: param_count(name, st) > 0
  defp param_count(name, st), do: length(Map.get(st.tparams, name, []))

  defp note_lay(acc, name, lay, shadowed, st) do
    cond do
      MapSet.member?(shadowed, name) ->
        acc

      not ground_lay?(lay, st) ->
        acc

      true ->
        case Map.get(acc, name) do
          nil -> Map.put(acc, name, lay)
          old -> Map.put(acc, name, prefer_lay(old, lay, st))
        end
    end
  end

  defp prefer_lay(nil, lay, _st), do: lay
  defp prefer_lay(lay, nil, _st), do: lay
  defp prefer_lay(:opaque, lay, st), do: if(ground_lay?(lay, st), do: lay, else: :opaque)
  defp prefer_lay(:fallback, lay, st), do: if(ground_lay?(lay, st), do: lay, else: :fallback)

  defp prefer_lay(old, new, st) do
    if refines_lay?(new, old, st), do: new, else: old
  end

  defp refines_lay?({:data, n, args}, {:data, n}, st) when is_list(args) do
    generic?(n, st) and ground_lay?({:data, n, args}, st)
  end

  defp refines_lay?({:data, n, args}, {:data, n, old}, st)
       when is_list(args) and is_list(old) and length(args) == length(old) do
    pairs = Enum.zip(args, old)

    Enum.any?(pairs, fn {n, o} -> refines_lay?(n, o, st) end) and
      Enum.all?(pairs, fn {n, o} -> n == o or refines_lay?(n, o, st) end)
  end

  defp refines_lay?({:opt, n}, {:opt, o}, st) do
    refines_lay?(n, o, st) or (o in [:opaque, :fallback] and ground_lay?(n, st))
  end

  defp refines_lay?({:pair, a, b}, {:pair, c, d}, st) do
    (a == c or refines_lay?(a, c, st)) and (b == d or refines_lay?(b, d, st)) and
      (refines_lay?(a, c, st) or refines_lay?(b, d, st))
  end

  defp refines_lay?({:stream, n}, {:stream, o}, st), do: refines_lay?(n, o, st)

  defp refines_lay?({:stream, a, b}, {:stream, c, d}, st) do
    (a == c or refines_lay?(a, c, st)) and (b == d or refines_lay?(b, d, st)) and
      (refines_lay?(a, c, st) or refines_lay?(b, d, st))
  end

  defp refines_lay?(_new, _old, _st), do: false

  defp binder_scrut_lay({:var, name}, kind, arms, expect, shadowed, st) do
    if MapSet.member?(shadowed, name) do
      scrut_lay(kind)
    else
      base = scrut_lay(kind)
      recovered = arms_scrut_lay(base, arms, expect, shadowed, st)

      base =
        if open_hidden?(base, arms, recovered, shadowed, st) do
          opened_kind(base)
        else
          base
        end

      base
      |> prefer_lay(recovered, st)
      |> prefer_lay(motive_scrut_lay(base, expect, st), st)
    end
  end

  defp binder_scrut_lay(_scrut, kind, _arms, _expect, _shadowed, _st), do: scrut_lay(kind)

  # The match result does not instantiate a bare generic scrutinee.
  # Arm binders recover that instantiation. A non-generic scrutinee is
  # already `{:data, Name}`, and a result of some other shape does not
  # replace it.
  defp motive_scrut_lay({:data, name}, _expect, _st) when is_binary(name), do: nil

  defp motive_scrut_lay(base, expect, st) do
    if refines_lay?(expect, base, st), do: expect, else: nil
  end

  defp arms_scrut_lay({:opt, pay}, arms, expect, shadowed, st) do
    if ground_lay?(pay, st) do
      nil
    else
      case find_arm(arms, "wsome") do
        {:arm, "wsome", [name], body} when is_binary(name) ->
          # The arm binder hides an outer binder of the same name.
          open = unshadow(shadowed, [name])
          lay = demand_lays(body, expect, %{}, open, st) |> Map.get(name)
          if ground_lay?(lay, st), do: {:opt, lay}, else: nil

        _ ->
          nil
      end
    end
  end

  defp arms_scrut_lay({:data, name}, arms, expect, shadowed, st) do
    recover_data(name, [], arms, expect, shadowed, st)
  end

  defp arms_scrut_lay({:data, name, args}, arms, expect, shadowed, st) when is_list(args) do
    recover_data(name, args, arms, expect, shadowed, st)
  end

  defp arms_scrut_lay(_kind, _arms, _expect, _shadowed, _st), do: nil

  defp recover_data(name, kind_args, arms, expect, shadowed, st) do
    k = param_count(name, st)
    blocked = blocked_params(name, arms, shadowed, st)

    cond do
      k == 0 ->
        nil

      # The layout already names every parameter, and no free arm
      # binder is hidden. A nullary `lnil` has nothing else to ask.
      ground_lay?({:data, name, kind_args}, st) and MapSet.size(blocked) == 0 ->
        nil

      true ->
        solved = solve_params(name, arms, expect, shadowed, st)

        args =
          Enum.map(0..(k - 1), fn i ->
            kind = Enum.at(kind_args, i)

            # A hidden field's use is not visible until `unshadow`. An
            # open kind argument must not stand in for it. A ground
            # argument is already the scrutinee's instantiation.
            kind =
              if MapSet.member?(blocked, i) and not ground_lay?(kind, st),
                do: nil,
                else: kind

            prefer_lay(kind, Map.get(solved, i), st)
          end)

        if Enum.all?(args, &ground_lay?(&1, st)), do: {:data, name, args}, else: nil
    end
  end

  # `unshadow` drops these names before the arm body is read. Until
  # then the use is invisible, so an open kind argument must not fill
  # the parameter that field would have named. A ground kind argument
  # is kept in `recover_data`.
  defp blocked_params(name, arms, shadowed, st) do
    Enum.reduce(arms, MapSet.new(), fn {:arm, cname, binders, body}, acc ->
      case Map.get(st.ctors, {name, cname}) do
        %{fields: fields} ->
          binders
          |> Enum.zip(fields)
          |> Enum.reduce(acc, fn {bname, %{lay: flay}}, acc ->
            if hidden_free?(bname, body, shadowed) do
              MapSet.union(acc, tparam_ix(flay))
            else
              acc
            end
          end)

        _ ->
          acc
      end
    end)
  end

  defp hidden_free?(name, body, shadowed) do
    is_binary(name) and name != "_" and MapSet.member?(shadowed, name) and free?(name, body)
  end

  defp tparam_ix({:tparam, i}), do: MapSet.new([i])
  defp tparam_ix({:pair, a, b}), do: MapSet.union(tparam_ix(a), tparam_ix(b))
  defp tparam_ix({:opt, a}), do: tparam_ix(a)

  defp tparam_ix({:data, _, args}) when is_list(args) do
    Enum.reduce(args, MapSet.new(), &MapSet.union(tparam_ix(&1), &2))
  end

  defp tparam_ix({:stream, a}), do: tparam_ix(a)
  defp tparam_ix({:stream, a, b}), do: MapSet.union(tparam_ix(a), tparam_ix(b))
  defp tparam_ix(_), do: MapSet.new()

  # A ground kind is the scrutinee's instantiation. Hiding a binder
  # does not drop it. An open kind is still dropped, so `unshadow`
  # can read the use. The open kind is not a stand-in for that use.
  defp open_hidden?({:data, name, args} = lay, arms, recovered, shadowed, st)
       when is_binary(name) and is_list(args) do
    not ground_lay?(lay, st) and open_hidden?({:data, name}, arms, recovered, shadowed, st)
  end

  defp open_hidden?({:data, name}, arms, recovered, shadowed, st) when is_binary(name) do
    not ground_lay?(recovered, st) and MapSet.size(blocked_params(name, arms, shadowed, st)) > 0
  end

  defp open_hidden?(_, _, _, _, _), do: false

  defp opened_kind({:data, name, _args}) when is_binary(name), do: {:data, name}
  defp opened_kind(other), do: other

  defp solve_params(name, arms, expect, shadowed, st) do
    Enum.reduce(arms, %{}, fn {:arm, cname, binders, body}, acc ->
      case Map.get(st.ctors, {name, cname}) do
        %{fields: fields} ->
          # Drop the arm binders from the shadowed set first. An outer
          # `suc h` must not hide `lcons h t`, or the use of `h` never
          # recovers the element type.
          found = demand_lays(body, expect, %{}, unshadow(shadowed, binders), st)
          got = Enum.map(binders, &Map.get(found, &1))

          fields
          |> Enum.zip(got)
          |> Enum.reduce(acc, fn
            {%{lay: flay}, glay}, acc when glay != nil -> unify_field(flay, glay, acc, st)
            _, acc -> acc
          end)

        _ ->
          acc
      end
    end)
  end

  defp unify_field({:tparam, i}, lay, acc, st) do
    if ground_lay?(lay, st),
      do: Map.update(acc, i, lay, &prefer_lay(&1, lay, st)),
      else: acc
  end

  defp unify_field({:pair, a, b}, {:pair, la, lb}, acc, st) do
    acc = unify_field(a, la, acc, st)
    unify_field(b, lb, acc, st)
  end

  defp unify_field({:opt, a}, {:opt, la}, acc, st), do: unify_field(a, la, acc, st)

  defp unify_field({:data, n, as}, {:data, n, las}, acc, st)
       when is_list(as) and is_list(las) do
    as
    |> Enum.zip(las)
    |> Enum.reduce(acc, fn {a, la}, acc -> unify_field(a, la, acc, st) end)
  end

  defp unify_field({:stream, a}, {:stream, la}, acc, st), do: unify_field(a, la, acc, st)

  defp unify_field({:stream, a, b}, {:stream, la, lb}, acc, st) do
    acc = unify_field(a, la, acc, st)
    unify_field(b, lb, acc, st)
  end

  defp unify_field(_field, _got, acc, _st), do: acc

  defp unshadow(shadowed, binders) do
    Enum.reduce(binders, shadowed, fn
      name, acc when is_binary(name) and name != "_" -> MapSet.delete(acc, name)
      _, acc -> acc
    end)
  end

  defp shared_arm_expect(arms, kind, expect, st) do
    merged = infer_arms(arms, kind, expect, st)
    lay = unwrap_lay(merged)

    cond do
      lay in [nil, :opaque, :fallback] ->
        expect

      forced_lay?(merged) ->
        lay

      refines_lay?(lay, expect, st) ->
        lay

      expect in [nil, :opaque, :fallback] and ground_lay?(lay, st) ->
        lay

      true ->
        expect
    end
  end

  defp infer_arms(arms, kind, expect, st) do
    Enum.reduce(arms, seed_lay(expect), fn
      {:arm, cname, binders, body}, acc ->
        st_arm = infer_arm_st(kind, cname, binders, st)
        combine_lay(acc, infer_term(body, expect, st_arm), st)

      _, acc ->
        acc
    end)
  end

  defp infer_arm_st(kind, cname, binders, st) do
    st = drop_locals(st, binders)

    case {kind, cname, binders} do
      {:nat, "suc", [name]} when is_binary(name) and name != "_" ->
        put_local(st, name, name, :nat)

      {{:opt, pay}, "wsome", [name]} when is_binary(name) and name != "_" ->
        if ground_lay?(pay, st), do: put_local(st, name, name, pay), else: st

      {{:data, dname}, cname, binders} ->
        infer_ctor_locals(dname, [], cname, binders, st)

      {{:data, dname, args}, cname, binders} when is_list(args) ->
        infer_ctor_locals(dname, args, cname, binders, st)

      _ ->
        st
    end
  end

  defp infer_ctor_locals(dname, args, cname, binders, st) do
    case Map.get(st.ctors, {dname, cname}) do
      %{fields: fields} ->
        binders
        |> Enum.zip(fields)
        |> Enum.reduce(st, fn {name, %{lay: flay}}, st ->
          lay = subst(flay, args)

          if is_binary(name) and name != "_" and ground_lay?(lay, st) do
            put_local(st, name, name, lay)
          else
            st
          end
        end)

      _ ->
        st
    end
  end

  defp drop_locals(st, binders) do
    %{
      st
      | locals: Map.drop(st.locals, binders),
        erased: Enum.reduce(binders, st.erased, &MapSet.delete(&2, &1))
    }
  end

  defp seed_lay({:pair, a, b}), do: {:components, [seed_lay(a), seed_lay(b)]}
  defp seed_lay(expect), do: {expect, false}

  defp infer_term({:pair, a, b}, expect, st) do
    {ea, eb} = pair_expect(expect)
    {:components, [infer_term(a, ea, st), infer_term(b, eb, st)]}
  end

  defp infer_term({:con, dname, cname, args}, expect, st) do
    case Map.get(st.ctors, {dname, cname}) do
      %{fields: fields} when length(fields) == length(args) ->
        infer_con_lay(dname, fields, args, expect, st)

      _ ->
        {expect, false}
    end
  end

  defp infer_term({:wrd, k, {:of, _}, _}, _expect, _st), do: {word_lay(k), false}
  defp infer_term({:wrd, k, {:lit, _, _}, _}, _expect, _st), do: {word_lay(k), false}
  defp infer_term({:wrd, _, true, _}, _expect, _st), do: {:wbool, false}
  defp infer_term({:wrd, _, false, _}, _expect, _st), do: {:wbool, false}

  defp infer_term({:wrd, _k, :none, _}, {:opt, inner}, st) do
    if ground_lay?(inner, st), do: {{:opt, inner}, false}, else: {{:opt, :opaque}, false}
  end

  defp infer_term({:wrd, _k, :none, _}, _expect, _st), do: {{:opt, :opaque}, false}

  defp infer_term({:wrd, k, :some, [arg]}, expect, st) do
    inner =
      case expect do
        {:opt, p} -> p
        _ -> nil
      end

    k_lay = if k == :opaque, do: nil, else: refine_lay(k, inner)
    arg_expect = prefer_concrete(inner, k_lay, st)
    {lay, forced} = normalize_infer(infer_term(arg, arg_expect, st))
    lay = prefer_concrete(lay, k_lay, st)
    learned = forced or (ground_lay?(lay, st) and lay != inner)
    {{:opt, lay}, learned}
  end

  defp infer_term({:wrd, k, op, _}, expect, _st) when op in [:cadd, :csub, :cmul, :div, :rem] do
    lay = {:opt, word_lay(k)}
    {lay, lay != expect}
  end

  defp infer_term({:wrd, _k, op, _}, _expect, _st) when op in [:eq, :lt, :le], do: {:wbool, false}
  defp infer_term({:wrd, _k, :ton, _}, _expect, _st), do: {:nat, false}
  defp infer_term({:wrd, k, _, _}, _expect, _st), do: {word_lay(k), false}

  defp infer_term({:bget, _, _}, expect, _st), do: {{:opt, :u8}, {:opt, :u8} != expect}
  defp infer_term({:str, _}, _expect, _st), do: {:string, false}
  defp infer_term({:scat, _, _}, _expect, _st), do: {:string, false}
  defp infer_term({:slen, _}, _expect, _st), do: {:nat, false}
  defp infer_term({:seq, _, _}, _expect, _st), do: {:wbool, false}
  defp infer_term({:beq, _, _}, _expect, _st), do: {:wbool, false}
  defp infer_term({:blen, _}, _expect, _st), do: {:u64, false}

  defp infer_term({tag, _, _}, _expect, _st) when tag in [:bcat, :btil, :baft],
    do: {:slice, false}

  defp infer_term({:bsub, _, _, _}, _expect, _st), do: {:slice, false}
  defp infer_term({:byt, _}, _expect, _st), do: {:slice, false}
  defp infer_term({:sbytes, _}, _expect, _st), do: {:slice, false}

  defp infer_term(:ze, _expect, _st), do: {:nat, false}
  defp infer_term({:nat, n}, _expect, _st) when is_integer(n), do: {:nat, false}
  defp infer_term({:su, _}, _expect, _st), do: {:nat, false}
  defp infer_term(:tt, _expect, _st), do: {:unit, false}

  defp infer_term({:var, name}, expect, st) do
    case lookup(st, name) do
      {:ok, _, lay} ->
        out = prefer_concrete(lay, expect, st)
        {out, ground_lay?(lay, st) and lay != expect}

      _ ->
        {expect, false}
    end
  end

  defp infer_term({:call, name, _args}, expect, st) do
    case Map.get(st.fun_by, name) do
      %{ret: ret} ->
        out = prefer_concrete(ret, expect, st)
        {out, ground_lay?(ret, st) and ret != expect}

      _ ->
        {expect, false}
    end
  end

  defp infer_term({:match, _, kind, arms}, expect, st), do: infer_arms(arms, kind, expect, st)

  defp infer_term({:match, _, arms}, expect, st) when is_list(arms),
    do: infer_arms(arms, nil, expect, st)

  defp infer_term({:let, name, :erased, _grade, _val, body}, expect, st) do
    infer_term(body, expect, drop_locals(st, [name]))
  end

  defp infer_term({:let, name, lay, _grade, val, body}, expect, st) do
    {vlay, _} = normalize_infer(infer_term(val, lay, st))
    b_lay = better_lay(vlay, lay)
    st_body = st |> drop_locals([name]) |> put_local(name, name, b_lay)
    infer_term(body, expect, st_body)
  end

  defp infer_term({:letp, a, b, _e, body}, expect, st) do
    infer_term(body, expect, drop_locals(st, [a, b]))
  end

  defp infer_term({:letp, a, b, lay, _e, body}, expect, st) do
    {la, lb} = pair_halves(lay)

    st_body =
      st
      |> drop_locals([a, b])
      |> put_local(a, a, la)
      |> put_local(b, b, lb)

    infer_term(body, expect, st_body)
  end

  defp infer_term(_tm, expect, _st), do: {expect, false}

  defp infer_con_lay(dname, fields, args, expect, st) do
    if param_count(dname, st) == 0 do
      {{:data, dname}, false}
    else
      infer_generic_con(dname, fields, args, expect, st)
    end
  end

  defp infer_generic_con(dname, fields, args, expect, st) do
    k = param_count(dname, st)
    eargs = ground_slot_args(expect, dname, k, st)

    {inferred, forced} =
      Enum.zip(fields, args)
      |> Enum.reduce({%{}, false}, fn {%{lay: flay}, arg}, {acc, forced} ->
        slot = subst(flay, eargs)
        {alay, _} = normalize_infer(infer_term(arg, slot, st))
        learn_forced(flay, alay, eargs, acc, forced, st)
      end)

    args_out = Enum.map(0..(k - 1), fn i -> Map.get(inferred, i) || Enum.at(eargs, i) end)

    if Enum.all?(args_out, &ground_lay?(&1, st)) do
      {{:data, dname, args_out}, forced}
    else
      {expect || {:data, dname}, false}
    end
  end

  defp learn_forced({:tparam, i}, lay, eargs, acc, forced, st) do
    if ground_lay?(lay, st) and Enum.at(eargs, i) != lay do
      {Map.put(acc, i, lay), true}
    else
      {acc, forced}
    end
  end

  defp learn_forced({:pair, a, b}, {:pair, la, lb}, eargs, acc, forced, st) do
    {acc, forced} = learn_forced(a, la, eargs, acc, forced, st)
    learn_forced(b, lb, eargs, acc, forced, st)
  end

  defp learn_forced({:opt, a}, {:opt, la}, eargs, acc, forced, st),
    do: learn_forced(a, la, eargs, acc, forced, st)

  defp learn_forced({:data, n, as}, {:data, n, las}, eargs, acc, forced, st)
       when is_list(as) and is_list(las) do
    Enum.zip(as, las)
    |> Enum.reduce({acc, forced}, fn {a, la}, {acc, forced} ->
      learn_forced(a, la, eargs, acc, forced, st)
    end)
  end

  defp learn_forced({:stream, a}, {:stream, la}, eargs, acc, forced, st),
    do: learn_forced(a, la, eargs, acc, forced, st)

  defp learn_forced({:stream, a, b}, {:stream, la, lb}, eargs, acc, forced, st) do
    {acc, forced} = learn_forced(a, la, eargs, acc, forced, st)
    learn_forced(b, lb, eargs, acc, forced, st)
  end

  defp learn_forced(_flay, _alay, _eargs, acc, forced, _st), do: {acc, forced}

  defp prefer_concrete(lay, expect, st) do
    cond do
      ground_lay?(lay, st) -> lay
      refines_lay?(expect, lay, st) -> expect
      lay not in [nil, :opaque, :fallback] -> lay
      true -> expect
    end
  end

  defp normalize_infer({:components, _} = c), do: {unwrap_lay(c), forced_lay?(c)}
  defp normalize_infer({lay, forced}) when is_boolean(forced), do: {lay, forced}

  defp combine_lay({:components, as}, {:components, bs}, st) when length(as) == length(bs) do
    {:components, Enum.zip(as, bs) |> Enum.map(fn {a, b} -> combine_lay(a, b, st) end)}
  end

  defp combine_lay(a, b, st), do: combine_tagged(as_tagged(a), as_tagged(b), st)

  defp combine_tagged({l1, f1}, {l2, f2}, st) do
    cond do
      l1 == l2 -> {l1, f1 or f2}
      hole_lay?(l2) -> {l1, f1}
      hole_lay?(l1) -> {l2, f2}
      refines_lay?(l2, l1, st) -> {l2, f2}
      refines_lay?(l1, l2, st) -> {l1, f1}
      f2 and not f1 -> {l2, true}
      f1 and not f2 -> {l1, true}
      true -> {l1, f1}
    end
  end

  defp as_tagged({:components, _} = c), do: {unwrap_lay(c), forced_lay?(c)}
  defp as_tagged({_lay, forced} = tagged) when is_boolean(forced), do: tagged

  defp unwrap_lay({:components, [a, b]}), do: {:pair, unwrap_lay(a), unwrap_lay(b)}
  defp unwrap_lay({:components, [a | _]}), do: unwrap_lay(a)
  defp unwrap_lay({lay, forced}) when is_boolean(forced), do: lay

  defp forced_lay?({:components, xs}), do: Enum.any?(xs, &forced_lay?/1)
  defp forced_lay?({_lay, forced}) when is_boolean(forced), do: forced

  defp hole_lay?(lay), do: lay in [nil, :opaque, :fallback]

  defp emit_match(scrut, kind, arms, st, ind) do
    saved_mode = st.mode
    saved_expect = st.expect
    scrut_expect = scrut_expect(kind, st)

    with {:ok, p, st} <- emit_value(scrut, %{st | mode: :value, expect: scrut_expect}, ind) do
      st = %{st | mode: saved_mode, expect: saved_expect}

      if p.expr == :halt do
        {:ok, p, st}
      else
        {sv, lines, st} = as_name(p, st, ind)
        kind = kind || infer_kind(p.lay, arms)
        arm_kind = prefer_lay(kind, p.lay, st)
        # Arms of one `if` must share a type. A nullary `lnil` has no
        # argument to name `U8`; the `lcons` beside it does. That
        # instantiation wins over a hole and over a match result that
        # names a different instantiation of the same data type.
        st = %{st | expect: shared_arm_expect(arms, arm_kind, saved_expect, st)}
        emit_match_kind(sv, lines, kind, p.lay, arms, st, ind)
      end
    end
  end

  defp scrut_expect({:data, _, _} = kind, _st), do: kind

  defp scrut_expect({:opt, pay} = kind, st) do
    if ground_lay?(pay, st), do: kind, else: nil
  end

  defp scrut_expect(_kind, _st), do: nil

  defp infer_kind(:nat, _), do: :nat
  defp infer_kind(:wbool, _), do: :wbool
  defp infer_kind({:opt, p}, _), do: {:opt, p}
  defp infer_kind({:data, "Atom"}, _), do: :atom
  defp infer_kind({:data, name}, _), do: {:data, name}
  defp infer_kind({:data, name, _}, _), do: {:data, name}
  defp infer_kind(_, [{:arm, "zero", _, _}, {:arm, "suc", _, _}]), do: :nat
  defp infer_kind(_, [{:arm, "wtrue", _, _}, {:arm, "wfalse", _, _}]), do: :wbool
  defp infer_kind(_, [{:arm, "wsome", _, _}, {:arm, "wnone", _, _}]), do: {:opt, :opaque}
  defp infer_kind(_, _), do: :unknown

  defp emit_match_kind(sv, lines, :nat, _slay, arms, st, ind) do
    z = find_arm(arms, "zero")
    s = find_arm(arms, "suc")

    if z == nil or s == nil do
      {:error, refuse(st, "unsupported")}
    else
      emit_if(sv, lines, "#{sv} == u64(0)", z, s, st, ind, fn
        :t, st, _ind -> {[], st}
        :f, st, ind -> bind_suc(sv, s, st, ind)
      end)
    end
  end

  defp emit_match_kind(sv, lines, :wbool, _slay, arms, st, ind) do
    t = find_arm(arms, "wtrue")
    f = find_arm(arms, "wfalse")

    if t == nil or f == nil do
      {:error, refuse(st, "unsupported")}
    else
      emit_if(sv, lines, sv, t, f, st, ind, fn _side, st, _ind -> {[], st} end)
    end
  end

  defp emit_match_kind(sv, lines, {:opt, pay}, slay, arms, st, ind) do
    some = find_arm(arms, "wsome")
    none = find_arm(arms, "wnone")
    pay = if pay == :opaque, do: opt_pay(slay), else: pay

    if some == nil or none == nil do
      {:error, refuse(st, "unsupported")}
    else
      emit_if(sv, lines, "#{sv}.ok", some, none, st, ind, fn
        :t, st, ind -> bind_one(sv, some, pay, st, ind, "val")
        :f, st, _ind -> {[], st}
      end)
    end
  end

  defp emit_match_kind(sv, lines, {:data, dname}, slay, arms, st, ind) do
    case Map.get(st.shapes, dname) do
      nil -> {:error, refuse(st, "unsupported")}
      shape -> emit_data_match(sv, lines, dname, slay, shape, arms, st, ind)
    end
  end

  defp emit_match_kind(sv, lines, {:data, dname, _args}, slay, arms, st, ind) do
    emit_match_kind(sv, lines, {:data, dname}, slay, arms, st, ind)
  end

  defp emit_match_kind(sv, lines, :atom, _slay, arms, st, ind) do
    emit_data_match(sv, lines, "Atom", {:data, "Atom"}, Map.get(st.shapes, "Atom"), arms, st, ind)
  end

  defp emit_match_kind(_sv, _lines, _kind, _slay, _arms, st, _ind),
    do: {:error, refuse(st, "unsupported")}

  defp opt_pay({:opt, p}), do: p
  defp opt_pay(_), do: :opaque

  defp emit_if(sv, lines, cond_s, tarm, farm, st, ind, binds_of) do
    saved = st.locals
    saved_mode = st.mode
    saved_expect = st.expect
    {tbinds, st_t} = binds_of.(:t, st, ind + 1)

    with {:ok, tpart, st_t} <- arm_body(tarm, st_t, ind + 1) do
      st_mid = %{st_t | locals: saved, mode: saved_mode, expect: saved_expect}
      {fbinds, st_f} = binds_of.(:f, st_mid, ind + 1)

      with {:ok, fpart, st_f} <- arm_body(farm, st_f, ind + 1) do
        join_if(
          lines,
          cond_s,
          tbinds,
          fbinds,
          tpart,
          fpart,
          %{st_f | locals: saved, mode: saved_mode, expect: saved_expect},
          ind,
          sv
        )
      end
    end
  end

  defp bind_suc(sv, {:arm, _, binders, body}, st, ind) do
    case binders do
      [name] ->
        if free?(name, body) do
          {v, st} = claim_local(st, name)
          st = put_local(st, name, v, :nat)
          {[{ind, "#{v} := #{sv} - u64(1)"}], st}
        else
          {[], st}
        end

      _ ->
        {[], st}
    end
  end

  defp bind_one(sv, {:arm, _, binders, body}, lay, st, ind, field) do
    case binders do
      [name] ->
        if free?(name, body) do
          {v, st} = claim_local(st, name)
          st = put_local(st, name, v, lay)
          {[{ind, "#{v} := #{sv}.#{field}"}], st}
        else
          {[], st}
        end

      _ ->
        {[], st}
    end
  end

  defp join_if(lines, cond_s, tbinds, fbinds, tpart, fpart, st, ind, _sv) do
    if st.mode == :append do
      opened =
        [{ind, "if #{cond_s} {"}] ++
          tbinds ++
          tpart.lines ++
          [{ind, "} else {"}] ++
          fbinds ++
          fpart.lines ++
          [{ind, "}"}]

      {:ok, %{lines: lines ++ opened, expr: :appended, lay: :slice}, st}
    else
      {out, st} = fresh(st, "r")
      lay = arm_lay(tpart, fpart, st)
      {prefix, suffix, st} = generic_sum_cast(lay, st)

      opened =
        [{ind, "#{out} := #{prefix}if #{cond_s} {"}] ++
          tbinds ++
          arm_value(tpart, ind + 1) ++
          [{ind, "} else {"}] ++
          fbinds ++
          arm_value(fpart, ind + 1) ++
          [{ind, "}#{suffix}"}]

      {:ok, %{lines: lines ++ opened, expr: out, lay: lay}, st}
    end
  end

  # V 0.5.3 drops the module prefix on a nested module-local type
  # argument when `:=` infers a generic sum type from `if` or `match`.
  # Casting the expression explicitly preserves the full type on both
  # V 0.5.2 and V 0.5.3.
  defp generic_sum_cast({:data, dname, args} = lay, st) when is_list(args) do
    params = Map.get(st.tparams, dname, [])

    if params != [] and length(args) >= length(params) and
         match?({:sum, _}, Map.get(st.shapes, dname)) do
      {ty, st} = typ(lay, st)
      {"#{ty}(", ")", st}
    else
      {"", "", st}
    end
  end

  defp generic_sum_cast(_lay, st), do: {"", "", st}

  defp arm_lay(%{expr: :halt}, %{lay: lay}, _st), do: lay
  defp arm_lay(%{lay: lay}, %{expr: :halt}, _st), do: lay
  defp arm_lay(%{lay: l1}, %{lay: l2}, st), do: prefer_lay(l1, l2, st)

  defp arm_value(%{expr: :halt, lines: lines}, _ind), do: lines

  defp arm_value(%{lines: lines, expr: expr}, ind) do
    case List.last(lines) do
      nil -> [{ind, expr}]
      _ -> lines ++ [{ind, expr}]
    end
  end

  defp arm_body({:arm, _, _, body}, st, ind), do: emit_tm(body, st, ind)

  defp emit_data_match(_sv, lines, _dname, _slay, :empty, [], st, ind) do
    {:ok, %{lines: lines ++ [{ind, "panic('muro abort')"}], expr: :halt, lay: :never}, st}
  end

  defp emit_data_match(sv, lines, dname, slay, {:struct, _v, fields}, arms, st, ind) do
    case arms do
      [{:arm, _cname, binders, body}] ->
        saved = st.locals
        {binds, st} = bind_fields(sv, binders, fields, slay, dname, body, st, ind)

        with {:ok, part, st} <- emit_tm(body, st, ind) do
          {:ok, %{part | lines: lines ++ binds ++ part.lines}, %{st | locals: saved}}
        end

      _ ->
        {:error, refuse(st, "unsupported")}
    end
  end

  defp emit_data_match(sv, lines, dname, slay, {:enum, _fields}, arms, st, ind) do
    emit_sum_match(sv, lines, dname, slay, :enum, arms, st, ind)
  end

  defp emit_data_match(sv, lines, dname, slay, {:sum, _vars}, arms, st, ind) do
    emit_sum_match(sv, lines, dname, slay, :sum, arms, st, ind)
  end

  defp emit_data_match(_sv, _lines, _dname, _slay, nil, _arms, st, _ind),
    do: {:error, refuse(st, "unsupported")}

  defp emit_sum_match(sv, lines, dname, slay, kind, arms, st, ind) do
    saved = st.locals
    known = known_ctors(st, dname)

    {arm_lines, st, lay, all_halt} =
      Enum.reduce(arms, {[], st, st.expect || :opaque, true}, fn {:arm, cname, binders, body},
                                                                 {acc, st, lay, halt_all} ->
        info = Map.get(st.ctors, {dname, cname})

        if info == nil do
          throw({:arm, refuse(st, "unsupported")})
        else
          {pat, st} = pattern(st, dname, info.v, slay, kind)
          st_arm = %{st | locals: saved}

          {binds, st_arm} =
            bind_fields(sv, binders, info.fields, slay, dname, body, st_arm, ind + 2)

          case emit_tm(body, st_arm, ind + 2) do
            {:ok, part, st_arm} ->
              block =
                [{ind + 1, "#{pat} {"}] ++
                  binds ++
                  arm_block(part, st.mode, ind + 2) ++
                  [{ind + 1, "}"}]

              {acc ++ block, restore(st, st_arm), pick_lay(lay, part, st_arm),
               halt_all and part.expr == :halt}

            {:error, msg} ->
              throw({:arm, msg})
          end
        end
      end)

    covered = MapSet.new(arms, fn {:arm, cname, _, _} -> cname end)

    extra =
      if MapSet.size(covered) < map_size_ctors(known) do
        [{ind + 1, "else { panic('muro abort') }"}]
      else
        []
      end

    _ = all_halt

    if st.mode == :append do
      opened = [{ind, "match #{sv} {"}] ++ arm_lines ++ extra ++ [{ind, "}"}]
      {:ok, %{lines: lines ++ opened, expr: :appended, lay: :slice}, %{st | locals: saved}}
    else
      {out, st} = fresh(%{st | locals: saved}, "r")
      {prefix, suffix, st} = generic_sum_cast(lay, st)

      opened =
        [{ind, "#{out} := #{prefix}match #{sv} {"}] ++ arm_lines ++ extra ++ [{ind, "}#{suffix}"}]

      {:ok, %{lines: lines ++ opened, expr: out, lay: lay}, st}
    end
  catch
    {:arm, msg} -> {:error, msg}
  end

  defp known_ctors(st, dname) do
    st.ctors
    |> Enum.filter(fn {{n, _}, _} -> n == dname end)
    |> Map.new()
  end

  defp map_size_ctors(map), do: map_size(map)

  defp pattern(st, dname, v, slay, :enum) do
    _ = {dname, slay}
    {".#{v}", st}
  end

  defp pattern(st, dname, v, {:data, dname, args}, :sum) do
    params = Map.get(st.tparams, dname, [])

    if params != [] and length(args) >= length(params) do
      {rendered, st} =
        args
        |> Enum.take(length(params))
        |> Enum.map_reduce(st, fn lay, st -> typ(lay, st) end)

      {"#{v}[#{Enum.join(rendered, ", ")}]", st}
    else
      {v, st}
    end
  end

  defp pattern(st, _dname, v, _slay, :sum), do: {v, st}

  defp arm_block(%{expr: :halt, lines: lines}, _mode, _ind), do: lines

  defp arm_block(%{expr: :appended, lines: lines}, :append, _ind), do: lines

  defp arm_block(%{lines: lines, expr: expr}, :append, ind),
    do: lines ++ [{ind, "muro__out << #{expr}"}]

  defp arm_block(part, _mode, ind), do: arm_value(part, ind)

  defp pick_lay(:opaque, %{lay: lay}, _st), do: lay
  defp pick_lay(lay, %{expr: :halt}, _st), do: lay
  defp pick_lay(lay, %{lay: play}, st), do: prefer_lay(lay, play, st)

  defp bind_fields(sv, binders, fields, slay, dname, body, st, ind) do
    args =
      case slay do
        {:data, ^dname, args} -> args
        _ -> []
      end

    Enum.zip(binders, fields)
    |> Enum.reduce({[], st}, fn {src, %{v: fv, lay: lay, boxed: boxed}}, {lines, st} ->
      if is_binary(src) and src != "_" and free?(src, body) do
        lay = subst(lay, args)
        {v, st} = claim_local(st, src)
        st = put_local(st, src, v, lay)
        access = if boxed, do: "#{sv}.#{fv}[0]", else: "#{sv}.#{fv}"
        {lines ++ [{ind, "#{v} := #{access}"}], st}
      else
        {lines, st}
      end
    end)
  end

  defp emit_wrd(k, :some, [arg], st, ind) do
    inner = opt_inner_lay(k, st.expect)
    saved_mode = st.mode
    saved_expect = st.expect

    with {:ok, p, st} <- emit_value(arg, %{st | mode: :value, expect: inner}, ind) do
      st = %{st | mode: saved_mode, expect: saved_expect}

      if p.expr == :halt do
        {:ok, p, st}
      else
        inner = better_lay(p.lay, inner)
        {ty, st} = typ(inner, need(st, :opt))

        {:ok,
         %{lines: p.lines, expr: "MuroOpt[#{ty}]{ok: true, val: #{p.expr}}", lay: {:opt, inner}},
         st}
      end
    end
  end

  defp emit_wrd(k, op, args, st, ind) do
    with {:ok, parts, st} <- emit_list(args, st, ind) do
      if Enum.any?(parts, &(&1.expr == :halt)) do
        {:ok, %{lines: Enum.flat_map(parts, & &1.lines), expr: :halt, lay: :never}, st}
      else
        exprs = Enum.map(parts, & &1.expr)
        lines = Enum.flat_map(parts, & &1.lines)
        {expr, lay, more, st} = wrd_expr(k, op, exprs, st, ind)
        {:ok, %{lines: lines ++ more, expr: expr, lay: lay}, st}
      end
    end
  end

  defp emit_list(tms, st, ind) do
    saved_mode = st.mode
    saved_expect = st.expect

    Enum.reduce_while(tms, {:ok, [], st}, fn tm, {:ok, acc, st} ->
      case emit_value(tm, %{st | mode: :value, expect: nil}, ind) do
        {:ok, p, st} ->
          {:cont, {:ok, acc ++ [p], %{st | mode: saved_mode, expect: saved_expect}}}

        {:error, _} = err ->
          {:halt, err}
      end
    end)
  end

  defp wrd_expr(k, {:lit, _, n}, [], st, _ind), do: {word_lit(k, n), word_lay(k), [], st}
  defp wrd_expr(_k, true, [], st, _ind), do: {"true", :wbool, [], st}
  defp wrd_expr(_k, false, [], st, _ind), do: {"false", :wbool, [], st}

  # wnone is elaborated as {:wrd, :u8, :none, []}. That :u8 is a
  # placeholder, not the payload kind, so the expected Opt type names
  # the payload. A real Opt U8 still names u8 from that expected type.
  # When no expected Opt payload is known, emit the u8 fallback literal
  # but report `{:opt, :fallback}` so `learn_tparam/4` never treats the
  # placeholder as a ground `Opt U8` that overwrites another argument.
  defp wrd_expr(k, :none, [], st, _ind) do
    case st.expect do
      {:opt, inner} ->
        if slot_arg?(inner, st) do
          {ty, st} = typ(inner, need(st, :opt))
          {"MuroOpt[#{ty}]{}", {:opt, inner}, [], st}
        else
          none_fallback(k, st)
        end

      _ ->
        none_fallback(k, st)
    end
  end

  defp wrd_expr(k, {:of, _}, [n], st, _ind), do: {"#{word_ty(k)}(#{n})", word_lay(k), [], st}

  defp wrd_expr(k, :ton, [x], st, _ind) do
    expr = if k == :i64, do: "u64(#{x})", else: "u64(#{x})"
    {expr, :nat, [], st}
  end

  # Wrapping arithmetic never relies on a host overflow: U8 and U32 widen
  # to u64 (a sum or product cannot overflow there, and a difference adds
  # the modulus first), and U64 and I64 go through helpers built from
  # 32-bit halves. The result is the same under -prod and -check-overflow.
  defp wrd_expr(k, op, [a, b], st, _ind) when op in [:add, :sub, :mul] do
    ty = word_ty(k)

    cond do
      k in [:u8, :u32] ->
        m = if k == :u8, do: 256, else: 4_294_967_296

        expr =
          case op do
            :add -> "#{ty}(u64(#{a}) + u64(#{b}))"
            :mul -> "#{ty}(u64(#{a}) * u64(#{b}))"
            :sub -> "#{ty}((u64(#{a}) + u64(#{m})) - u64(#{b}))"
          end

        {expr, word_lay(k), [], st}

      k == :i64 ->
        {"i64(muro__w#{op}(u64(#{a}), u64(#{b})))", :i64, [], need(st, {:wrap, op})}

      true ->
        {"muro__w#{op}(#{a}, #{b})", word_lay(k), [], need(st, {:wrap, op})}
    end
  end

  defp wrd_expr(_k, op, [a, b], st, _ind) when op in [:eq, :lt, :le] do
    sym = %{eq: "==", lt: "<", le: "<="}
    {"(#{a} #{sym[op]} #{b})", :wbool, [], st}
  end

  defp wrd_expr(k, op, [a, b], st, _ind) when op in [:and, :or, :xor] and k != :wbool do
    sym = %{and: "&", or: "|", xor: "^"}
    {"(#{a} #{sym[op]} #{b})", word_lay(k), [], st}
  end

  defp wrd_expr(:wbool, :and, [a, b], st, _ind), do: {"(#{a} && #{b})", :wbool, [], st}
  defp wrd_expr(:wbool, :or, [a, b], st, _ind), do: {"(#{a} || #{b})", :wbool, [], st}
  defp wrd_expr(:wbool, :xor, [a, b], st, _ind), do: {"(#{a} != #{b})", :wbool, [], st}
  defp wrd_expr(:wbool, :not, [a], st, _ind), do: {"(!#{a})", :wbool, [], st}
  defp wrd_expr(k, :not, [a], st, _ind), do: {"(~#{a})", word_lay(k), [], st}

  defp wrd_expr(k, op, [a, b], st, ind) when op in [:cadd, :csub, :cmul, :div, :rem] do
    st = need(st, :opt)
    {tmp, st} = fresh(st, "w")
    expr = checked_word(k, op, a, b)
    {tmp, {:opt, word_lay(k)}, [{ind, "#{tmp} := #{expr}"}], st}
  end

  defp wrd_expr(k, op, [a, n], st, ind) when op in [:shl, :shr] do
    {tmp, st} = fresh(st, "w")
    helper = if op == :shl, do: :shl, else: :shr
    st = need(st, {helper, k})
    name = "muro__#{op}_#{k}"
    {tmp, word_lay(k), [{ind, "#{tmp} := #{name}(#{a}, #{n})"}], st}
  end

  defp wrd_expr(k, {:cast, _}, [x], st, _ind), do: {"#{word_ty(k)}(#{x})", word_lay(k), [], st}
  defp wrd_expr(_k, _op, _args, st, _ind), do: {"panic('muro abort')", :never, [], st}

  defp none_fallback(k, st) do
    inner = opt_inner_lay(k, nil)
    {ty, st} = typ(inner, need(st, :opt))
    {"MuroOpt[#{ty}]{}", {:opt, :fallback}, [], st}
  end

  # `k` is the payload layout elaboration stored. `wnone` inside
  # `wsome` is `{:opt, :opaque}`, which is a tuple, so the expected
  # `Opt` has to fill every opaque spot. A concrete word kind stays
  # that kind: the `:u8` on a bare `wnone` is handled in `wrd_expr/5`.
  defp opt_inner_lay(k, {:opt, inner}), do: refine_lay(k, inner)
  defp opt_inner_lay(k, _expect) when k in [:wbool, :u8, :u32, :u64, :i64], do: k
  defp opt_inner_lay(k, _expect) when is_tuple(k) or k in [:nat, :unit, :slice, :string], do: k
  defp opt_inner_lay(k, _expect), do: word_lay(k)

  defp refine_lay(k, _) when k in [:wbool, :u8, :u32, :u64, :i64, :nat, :unit, :slice, :string],
    do: k

  defp refine_lay(:opaque, expect) when expect not in [nil, :opaque, :fallback], do: expect
  defp refine_lay(:fallback, expect) when expect not in [nil, :opaque, :fallback], do: expect
  defp refine_lay({:opt, k}, {:opt, e}), do: {:opt, refine_lay(k, e)}

  defp refine_lay({:pair, a, b}, {:pair, ea, eb}),
    do: {:pair, refine_lay(a, ea), refine_lay(b, eb)}

  defp refine_lay({:data, n}, {:data, n, args}) when is_list(args), do: {:data, n, args}

  defp refine_lay({:data, n, args}, {:data, n, eargs}) when is_list(args) and is_list(eargs),
    do: {:data, n, refine_args(args, eargs)}

  defp refine_lay({:stream, a}, {:stream, e}), do: {:stream, refine_lay(a, e)}

  defp refine_lay({:stream, a, b}, {:stream, ea, eb}),
    do: {:stream, refine_lay(a, ea), refine_lay(b, eb)}

  defp refine_lay(k, _expect) when is_tuple(k), do: k
  defp refine_lay(_k, expect) when expect not in [nil, :opaque], do: expect
  defp refine_lay(k, _expect), do: k

  defp refine_args([], _eargs), do: []
  defp refine_args(args, []), do: args
  defp refine_args([a | as], [e | es]), do: [refine_lay(a, e) | refine_args(as, es)]

  defp checked_word(k, op, a, b) when op in [:div, :rem] do
    sym = if op == :div, do: "/", else: "%"
    ty = word_ty(k)
    zero = "#{ty}(0)"

    guard =
      if k == :i64,
        do: "#{b} == #{zero} || (#{a} == i64(u64(9223372036854775808)) && #{b} == i64(-1))",
        else: "#{b} == #{zero}"

    "if #{guard} { MuroOpt[#{ty}]{} } else { MuroOpt[#{ty}]{ok: true, val: #{a} #{sym} #{b}} }"
  end

  defp checked_word(k, :cadd, a, b) when k in [:u8, :u32, :u64] do
    ty = word_ty(k)

    max = word_max(k)

    "if #{b} > #{ty}(#{max}) - #{a} { MuroOpt[#{ty}]{} } else { MuroOpt[#{ty}]{ok: true, val: #{ty}(u64(#{a}) + u64(#{b}))} }"
  end

  defp checked_word(k, :csub, a, b) when k in [:u8, :u32, :u64] do
    ty = word_ty(k)
    "if #{a} < #{b} { MuroOpt[#{ty}]{} } else { MuroOpt[#{ty}]{ok: true, val: #{a} - #{b}} }"
  end

  defp checked_word(k, :cmul, a, b) when k in [:u8, :u32, :u64] do
    ty = word_ty(k)
    max = word_max(k)

    "if #{a} != #{ty}(0) && #{b} > #{ty}(#{max}) / #{a} { MuroOpt[#{ty}]{} } else { MuroOpt[#{ty}]{ok: true, val: #{a} * #{b}} }"
  end

  defp checked_word(:i64, :cadd, a, b) do
    "if (#{b} > i64(0) && #{a} > i64(9223372036854775807) - #{b}) || (#{b} < i64(0) && #{a} < i64(u64(9223372036854775808)) - #{b}) { MuroOpt[i64]{} } else { MuroOpt[i64]{ok: true, val: #{a} + #{b}} }"
  end

  defp checked_word(:i64, :csub, a, b) do
    "if (#{b} < i64(0) && #{a} > i64(9223372036854775807) + #{b}) || (#{b} > i64(0) && #{a} < i64(u64(9223372036854775808)) + #{b}) { MuroOpt[i64]{} } else { MuroOpt[i64]{ok: true, val: #{a} - #{b}} }"
  end

  defp checked_word(:i64, :cmul, a, b) do
    zero = "if #{a} == i64(0) || #{b} == i64(0) { MuroOpt[i64]{ok: true, val: i64(0)} }"

    min1 =
      "else if (#{a} == i64(u64(9223372036854775808)) && #{b} == i64(-1)) || (#{b} == i64(u64(9223372036854775808)) && #{a} == i64(-1)) { MuroOpt[i64]{} }"

    pos =
      "else if #{a} > i64(0) { if #{b} > i64(0) { if #{a} > i64(9223372036854775807) / #{b} { MuroOpt[i64]{} } else { MuroOpt[i64]{ok: true, val: #{a} * #{b}} } } else { if #{b} < i64(u64(9223372036854775808)) / #{a} { MuroOpt[i64]{} } else { MuroOpt[i64]{ok: true, val: #{a} * #{b}} } } }"

    neg =
      "else if #{b} > i64(0) { if #{a} < i64(u64(9223372036854775808)) / #{b} { MuroOpt[i64]{} } else { MuroOpt[i64]{ok: true, val: #{a} * #{b}} } } else { if #{a} < i64(9223372036854775807) / #{b} { MuroOpt[i64]{} } else { MuroOpt[i64]{ok: true, val: #{a} * #{b}} } }"

    "#{zero} #{min1} #{pos} #{neg}"
  end

  defp word_max(:u8), do: 255
  defp word_max(:u32), do: 4_294_967_295
  defp word_max(_), do: @u64_max

  defp word_lay(:wbool), do: :wbool
  defp word_lay(k) when k in [:u8, :u32, :u64, :i64], do: k
  defp word_lay(_), do: :u64

  defp word_ty(:wbool), do: "bool"
  defp word_ty(:u8), do: "u8"
  defp word_ty(:u32), do: "u32"
  defp word_ty(:u64), do: "u64"
  defp word_ty(:i64), do: "i64"
  defp word_ty(_), do: "u64"

  defp word_lit(k, n) do
    n =
      case k do
        :u8 -> rem(n, 256)
        :u32 -> rem(n, 4_294_967_296)
        :i64 -> rem(n, 18_446_744_073_709_551_616)
        _ -> rem(n, 18_446_744_073_709_551_616)
      end

    cond do
      k == :i64 and n >= 9_223_372_036_854_775_808 -> "i64(u64(#{n}))"
      k == :wbool -> if n == 0, do: "false", else: "true"
      true -> "#{word_ty(k)}(#{n})"
    end
  end

  defp emit_helper_call(which, args, lay, st, ind) do
    with {:ok, parts, st} <- emit_list(args, st, ind) do
      if Enum.any?(parts, &(&1.expr == :halt)) do
        {:ok, %{lines: Enum.flat_map(parts, & &1.lines), expr: :halt, lay: :never}, st}
      else
        st = if match?({:opt, _}, lay), do: need(st, :opt), else: st
        st = need(st, which)
        name = "muro__#{which}"
        exprs = Enum.map_join(parts, ", ", & &1.expr)
        lines = Enum.flat_map(parts, & &1.lines)
        {:ok, %{lines: lines, expr: "#{name}(#{exprs})", lay: lay}, st}
      end
    end
  end

  defp emit_bunc(s, st, ind) do
    nothing = Map.get(st.ctors, {"Maybe", "nothing"})
    just = Map.get(st.ctors, {"Maybe", "just"})

    if nothing == nil or just == nil do
      {:error, refuse(st, "unsupported")}
    else
      saved_mode = st.mode
      saved_expect = st.expect

      with {:ok, p, st} <- emit_value(s, %{st | mode: :value, expect: :slice}, ind) do
        st = %{st | mode: saved_mode, expect: saved_expect}

        if p.expr == :halt do
          {:ok, p, st}
        else
          {sv, lines, st} = as_name(p, st, ind)
          pay = {:pair, :u8, :slice}
          {nt, st} = generic_head(st, nothing.v, "Maybe", [pay])
          [%{v: fv}] = just.fields
          {jt, st} = generic_head(st, just.v, "Maybe", [pay])
          {mt, st} = generic_head(st, Map.fetch!(st.types, "Maybe"), "Maybe", [pay])
          {out, st} = fresh(st, "r")

          more = [
            {ind, "mut #{out} := #{mt}(#{nt}{})"},
            {ind, "if #{sv}.len != 0 {"},
            {ind + 1,
             "#{out} = #{mt}(#{jt}{#{fv}: MuroPair[u8, []u8]{fst: #{sv}[0], snd: unsafe { #{sv}[1..] }}})"},
            {ind, "}"}
          ]

          {:ok, %{lines: lines ++ more, expr: out, lay: {:data, "Maybe", [pay]}}, need(st, :pair)}
        end
      end
    end
  end

  defp emit_bfold(step, caps, z, s, st, ind) do
    cap_tms = Enum.map(caps, fn {_n, tm} -> tm end)
    saved_mode = st.mode
    saved_expect = st.expect

    with {:ok, cparts, st} <- emit_list(cap_tms, st, ind),
         {:ok, zp, st} <- emit_value(z, %{st | mode: :value, expect: saved_expect}, ind),
         {:ok, sp, st} <- emit_value(s, %{st | mode: :value, expect: :slice}, ind) do
      st = %{st | mode: saved_mode, expect: saved_expect}

      if Enum.any?(cparts, &(&1.expr == :halt)) or zp.expr == :halt or sp.expr == :halt do
        lines = Enum.flat_map(cparts, & &1.lines) ++ zp.lines ++ sp.lines
        {:ok, %{lines: lines, expr: :halt, lay: :never}, st}
      else
        {acc, st} = fresh(st, "a")
        {cur, st} = fresh(st, "c")
        {byte, st} = fresh(st, "y")
        vstep = Map.fetch!(st.names, {:gen, step})
        builder = MapSet.member?(st.builders, {:gen, step})
        st = if builder, do: mark_box(st, "[]u8"), else: st
        cap_exprs = Enum.map(cparts, & &1.expr)

        step_line =
          if builder do
            {next, st2} = fresh(st, "n")
            args = Enum.join(cap_exprs ++ [byte, cur, acc], ", ")
            arg_s = if args == "", do: "", else: ", #{args}"

            {[
               "#{next} := []u8{}",
               "#{vstep}(mut #{next}#{arg_s})",
               "unsafe { #{acc} = #{next} }"
             ], st2}
          else
            args = Enum.join(cap_exprs ++ [byte, cur, acc], ", ")
            {["#{acc} = #{vstep}(#{args})"], st}
          end

        {step_lines, st} = step_line
        cap_lines = Enum.flat_map(cparts, & &1.lines)

        lines =
          cap_lines ++
            zp.lines ++
            sp.lines ++
            [
              {ind, "mut #{acc} := #{zp.expr}"},
              {ind, "mut #{cur} := #{share_slice(sp.expr)}"},
              {ind, "for #{cur}.len > 0 {"},
              {ind + 1, "#{byte} := #{cur}[0]"},
              {ind + 1, "unsafe { #{cur} = #{cur}[1..] }"}
            ] ++
            Enum.map(step_lines, &{ind + 1, &1}) ++
            [
              {ind, "}"}
            ]

        {:ok, %{lines: lines, expr: acc, lay: zp.lay}, st}
      end
    end
  end

  defp emit_stream(seed, caps, step_name, st, ind) do
    case Map.get(st.fun_by, {:gen, step_name}) do
      %{ret: {:pair, elem, _seed_lay}} ->
        cap_tms = Enum.map(caps, fn {_n, tm} -> tm end)

        with {:ok, sp, st} <- emit_value(seed, %{st | mode: :value}, ind),
             {:ok, cparts, st} <- emit_list(cap_tms, st, ind) do
          if sp.expr == :halt or Enum.any?(cparts, &(&1.expr == :halt)) do
            {:ok, %{lines: sp.lines, expr: :halt, lay: :never}, st}
          else
            {seed_v, slines, st} = as_name(sp, st, ind)
            clines = Enum.flat_map(cparts, & &1.lines)

            {locals, st} =
              Enum.map_reduce(cparts, st, fn part, st ->
                {v, st} = fresh(st, "k")
                {{v, part}, st}
              end)

            binds = Enum.map(locals, fn {v, part} -> {ind, "#{v} := #{part.expr}"} end)
            vstep = Map.fetch!(st.names, {:gen, step_name})
            cap_vs = Enum.map(locals, &elem(&1, 0))
            {sty, st} = typ(sp.lay, st)
            {ety, st} = typ(elem, st)
            st = need(st, :pair) |> need(:stream)
            st = if cap_vs == [], do: st, else: mark_box(st, "stream")

            fn_expr =
              if cap_vs == [] do
                vstep
              else
                caps_s = Enum.join(cap_vs, ", ")

                "fn [#{caps_s}] (muro__seed #{sty}) MuroPair[#{ety}, #{sty}] { return #{vstep}(#{caps_s}, muro__seed) }"
              end

            expr = "MuroStream[#{sty}, #{ety}]{seed: #{seed_v}, step: #{fn_expr}}"
            lay = {:stream, sp.lay, elem}
            {:ok, %{lines: slines ++ clines ++ binds, expr: expr, lay: lay}, st}
          end
        end

      _ ->
        {:error, refuse(st, "stream")}
    end
  end

  defp emit_uncons(e, st, ind) do
    with {:ok, p, st} <- emit_value(e, st, ind) do
      if p.expr == :halt do
        {:ok, p, st}
      else
        {sv, lines, st} = as_name(p, st, ind)
        {pv, st} = fresh(st, "p")
        {tv, st} = fresh(st, "s")
        {elem, seed} = stream_pair(p.lay)
        {ety, st} = typ(elem, st)
        {sty, st} = typ(seed, st)
        st = need(st, :pair) |> need(:stream)

        more = [
          {ind, "#{pv} := #{sv}.step(#{sv}.seed)"},
          {ind, "#{tv} := MuroStream[#{sty}, #{ety}]{seed: #{pv}.snd, step: #{sv}.step}"}
        ]

        expr = "MuroPair[#{ety}, MuroStream[#{sty}, #{ety}]]{fst: #{pv}.fst, snd: #{tv}}"
        {:ok, %{lines: lines ++ more, expr: expr, lay: {:pair, elem, {:stream, seed, elem}}}, st}
      end
    end
  end

  defp stream_pair({:stream, seed, elem}), do: {elem, seed}
  defp stream_pair({:stream, seed}), do: {seed, seed}
  defp stream_pair(_), do: {:opaque, :opaque}

  defp share_slice(expr) do
    if String.starts_with?(String.trim(expr), "unsafe {"), do: expr, else: "unsafe { #{expr} }"
  end

  defp byte_expr("", st), do: {"[]u8{}", st}

  defp byte_expr(bin, st) do
    case Map.get(st.lits, bin) do
      nil ->
        name = Name.gen("lit", length(st.lit_order))

        {"unsafe { #{name}[..] }",
         %{st | lits: Map.put(st.lits, bin, name), lit_order: st.lit_order ++ [{bin, name}]}}

      name ->
        {"unsafe { #{name}[..] }", st}
    end
  end

  defp consts_src(st) do
    Enum.map_join(st.lit_order, "\n", fn {bin, name} ->
      bytes = for <<b <- bin>>, do: "u8(#{b})"
      "const #{name} = [#{Enum.join(bytes, ", ")}]!"
    end)
  end

  defp runtime_src(needs) do
    parts = []
    parts = if MapSet.member?(needs, :unit), do: parts ++ [unit_src()], else: parts
    parts = if MapSet.member?(needs, :opt), do: parts ++ [opt_src()], else: parts

    parts =
      if MapSet.member?(needs, :pair) or MapSet.member?(needs, :stream),
        do: parts ++ [pair_src()],
        else: parts

    parts = if MapSet.member?(needs, :stream), do: parts ++ [stream_src()], else: parts
    Enum.join(parts, "\n\n")
  end

  defp unit_src, do: "pub struct MuroUnit {}"

  defp opt_src do
    """
    pub struct MuroOpt[T] {
    pub:
    \tok bool
    \tval T
    }
    """
    |> String.trim()
  end

  defp pair_src do
    """
    pub struct MuroPair[A, B] {
    pub:
    \tfst A
    \tsnd B
    }
    """
    |> String.trim()
  end

  defp stream_src do
    """
    pub struct MuroStream[S, E] {
    pub:
    \tseed S
    \tstep fn (S) MuroPair[E, S]
    }
    """
    |> String.trim()
  end

  defp helpers_src(needs) do
    parts = []
    parts = if MapSet.member?(needs, :box), do: parts ++ [box_src()], else: parts
    parts = if MapSet.member?(needs, :nat_add), do: parts ++ [nat_add_src()], else: parts
    parts = if MapSet.member?(needs, :nat_mul), do: parts ++ [nat_mul_src()], else: parts
    parts = if MapSet.member?(needs, :str_len), do: parts ++ [str_len_src()], else: parts
    parts = if MapSet.member?(needs, :bsub), do: parts ++ [bsub_src()], else: parts
    parts = if MapSet.member?(needs, :bget), do: parts ++ [bget_src()], else: parts
    parts = if MapSet.member?(needs, :btil), do: parts ++ [btil_src()], else: parts
    parts = if MapSet.member?(needs, :baft), do: parts ++ [baft_src()], else: parts

    parts = parts ++ wrap_srcs(needs)

    shifts =
      needs
      |> Enum.filter(fn
        {:shl, _} -> true
        {:shr, _} -> true
        _ -> false
      end)
      |> Enum.map(&shift_src/1)

    Enum.join(parts ++ shifts, "\n\n")
  end

  defp box_src do
    """
    fn muro__box[T](v T) []T {
    \treturn [v]
    }
    """
    |> String.trim()
  end

  defp nat_add_src do
    """
    fn muro__nat_add(a u64, b u64) u64 {
    \tif b > u64(18446744073709551615) - a {
    \t\tpanic('muro Nat overflow')
    \t}
    \treturn a + b
    }
    """
    |> String.trim()
  end

  defp nat_mul_src do
    """
    fn muro__nat_mul(a u64, b u64) u64 {
    \tif a != u64(0) {
    \t\tif b > u64(18446744073709551615) / a {
    \t\t\tpanic('muro Nat overflow')
    \t\t}
    \t}
    \treturn a * b
    }
    """
    |> String.trim()
  end

  defp wrap_srcs(needs) do
    ops = for op <- [:add, :sub, :mul], MapSet.member?(needs, {:wrap, op}), do: op

    ops
    |> Enum.map(fn
      :add ->
        """
        fn muro__wadd(a u64, b u64) u64 {
        \tlo := (a & u64(4294967295)) + (b & u64(4294967295))
        \thi := (a >> 32) + (b >> 32) + (lo >> 32)
        \treturn (hi << 32) | (lo & u64(4294967295))
        }
        """

      :sub ->
        """
        fn muro__wsub(a u64, b u64) u64 {
        \tlo := (a & u64(4294967295)) + (u64(4294967296) - (b & u64(4294967295)))
        \thi := (a >> 32) + (u64(4294967295) - (b >> 32)) + (lo >> 32)
        \treturn (hi << 32) | (lo & u64(4294967295))
        }
        """

      :mul ->
        """
        fn muro__wmul(a u64, b u64) u64 {
        \tal := a & u64(4294967295)
        \tah := a >> 32
        \tbl := b & u64(4294967295)
        \tbh := b >> 32
        \tcross := ((ah * bl) & u64(4294967295)) + ((al * bh) & u64(4294967295))
        \tlow := al * bl
        \tlo := (low & u64(4294967295))
        \thi := (low >> 32) + (cross & u64(4294967295))
        \treturn ((hi & u64(4294967295)) << 32) | lo
        }
        """
    end)
    |> Enum.map(&String.trim/1)
  end

  defp str_len_src do
    """
    fn muro__str_len(s string) u64 {
    \tmut n := u64(0)
    \tfor i in 0 .. s.len {
    \t\tif (u8(s[i]) & u8(192)) != u8(128) {
    \t\t\tn++
    \t\t}
    \t}
    \treturn n
    }
    """
    |> String.trim()
  end

  defp bsub_src do
    """
    fn muro__bsub(s []u8, off u64, len u64) []u8 {
    \tn := u64(s.len)
    \tif off > n || len > n - off || off > u64(2147483647) || len > u64(2147483647) {
    \t\treturn []u8{}
    \t}
    \treturn unsafe { s[int(off)..int(off) + int(len)] }
    }
    """
    |> String.trim()
  end

  defp bget_src do
    """
    fn muro__bget(s []u8, i u64) MuroOpt[u8] {
    \tif i >= u64(s.len) || i > u64(2147483647) {
    \t\treturn MuroOpt[u8]{}
    \t}
    \treturn MuroOpt[u8]{ok: true, val: s[int(i)]}
    }
    """
    |> String.trim()
  end

  defp btil_src do
    """
    fn muro__btil(s []u8, b u8) []u8 {
    \tfor i in 0 .. s.len {
    \t\tif s[i] == b {
    \t\t\treturn unsafe { s[..i] }
    \t\t}
    \t}
    \treturn unsafe { s }
    }
    """
    |> String.trim()
  end

  defp baft_src do
    """
    fn muro__baft(s []u8, b u8) []u8 {
    \tfor i in 0 .. s.len {
    \t\tif s[i] == b {
    \t\t\tif i + 1 >= s.len {
    \t\t\t\treturn []u8{}
    \t\t\t}
    \t\t\treturn unsafe { s[i + 1..] }
    \t\t}
    \t}
    \treturn []u8{}
    }
    """
    |> String.trim()
  end

  defp shift_src({:shl, k}) do
    ty = word_ty(k)
    w = shift_width(k)
    oob = if k == :i64, do: "i64(0)", else: "#{ty}(0)"

    """
    fn muro__shl_#{k}(x #{ty}, n u64) #{ty} {
    \tif n >= u64(#{w}) {
    \t\treturn #{oob}
    \t}
    \treturn #{ty}(u64(x) << int(n))
    }
    """
    |> String.trim()
  end

  defp shift_src({:shr, k}) do
    ty = word_ty(k)
    w = shift_width(k)

    oob =
      if k == :i64 do
        "if x < i64(0) { i64(-1) } else { i64(0) }"
      else
        "#{ty}(0)"
      end

    body =
      if k == :i64 do
        "return x >> int(n)"
      else
        "return x >> int(n)"
      end

    """
    fn muro__shr_#{k}(x #{ty}, n u64) #{ty} {
    \tif n >= u64(#{w}) {
    \t\treturn #{oob}
    \t}
    \t#{body}
    }
    """
    |> String.trim()
  end

  defp shift_width(:u8), do: 8
  defp shift_width(:u32), do: 32
  defp shift_width(_), do: 64

  defp typ(:nat, st), do: {"u64", st}
  defp typ(:u8, st), do: {"u8", st}
  defp typ(:u32, st), do: {"u32", st}
  defp typ(:u64, st), do: {"u64", st}
  defp typ(:i64, st), do: {"i64", st}
  defp typ(:f32, st), do: typ(:opaque, st)
  defp typ(:wbool, st), do: {"bool", st}
  defp typ(:slice, st), do: {"[]u8", st}
  defp typ(:string, st), do: {"string", st}
  defp typ(:unit, st), do: {"MuroUnit", need(st, :unit)}
  defp typ(:never, st), do: {"void", st}
  defp typ(:opaque, st), do: {"MuroUnit", need(st, :unit)}
  defp typ(:fallback, st), do: {"u8", st}

  defp typ({:opt, p}, st) do
    {inner, st} = typ(p, need(st, :opt))
    {"MuroOpt[#{inner}]", st}
  end

  defp typ({:pair, a, b}, st) do
    {ta, st} = typ(a, need(st, :pair))
    {tb, st} = typ(b, st)
    {"MuroPair[#{ta}, #{tb}]", st}
  end

  defp typ({:tparam, i}, st) do
    letter = Enum.at(@letters, i) || "T"
    {letter, st}
  end

  defp typ({:data, name}, st), do: {Map.fetch!(st.types, name), st}

  defp typ({:data, name, args}, st) do
    base = Map.fetch!(st.types, name)
    params = Map.get(st.tparams, name, [])

    if params != [] and length(args) >= length(params) do
      {rendered, st} =
        args
        |> Enum.take(length(params))
        |> Enum.map_reduce(st, fn lay, st -> typ(lay, st) end)

      {"#{base}[#{Enum.join(rendered, ", ")}]", st}
    else
      {base, st}
    end
  end

  defp typ({:stream, seed}, st) do
    {ts, st} = typ(seed, need(st, :stream))
    {"MuroStream[#{ts}, #{ts}]", st}
  end

  defp typ({:stream, seed, elem}, st) do
    {ts, st} = typ(seed, need(st, :stream))
    {te, st} = typ(elem, st)
    {"MuroStream[#{ts}, #{te}]", st}
  end

  defp typ(_, st), do: {"MuroUnit", need(st, :unit)}

  defp ctor_value(st, dname, cname) do
    case Map.get(st.ctors, {dname, cname}) do
      %{v: v} -> {:ok, "#{Map.fetch!(st.types, dname)}.#{v}"}
      nil -> :error
    end
  end

  defp ok_expr(expr, lay, st), do: {:ok, %{lines: [], expr: expr, lay: lay}, st}

  defp cont(%{expr: :halt} = p, _expr, _lay, st), do: {:ok, p, st}
  defp cont(p, expr, lay, st), do: {:ok, %{lines: p.lines, expr: expr, lay: lay}, st}

  defp cont_bin(pa, pb, expr, lay, st) do
    if pa.expr == :halt or pb.expr == :halt do
      {:ok, %{lines: pa.lines ++ pb.lines, expr: :halt, lay: :never}, st}
    else
      {:ok, %{lines: pa.lines ++ pb.lines, expr: expr, lay: lay}, st}
    end
  end

  defp as_name(%{expr: expr, lines: lines}, st, ind) do
    if ident?(expr) do
      {expr, lines, st}
    else
      {v, st} = fresh(st, "t")
      {v, lines ++ [{ind, "#{v} := #{expr}"}], st}
    end
  end

  defp ident?(expr), do: expr =~ ~r/^[A-Za-z_][A-Za-z0-9_]*$/

  defp fresh(st, tag) do
    name = Name.gen(tag, st.n)
    {name, %{st | n: st.n + 1}}
  end

  defp claim_local(st, src) do
    base =
      if src == "_" do
        Name.gen("u", st.n)
      else
        Muro.Emit.V.fn_base(Name.spell(to_string(src), Muro.Emit.V.forbidden(), &bad_ident?/1))
      end

    {v, used} = Name.claim(base, st.local_used)
    {v, %{st | local_used: used, n: st.n + 1}}
  end

  defp unused_local(st) do
    {v, st} = fresh(st, "u")
    {"_" <> v, st}
  end

  defp put_local(st, src, v, lay), do: %{st | locals: Map.put(st.locals, src, {v, lay})}

  defp lookup(st, name) do
    cond do
      MapSet.member?(st.erased, name) ->
        :erased

      true ->
        case Map.get(st.locals, name) do
          {v, lay} -> {:ok, v, lay}
          nil -> :error
        end
    end
  end

  defp need(st, key), do: %{st | needs: MapSet.put(st.needs, key)}
  defp mark_box(st, type), do: %{st | boxed: MapSet.put(st.boxed, type)}

  defp restore(base, arm) do
    %{
      base
      | n: arm.n,
        needs: arm.needs,
        lits: arm.lits,
        lit_order: arm.lit_order,
        boxed: MapSet.union(base.boxed, arm.boxed),
        local_used: arm.local_used,
        used: arm.used
    }
  end

  defp find_arm(arms, name) do
    Enum.find(arms, fn
      {:arm, ^name, _, _} -> true
      _ -> false
    end)
  end

  defp refuse(st, construct), do: "v: #{construct} in #{st.fun}"

  defp free?(name, tm), do: free?(name, tm, MapSet.new())
  defp free?(name, {:var, n}, bound), do: n == name and not MapSet.member?(bound, name)

  defp free?(name, {:let, n, _, _, v, b}, bound),
    do: free?(name, v, bound) or free?(name, b, MapSet.put(bound, n))

  defp free?(name, {:letp, a, b, e, body}, bound) do
    free?(name, e, bound) or free?(name, body, bound |> MapSet.put(a) |> MapSet.put(b))
  end

  defp free?(name, {:letp, a, b, _lay, e, body}, bound) do
    free?(name, {:letp, a, b, e, body}, bound)
  end

  defp free?(name, {:match, s, _, arms}, bound) do
    free?(name, s, bound) or Enum.any?(arms, &arm_free?(name, &1, bound))
  end

  defp free?(name, {:match, s, arms}, bound) when is_list(arms) do
    free?(name, s, bound) or Enum.any?(arms, &arm_free?(name, &1, bound))
  end

  defp free?(name, t, bound) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.any?(&free?(name, &1, bound))

  defp free?(name, t, bound) when is_list(t), do: Enum.any?(t, &free?(name, &1, bound))
  defp free?(_name, _t, _bound), do: false

  defp arm_free?(name, {:arm, _, binders, body}, bound) do
    inner = Enum.reduce(binders, bound, &MapSet.put(&2, &1))
    free?(name, body, inner)
  end

  defp arm_free?(_name, _arm, _bound), do: false

  defp v_string(s) do
    body =
      s
      |> String.to_charlist()
      |> Enum.map_join(fn
        ?' -> "\\'"
        ?\\ -> "\\\\"
        ?\n -> "\\n"
        ?\r -> "\\r"
        ?\t -> "\\t"
        c when c >= 32 and c < 127 -> <<c>>
        c -> "\\u#{Integer.to_string(c, 16) |> String.pad_leading(4, "0")}"
      end)

    "'" <> body <> "'"
  end
end
