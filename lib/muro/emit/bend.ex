defmodule Muro.Emit.Bend do
  @moduledoc false

  # Bend 2 image of the data types and closed run functions of a book.
  #
  # The image is `Muro.IR.elaborate/2` with `closures: true`. One file,
  # `import Base`, explicit types. Spec and evidence are omitted.
  # A binder used at most once on every path is affine, which is Bend's
  # default. A `:reuse` binder of a Data type that is used twice on some
  # path is marked `+`. A linear or affine binder is never marked. A
  # function value used twice is refused: Bend cannot mark it `+`.
  #
  # Bend matches only a parameter or a pattern variable, and a let may
  # not precede that match. The emitter floats matches out of pure
  # context and pushes a preceding let into the arms. An arm binder
  # that occurs free in a term placed under that arm is renamed first.
  # That includes a let alias inlined into the arm, and a let or a pair
  # open placed under the arm whose binder would shadow the pattern.
  # A match on a computed value becomes a helper whose first parameter
  # is that value.
  # A `let` that opens a computed pair becomes a helper whose parameter
  # is that pair. A helper that would call the function being defined
  # is refused, because Bend has no mutual recursion and `@unsafe` is
  # not emitted.
  #
  # A closed Nat literal is `0n` through `4294967295n`. A larger
  # literal, including `suc` of a literal that would pass that ceiling,
  # is refused. It is not rewritten as `Nat.add`.
  #
  # `bend --check-only` accepting the file is Bend's checker. It is not
  # a proof that this emitter is correct.

  alias Muro.IR

  @u32_max 4_294_967_295
  @nat_lit_max 4_294_967_295

  @refuse_kinds [:session, :choreography, :family, :temporal, :conform, :meet]

  @keywords ~w(
    _ import type def match case if else let in for with as law open use where
    and or not true false return data do fn mut
  )

  @base ~w(
    Empty Unit Bool Cmp Either Sigma Nat Maybe Result Poll List U32 F32 Char
    String Array Image Map Pair IO Tool Event Word Quant Type Data Kind
    Or Exists Set App Audio Chan File Listener Socket Window
    False True LT EQ GT Inl Inr Tuple Zero Succ None Some Fail Done Ready Wait
    Nil Con Chr SNil SCon ALeaf ANode Pix Qua MTip MLeaf MNode WNil WCon
    Emit Halt Exit Key Text Press Move Leave Lost Look Scroll Focus Close
    muro__cadd muro__cadd_go muro__csub muro__csub_go
    muro__cmul muro__cmul_ok muro__cmul_b muro__cmul_z
    muro__div muro__div_go muro__rem muro__rem_go
  )

  @reserved MapSet.new(@keywords ++ @base)

  @doc false
  def render(book, path) when is_list(book) and is_binary(path) do
    book = Muro.Prelude.for_emit(book)

    with :ok <- Muro.Emit.BufRefuse.prepare(book, :bend),
         :ok <- Muro.Fail.refuse_emit(book),
         :ok <- refuse_kinds(book) do
      compile(book, path)
    end
  end

  def render(_book, path) when is_binary(path),
    do: {:error, "#{Path.basename(path)} has no run to emit"}

  defp refuse_kinds(book) do
    case Enum.find(book, &(Map.get(&1, :kind) in @refuse_kinds)) do
      nil -> :ok
      %{kind: kind, name: name} -> {:error, "bend: #{construct(kind)} in #{name}"}
    end
  end

  defp construct(:session), do: "session"
  defp construct(:choreography), do: "choreography"
  defp construct(:family), do: "keyed family"
  defp construct(:temporal), do: "temporal formula"
  defp construct(:conform), do: "conformance"
  defp construct(:meet), do: "meeting"

  defp compile(book, path) do
    has_user_data = Enum.any?(book, &Muro.Emit.QuotientRaw.user_data?/1)
    has_run = Enum.any?(book, &(Map.get(&1, :mode) == :run))

    cond do
      not has_run and not has_user_data ->
        {:error, "#{Path.basename(path)} has no run to emit"}

      true ->
        elaborated =
          if has_run,
            do:
              IR.elaborate(book,
                closures: true,
                refuse_f32: true,
                machine_detail: true,
                type_params: true
              ),
            else: {:ok, []}

        case elaborated do
          {:ok, funs} ->
            book = Muro.Emit.QuotientRaw.prune(book, funs: funs, erased_qty: :kernel)
            data_defs = Enum.filter(book, &(Map.get(&1, :kind) == :data))
            build(book, data_defs, Enum.map(funs, &IR.normalize_fun/1), path)

          {:error, reason} ->
            {:error, elab_error(reason)}
        end
    end
  end

  defp elab_error({:named, reason, name}) when is_binary(reason) and is_binary(name),
    do: "bend: unsupported #{human(reason)} in #{name}"

  defp elab_error(reason) when is_binary(reason) do
    case Regex.run(~r/^c:([A-Za-z0-9_]+): run (\S+)/, reason) do
      [_, kind, name] -> "bend: unsupported #{human("c:" <> kind)} in #{name}"
      _ -> "bend: unsupported #{human(reason)}"
    end
  end

  defp elab_error(_), do: "bend: unsupported"

  defp human("c:machine"), do: "F32"
  defp human("c:tensor"), do: "tensor"
  defp human("c:stream"), do: "stream"
  defp human("c:string"), do: "string"
  defp human("c:lambda"), do: "closure"
  defp human("c:erased"), do: "erased"
  defp human("c:poly_partial"), do: "higher-rank polymorphism"
  defp human("c:unsupported"), do: "term"
  defp human("c:" <> rest), do: rest
  defp human(other), do: other

  defp build(book, data_defs, funs, path) do
    try do
      atoms = Muro.Ast.atoms(book)
      used = @reserved
      {type_of, used} = claim_types(data_defs, atoms, used)
      {ctors, fields, used} = claim_ctors(data_defs, atoms, type_of, used)
      {fun_of, used} = claim_funs(funs, used)
      data_kind = data_kinds(data_defs, fields)
      tparams = Map.new(data_defs, &{&1.name, type_params(&1)})
      tpositions = Map.new(data_defs, &{&1.name, type_positions(&1)})
      indexed = MapSet.new(for d <- data_defs, Map.get(d, :indices, []) != [], do: d.name)
      fun_tparams = Map.new(funs, &{&1.name, fun_tparam_slots(&1.params)})

      env = %{
        type_of: type_of,
        ctors: ctors,
        fields: fields,
        fun_of: fun_of,
        fun_params: Map.new(funs, &{&1.name, &1.params}),
        rets: Map.new(funs, &{&1.name, &1.ret}),
        data_kind: data_kind,
        tparams: tparams,
        tpositions: tpositions,
        indexed: indexed,
        fun_tparams: fun_tparams,
        fun_tparam_kinds: %{},
        tparam_kinds: %{},
        tparam_names: %{},
        where: nil,
        used: used,
        words: MapSet.new()
      }

      Enum.each(data_defs, &check_data!(env, &1))
      Enum.each(funs, &check_fun!(env, &1))

      case order_funs(funs) do
        {:error, names} ->
          {:error, "bend: mutual recursion in #{Enum.join(names, ", ")}"}

        {:ok, ordered} ->
          by_name = Map.new(funs, &{&1.name, &1})

          {srcs, {words, _fkinds}} =
            Enum.map_reduce(ordered, {env.words, %{}}, fn name, {words, fkinds} ->
              fun = Map.fetch!(by_name, name)
              body = float_term(fun.body, Enum.map(fun.params, &IR.param_name/1))
              tp_kinds = infer_tparam_kinds(env, fun, body, fkinds)
              fkinds = Map.put(fkinds, fun.name, tp_kinds)
              env_f = %{env | fun_tparam_kinds: fkinds, tparam_kinds: tp_kinds}
              check_fun_kinds!(env_f, fun, body)
              {src, words} = emit_fun(env_f, fun, body, words)
              {src, {words, fkinds}}
            end)

          data_src = data_source(env, data_defs, atoms)
          helper_src = word_helpers(words)

          {:ok,
           header(path) <>
             join_blocks([data_src, helper_src | srcs])}
      end
    catch
      {:bend, msg} -> {:error, msg}
    end
  end

  defp header(path) do
    vsn = Application.spec(:muro, :vsn) |> to_string()
    base = Path.basename(path)

    """
    # Code generated by muro #{vsn}. DO NOT EDIT.
    # #{base}
    import Base
    """
  end

  defp join_blocks(parts) do
    parts
    |> Enum.reject(&(&1 == ""))
    |> Enum.join("\n")
    |> then(fn s -> if String.ends_with?(s, "\n"), do: s, else: s <> "\n" end)
  end

  # -- names -----------------------------------------------------------------

  defp claim_types(data_defs, atoms, used) do
    used = if atoms == [], do: used, else: used

    {map, used} =
      Enum.map_reduce(data_defs, used, fn d, used ->
        {bend, used} = claim_ident(d.name, used)
        {{d.name, bend}, used}
      end)

    map = Map.new(map)

    {map, used} =
      if atoms == [] do
        {map, used}
      else
        {bend, used} = claim_ident("Atom", used)
        {Map.put(map, "Atom", bend), used}
      end

    {map, used}
  end

  defp claim_ctors(data_defs, atoms, type_of, used) do
    {rows, used} =
      Enum.map_reduce(data_defs, used, fn d, used ->
        tname = Map.fetch!(type_of, d.name)

        Enum.map_reduce(d.ctors, used, fn c, used ->
          fields = ctor_fields(c)
          {cname, used} = claim_ident(tname <> "_" <> ident_base(c.name), used)

          # Field names are local to the constructor. A pattern binder
          # may reuse the same word.
          {fb, _} =
            Enum.map_reduce(Enum.with_index(fields), MapSet.new(), fn {%{name: n} = f, i},
                                                                      local ->
              base = if n in [nil, "", "_"], do: "f#{i}", else: ident_base(n)
              {bend, local} = claim_ident(base, local)
              {%{f | bend: bend}, local}
            end)

          {{{d.name, c.name}, cname, fb}, used}
        end)
      end)

    {arows, used} =
      if atoms == [] do
        {[], used}
      else
        tname = Map.fetch!(type_of, "Atom")

        Enum.map_reduce(atoms, used, fn name, used ->
          {cname, used} = claim_ident(tname <> "_" <> ident_base(name), used)
          {{{"Atom", name}, cname, []}, used}
        end)
      end

    rows = List.flatten(rows) ++ arows
    ctors = Map.new(rows, fn {key, cname, _} -> {key, cname} end)
    fields = Map.new(rows, fn {key, _, fb} -> {key, fb} end)
    {ctors, fields, used}
  end

  defp claim_funs(funs, used) do
    Enum.map_reduce(funs, used, fn fun, used ->
      {bend, used} = claim_ident(fun.name, used)
      {{fun.name, bend}, used}
    end)
    |> then(fn {pairs, used} -> {Map.new(pairs), used} end)
  end

  defp claim_ident(name, used) do
    base = ident_base(name)
    base = if MapSet.member?(@reserved, base), do: base <> "_k", else: base
    claim(base, used)
  end

  defp ident_base(name) do
    if name =~ ~r/^[A-Za-z_][A-Za-z0-9_]*$/ and not MapSet.member?(@reserved, name) do
      name
    else
      enc = Muro.Emit.Name.encode(name)
      if enc == "" or MapSet.member?(@reserved, enc), do: enc <> "_k", else: enc
    end
  end

  defp claim(base, used) do
    if MapSet.member?(used, base),
      do: claim_n(base, 2, used),
      else: {base, MapSet.put(used, base)}
  end

  defp claim_n(base, n, used) do
    cand = "#{base}_#{n}"

    if MapSet.member?(used, cand),
      do: claim_n(base, n + 1, used),
      else: {cand, MapSet.put(used, cand)}
  end

  defp ctor_fields(c) do
    c.type
    |> telescope()
    |> Enum.reject(fn {q, _ast, _x} -> q == :erased or IR.erased_qty?(q) end)
    |> Enum.map(fn {q, ast, x} ->
      %{name: x, grade: IR.live_grade(q), ast: ast, bend: nil, lay: nil}
    end)
  end

  defp telescope(t), do: telescope(t, [])
  defp telescope({:pi, q, a, x, b}, acc), do: telescope(b, [{q, a, x} | acc])
  defp telescope(_t, acc), do: Enum.reverse(acc)

  defp type_params(d) do
    Enum.flat_map(Map.get(d, :params, []), fn
      {_q, x, a} when is_binary(x) -> if type_type?(a), do: [x], else: []
      _ -> []
    end)
  end

  defp type_positions(d) do
    d
    |> Map.get(:params, [])
    |> Enum.with_index()
    |> Enum.flat_map(fn
      {{_q, x, a}, i} when is_binary(x) -> if type_type?(a), do: [i], else: []
      _ -> []
    end)
  end

  defp fun_tparam_slots(params) do
    params
    |> Enum.with_index()
    |> Enum.flat_map(fn
      {{name, :type, :erased}, i} -> [{i, name}]
      _ -> []
    end)
  end

  defp type_param?(p), do: IR.param_grade(p) == :erased and IR.param_lay(p) == :type

  defp type_type?(:typ), do: true
  defp type_type?({:ann, t, _}), do: type_type?(t)
  defp type_type?(_), do: false

  # -- layouts ---------------------------------------------------------------

  defp data_kinds(data_defs, fields) do
    names = Enum.map(data_defs, & &1.name)
    env0 = %{data: Map.new(data_defs, &{&1.name, &1}), data_kind: %{}}

    direct =
      Enum.reduce(data_defs, %{}, fn d, acc ->
        tparams = MapSet.new(type_params(d))

        kind =
          Enum.any?(d.ctors, fn c ->
            Enum.any?(Map.get(fields, {d.name, c.name}, []), fn f ->
              lay = ast_lay(env0, f.ast, tparams)
              typeish?(lay)
            end)
          end)

        Map.put(acc, d.name, if(kind, do: :type, else: :data))
      end)

    grow_kinds(names, fields, direct)
  end

  defp typeish?({:fn, _, _}), do: true
  defp typeish?({:pair, _, _}), do: true
  defp typeish?({:stream, _}), do: true
  defp typeish?(_), do: false

  defp grow_kinds(names, fields, kinds) do
    more =
      Enum.reduce(names, kinds, fn n, acc ->
        hit =
          Enum.any?(Map.keys(fields), fn
            {^n, _} = key ->
              Enum.any?(fields[key], &field_typeish?(&1, acc))

            _ ->
              false
          end)

        if hit, do: Map.put(acc, n, :type), else: acc
      end)

    if more == kinds, do: kinds, else: grow_kinds(names, fields, more)
  end

  defp field_typeish?(%{lay: lay}, kinds) when lay != nil, do: mentions_type?(lay, kinds)

  defp field_typeish?(%{ast: ast}, kinds) do
    mentions_type?(ast, kinds)
  end

  defp mentions_type?({:data, n}, kinds), do: Map.get(kinds, n) == :type

  defp mentions_type?({:data, n, args}, kinds),
    do: Map.get(kinds, n) == :type or Enum.any?(args, &mentions_type?(&1, kinds))

  defp mentions_type?({:var, n}, kinds) when is_binary(n), do: Map.get(kinds, n) == :type
  defp mentions_type?({:def, n}, kinds) when is_binary(n), do: Map.get(kinds, n) == :type
  defp mentions_type?({:fn, _, _}, _), do: true
  defp mentions_type?({:pair, _, _}, _), do: true
  defp mentions_type?({:prod, _, _}, _), do: true
  defp mentions_type?({:stream, _}, _), do: true

  defp mentions_type?(t, kinds) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.any?(&mentions_type?(&1, kinds))

  defp mentions_type?(t, kinds) when is_list(t), do: Enum.any?(t, &mentions_type?(&1, kinds))
  defp mentions_type?(_, _), do: false

  defp check_data!(env, d) do
    tparams = MapSet.new(type_params(d))

    Enum.each(d.ctors, fn c ->
      Enum.each(Map.get(env.fields, {d.name, c.name}, []), fn f ->
        lay = ast_lay(%{data: %{d.name => d}}, f.ast, tparams)
        check_lay!(env, lay, d.name)
      end)
    end)
  end

  defp check_fun!(env, fun) do
    Enum.each(fun.params, fn p ->
      unless type_param?(p), do: check_lay!(env, IR.param_lay(p), fun.name)
    end)

    check_lay!(env, fun.ret, fun.name)
    check_term!(env, fun.body, fun.name)
  end

  defp check_lay!(_env, :u8, where), do: bend!("unsupported U8 in #{where}")
  defp check_lay!(_env, :u64, where), do: bend!("unsupported U64 in #{where}")
  defp check_lay!(_env, :i64, where), do: bend!("unsupported I64 in #{where}")
  defp check_lay!(_env, :slice, where), do: bend!("unsupported bytes in #{where}")
  defp check_lay!(_env, :f32, where), do: bend!("unsupported F32 in #{where}")
  defp check_lay!(_env, {:stream, _}, where), do: bend!("unsupported stream in #{where}")
  defp check_lay!(_env, :opaque, where), do: bend!("unsupported opaque in #{where}")
  defp check_lay!(env, {:opt, p}, where), do: check_lay!(env, p, where)

  defp check_lay!(env, {:pair, a, b}, where),
    do:
      (
        check_lay!(env, a, where)
        check_lay!(env, b, where)
      )

  defp check_lay!(env, {:fn, a, b}, where),
    do:
      (
        check_lay!(env, a, where)
        check_lay!(env, b, where)
      )

  defp check_lay!(env, {:data, name, args}, where) when is_list(args),
    do: Enum.each(data_type_args(env, name, args), &check_lay!(env, &1, where))

  defp check_lay!(_env, _, _), do: :ok

  defp check_term!(env, t, where) do
    case t do
      {:targ, lay} ->
        check_lay!(env, lay, where)

      {:let, _, :erased, _, _, body} ->
        check_term!(env, body, where)

      {:let, _, :opaque, _, val, :abort} ->
        check_term!(env, val, where)

      {:let, _, lay, _, val, body} ->
        check_lay!(env, lay, where)
        check_term!(env, val, where)
        check_term!(env, body, where)

      {:letp, _, _, lay, e, body} ->
        check_term!(env, e, where)
        check_lay!(env, lay, where)
        check_term!(env, body, where)

      {:lam, _, lay, _, body} ->
        check_lay!(env, lay, where)
        check_term!(env, body, where)

      {:match, scrut, kind, arms} ->
        check_term!(env, scrut, where)
        unless match?({:opt, :opaque}, kind), do: check_lay!(env, kind, where)
        check_term!(env, arms, where)

      {:stream, _, _, _} ->
        bend!("unsupported stream in #{where}")

      {:stream, _} ->
        bend!("unsupported stream in #{where}")

      {:uncons, _} ->
        bend!("unsupported stream in #{where}")

      {:f32, _, _} ->
        bend!("unsupported F32 in #{where}")

      {:byt, _} ->
        bend!("unsupported bytes in #{where}")

      {:bcat, _, _} ->
        bend!("unsupported bytes in #{where}")

      {:blen, _} ->
        bend!("unsupported bytes in #{where}")

      {:beq, _, _} ->
        bend!("unsupported bytes in #{where}")

      {:bsub, _, _, _} ->
        bend!("unsupported bytes in #{where}")

      {:bget, _, _} ->
        bend!("unsupported bytes in #{where}")

      {:btil, _, _} ->
        bend!("unsupported bytes in #{where}")

      {:baft, _, _} ->
        bend!("unsupported bytes in #{where}")

      {:bunc, _} ->
        bend!("unsupported bytes in #{where}")

      {:bfold, _, _, _, _} ->
        bend!("unsupported bytes in #{where}")

      {:sbytes, _} ->
        bend!("unsupported bytes in #{where}")

      {:wrd, k, op, _} when k in [:u8, :u64, :i64] and op not in [true, false, :none] ->
        bend!("unsupported #{word_name(k)} in #{where}")

      other when is_tuple(other) ->
        other |> Tuple.to_list() |> Enum.each(&check_term!(env, &1, where))

      other when is_list(other) ->
        Enum.each(other, &check_term!(env, &1, where))

      _ ->
        :ok
    end
  end

  defp word_name(:u8), do: "U8"
  defp word_name(:u64), do: "U64"
  defp word_name(:i64), do: "I64"

  defp ast_lay(_env, :nat, _), do: :nat
  defp ast_lay(_env, :unit, _), do: :unit
  defp ast_lay(_env, :empty, _), do: :empty
  defp ast_lay(_env, :string, _), do: :string
  defp ast_lay(_env, :bytes, _), do: :slice
  defp ast_lay(_env, :slice, _), do: :slice
  defp ast_lay(_env, :i64, _), do: :i64
  defp ast_lay(_env, :atom, _), do: {:data, "Atom"}
  defp ast_lay(_env, {:word, {:ty, k}, []}, _) when k in [:u8, :u32, :u64], do: k
  defp ast_lay(_env, {:word, :bool, []}, _), do: :wbool
  defp ast_lay(_env, {:word, {:optk, k}, []}, _), do: {:opt, k}
  defp ast_lay(_env, {:word, :opt, [a]}, tp), do: {:opt, ast_lay(%{data: %{}}, a, tp)}
  defp ast_lay(env, {:ann, t, _}, tp), do: ast_lay(env, t, tp)
  defp ast_lay(env, {:prod, a, b}, tp), do: {:pair, ast_lay(env, a, tp), ast_lay(env, b, tp)}

  defp ast_lay(env, {:pi, q, a, _x, b}, tp) do
    if q == :erased or IR.erased_qty?(q),
      do: ast_lay(env, b, tp),
      else: {:fn, ast_lay(env, a, tp), ast_lay(env, b, tp)}
  end

  defp ast_lay(env, {:stream, a}, tp), do: {:stream, ast_lay(env, a, tp)}
  defp ast_lay(env, {:var, n}, tp), do: var_lay(env, n, tp)
  defp ast_lay(env, {:def, n}, tp), do: var_lay(env, n, tp)

  defp ast_lay(env, {:app, _, _} = t, tp) do
    {head, args} = spine(t, [])

    case ast_lay(env, head, tp) do
      {:data, name, []} -> {:data, name, Enum.map(args, &ast_lay(env, &1, tp))}
      _ -> :opaque
    end
  end

  defp ast_lay(_, _, _), do: :opaque

  defp var_lay(_env, n, tp) do
    cond do
      MapSet.member?(tp, n) -> {:tparam, n}
      true -> {:data, n, []}
    end
  end

  defp spine({:app, f, a}, acc), do: spine(f, [a | acc])
  defp spine(head, acc), do: {head, acc}

  defp lay_kind(env, lay) do
    case lay do
      {:fn, _, _} ->
        :type

      {:stream, _} ->
        :type

      :opaque ->
        :type

      :slice ->
        :type

      {:pair, _a, _b} ->
        :type

      {:opt, p} ->
        lay_kind(env, p)

      {:data, n} ->
        Map.get(env.data_kind, n, :data)

      {:data, n, _} ->
        Map.get(env.data_kind, n, :data)

      {:tparam, n} ->
        Map.get(Map.get(env, :tparam_kinds, %{}), n, :type)

      _ ->
        :data
    end
  end

  defp non_data_label({:fn, _, _}), do: "function"
  defp non_data_label({:pair, _, _}), do: "pair"
  defp non_data_label(_), do: "non-Data value"

  # Infer Bend kinds (`:data` vs `:type`) for each erased type parameter of
  # `fun`. A parameter defaults to `:type` (accepting both `Data` and `Type`
  # arguments in Bend) and is promoted to `:data` whenever a value of that
  # type is copied (`+`), passed into a `Data` datatype or `Opt`, or forwarded
  # to a callee parameter requiring `Data`.
  defp infer_tparam_kinds(env, fun, body, fkinds) do
    slots = fun_tparam_slots(fun.params)

    if slots == [] do
      %{}
    else
      tp_names = Enum.map(slots, fn {_i, name} -> name end)
      tp_set = MapSet.new(tp_names)

      direct =
        MapSet.new()
        |> collect_data_reqs_params(env, fun.params, tp_set)
        |> collect_data_reqs_lay(env, fun.ret, tp_set)
        |> collect_data_reqs_term(env, fun, body, tp_set, fkinds)
        |> collect_copy_reqs(env, fun, body, tp_set)

      self_edges = collect_self_tparam_edges(body, fun.name, slots, tp_set)
      data_set = propagate_tparam_data(direct, self_edges)

      Map.new(tp_names, fn tp ->
        {tp, if(MapSet.member?(data_set, tp), do: :data, else: :type)}
      end)
    end
  end

  defp collect_data_reqs_params(acc, env, params, tp_set) do
    Enum.reduce(params, acc, fn p, acc ->
      if type_param?(p), do: acc, else: collect_data_reqs_lay(acc, env, IR.param_lay(p), tp_set)
    end)
  end

  defp collect_data_reqs_lay(acc, env, lay, tp_set) do
    case lay do
      {:data, name, args} when is_list(args) ->
        targs = data_type_args(env, name, args)

        acc =
          if Map.get(env.data_kind, name, :data) == :data do
            Enum.reduce(targs, acc, fn
              {:tparam, x}, a -> if MapSet.member?(tp_set, x), do: MapSet.put(a, x), else: a
              _, a -> a
            end)
          else
            acc
          end

        Enum.reduce(targs, acc, &collect_data_reqs_lay(&2, env, &1, tp_set))

      {:opt, {:tparam, x}} ->
        if MapSet.member?(tp_set, x), do: MapSet.put(acc, x), else: acc

      {:opt, p} ->
        collect_data_reqs_lay(acc, env, p, tp_set)

      {:pair, a, b} ->
        acc |> collect_data_reqs_lay(env, a, tp_set) |> collect_data_reqs_lay(env, b, tp_set)

      {:fn, a, b} ->
        acc |> collect_data_reqs_lay(env, a, tp_set) |> collect_data_reqs_lay(env, b, tp_set)

      _ ->
        acc
    end
  end

  defp collect_data_reqs_term(acc, env, fun, term, tp_set, fkinds) do
    case term do
      {:targ, lay} ->
        collect_data_reqs_lay(acc, env, lay, tp_set)

      {:call, callee, args} ->
        acc =
          if callee != fun.name do
            callee_slots = Map.get(env.fun_tparams, callee, [])
            callee_kinds = Map.get(fkinds, callee, %{})

            Enum.reduce(callee_slots, acc, fn {idx, ctp}, a ->
              if Map.get(callee_kinds, ctp) == :data do
                case Enum.at(args, idx) do
                  {:targ, {:tparam, x}} ->
                    if MapSet.member?(tp_set, x), do: MapSet.put(a, x), else: a

                  _ ->
                    a
                end
              else
                a
              end
            end)
          else
            acc
          end

        Enum.reduce(args, acc, &collect_data_reqs_term(&2, env, fun, &1, tp_set, fkinds))

      {:let, _, :erased, _, _, body} ->
        collect_data_reqs_term(acc, env, fun, body, tp_set, fkinds)

      {:let, _, lay, _, val, body} ->
        acc
        |> collect_data_reqs_lay(env, lay, tp_set)
        |> collect_data_reqs_term(env, fun, val, tp_set, fkinds)
        |> collect_data_reqs_term(env, fun, body, tp_set, fkinds)

      {:letp, _, _, lay, e, body} ->
        acc
        |> collect_data_reqs_lay(env, lay, tp_set)
        |> collect_data_reqs_term(env, fun, e, tp_set, fkinds)
        |> collect_data_reqs_term(env, fun, body, tp_set, fkinds)

      {:lam, _, lay, _, body} ->
        acc
        |> collect_data_reqs_lay(env, lay, tp_set)
        |> collect_data_reqs_term(env, fun, body, tp_set, fkinds)

      {:match, scrut, kind, arms} ->
        acc
        |> collect_data_reqs_lay(env, kind, tp_set)
        |> collect_data_reqs_term(env, fun, scrut, tp_set, fkinds)
        |> collect_data_reqs_term(env, fun, arms, tp_set, fkinds)

      t when is_tuple(t) ->
        t
        |> Tuple.to_list()
        |> Enum.reduce(acc, &collect_data_reqs_term(&2, env, fun, &1, tp_set, fkinds))

      t when is_list(t) ->
        Enum.reduce(t, acc, &collect_data_reqs_term(&2, env, fun, &1, tp_set, fkinds))

      _ ->
        acc
    end
  end

  defp collect_copy_reqs(acc, env, fun, body, tp_set) do
    counts = uses(body)

    {locals, acc} =
      Enum.reduce(fun.params, {%{}, acc}, fn p, {locs, a} ->
        if type_param?(p) do
          {locs, a}
        else
          name = IR.param_name(p)
          lay = IR.param_lay(p)
          grade = IR.param_grade(p)
          a = maybe_copy_req(a, Map.get(counts, name, 0), grade, lay, tp_set)
          {Map.put(locs, name, {lay, grade}), a}
        end
      end)

    walk_copy_reqs(acc, env, body, locals, tp_set)
  end

  defp maybe_copy_req(acc, n, :reuse, {:tparam, x}, tp_set) when n > 1 do
    if MapSet.member?(tp_set, x), do: MapSet.put(acc, x), else: acc
  end

  defp maybe_copy_req(acc, _n, _grade, _lay, _tp_set), do: acc

  defp walk_copy_reqs(acc, env, term, locals, tp_set) do
    case term do
      {:let, _name, :erased, _, _, body} ->
        walk_copy_reqs(acc, env, body, locals, tp_set)

      {:let, name, lay, grade, val, body} ->
        acc = walk_copy_reqs(acc, env, val, locals, tp_set)
        lay = if lay == :opaque, do: infer_term_lay(env, val, locals), else: lay
        acc = collect_data_reqs_lay(acc, env, lay, tp_set)
        acc = maybe_copy_req(acc, Map.get(uses(body), name, 0), grade, lay, tp_set)
        walk_copy_reqs(acc, env, body, Map.put(locals, name, {lay, grade}), tp_set)

      {:con, dname, cname, args} ->
        acc = Enum.reduce(args, acc, &walk_copy_reqs(&2, env, &1, locals, tp_set))
        con_lay = infer_term_lay(env, {:con, dname, cname, args}, locals)
        collect_data_reqs_lay(acc, env, con_lay, tp_set)

      {:letp, a, b, lay, e, body} ->
        acc = walk_copy_reqs(acc, env, e, locals, tp_set)
        {elay, egrade} = pair_source_info(env, e, locals)
        elay = refine_lay(env, lay, elay)
        acc = collect_data_reqs_lay(acc, env, elay, tp_set)
        {la, lb} = pair_lays(elay)
        b_uses = uses(body)
        acc = maybe_copy_req(acc, Map.get(b_uses, a, 0), egrade, la, tp_set)
        acc = maybe_copy_req(acc, Map.get(b_uses, b, 0), egrade, lb, tp_set)
        locals2 = locals |> Map.put(a, {la, egrade}) |> Map.put(b, {lb, egrade})
        walk_copy_reqs(acc, env, body, locals2, tp_set)

      {:lam, name, lay, grade, body} ->
        acc = maybe_copy_req(acc, Map.get(uses(body), name, 0), grade, lay, tp_set)
        walk_copy_reqs(acc, env, body, Map.put(locals, name, {lay, grade}), tp_set)

      {:match, scrut, kind, arms} ->
        acc = walk_copy_reqs(acc, env, scrut, locals, tp_set)
        {slay, sgrade} = scrut_source_info(env, scrut, kind, locals)

        Enum.reduce(arms, acc, fn {:arm, cname, binders, abody}, a ->
          flays = arm_field_lays(env, slay, cname)
          a_uses = uses(abody)

          {locals2, a} =
            Enum.reduce(Enum.with_index(binders), {locals, a}, fn {b, i}, {locs, a} ->
              {flay, fg} = Enum.at(flays, i, {:opaque, sgrade})
              fgrade = tighter(fg, sgrade)
              a = maybe_copy_req(a, Map.get(a_uses, b, 0), fgrade, flay, tp_set)
              {Map.put(locs, b, {flay, fgrade}), a}
            end)

          walk_copy_reqs(a, env, abody, locals2, tp_set)
        end)

      t when is_tuple(t) ->
        t
        |> Tuple.to_list()
        |> Enum.reduce(acc, &walk_copy_reqs(&2, env, &1, locals, tp_set))

      t when is_list(t) ->
        Enum.reduce(t, acc, &walk_copy_reqs(&2, env, &1, locals, tp_set))

      _ ->
        acc
    end
  end

  defp pair_source_info(_env, {:var, v}, locals) do
    Map.get(locals, v, {:opaque, :affine})
  end

  defp pair_source_info(env, e, locals), do: {infer_term_lay(env, e, locals), :affine}

  defp scrut_source_info(env, {:var, v}, kind, locals) do
    case Map.get(locals, v) do
      {lay, grade} -> {best_match_lay(env, lay, kind), grade}
      nil -> {kind, :affine}
    end
  end

  defp scrut_source_info(_env, _scrut, kind, _locals), do: {kind, :affine}

  defp best_match_lay(_env, _lay, :atom), do: :atom
  defp best_match_lay(env, lay, kind), do: refine_lay(env, lay, kind)

  defp arm_field_lays(_env, :nat, "suc"), do: [{:nat, :reuse}]
  defp arm_field_lays(_env, {:opt, pay}, "wsome"), do: [{pay, :reuse}]

  defp arm_field_lays(env, {:data, dname, args}, cname) when is_list(args) do
    data_field_lays(env, dname, args, cname)
  end

  defp arm_field_lays(env, {:data, dname}, cname) do
    data_field_lays(env, dname, [], cname)
  end

  defp arm_field_lays(_env, _kind, _cname), do: []

  defp data_field_lays(env, dname, scrut_args, cname) do
    tparams = Map.get(env.tparams, dname, [])
    targs = data_type_args(env, dname, scrut_args)

    dsubst =
      tparams
      |> Enum.with_index()
      |> Map.new(fn {tp, i} -> {tp, Enum.at(targs, i, :opaque)} end)

    tp_set = MapSet.new(tparams)

    env.fields
    |> Map.get({dname, cname}, [])
    |> Enum.map(fn f ->
      lay =
        case f do
          %{lay: lay} when lay != nil -> lay
          %{ast: ast} -> ast_lay(%{data: env}, ast, tp_set) |> subst_lay(dsubst)
          other -> other
        end

      grade = Map.get(f, :grade, :reuse)
      {lay, grade}
    end)
  end

  defp infer_term_lay(_env, {:var, n}, locals) do
    case Map.get(locals, n) do
      {lay, _} -> lay
      nil -> :opaque
    end
  end

  defp infer_term_lay(env, {:call, name, args}, _locals) do
    ret = Map.get(env.rets, name, :opaque)
    slots = Map.get(env.fun_tparams, name, [])
    subst_call_ret(ret, slots, args)
  end

  defp infer_term_lay(env, {:con, dname, cname, args}, locals) do
    con_lay_from_args(env, dname, cname, Enum.map(args, &infer_term_lay(env, &1, locals)))
  end

  defp infer_term_lay(env, {:pair, a, b}, locals) do
    {:pair, infer_term_lay(env, a, locals), infer_term_lay(env, b, locals)}
  end

  defp infer_term_lay(_env, :ze, _locals), do: :nat
  defp infer_term_lay(_env, {:nat, _}, _locals), do: :nat
  defp infer_term_lay(_env, {:su, _}, _locals), do: :nat
  defp infer_term_lay(_env, :tt, _locals), do: :unit
  defp infer_term_lay(_env, {:str, _}, _locals), do: :string
  defp infer_term_lay(_env, _, _locals), do: :opaque

  defp collect_self_tparam_edges(term, fname, slots, tp_set) do
    case term do
      {:call, ^fname, args} ->
        Enum.flat_map(slots, fn {idx, ctp} ->
          case Enum.at(args, idx) do
            {:targ, {:tparam, x}} when x != ctp ->
              if MapSet.member?(tp_set, x), do: [{ctp, x}], else: []

            _ ->
              []
          end
        end)

      t when is_tuple(t) ->
        t
        |> Tuple.to_list()
        |> Enum.flat_map(&collect_self_tparam_edges(&1, fname, slots, tp_set))

      t when is_list(t) ->
        Enum.flat_map(t, &collect_self_tparam_edges(&1, fname, slots, tp_set))

      _ ->
        []
    end
  end

  defp propagate_tparam_data(set, edges) do
    more =
      Enum.reduce(edges, set, fn {from, to}, acc ->
        if MapSet.member?(acc, from), do: MapSet.put(acc, to), else: acc
      end)

    if more == set, do: set, else: propagate_tparam_data(more, edges)
  end

  # Verify that every type argument passed to a Data-kinded datatype or a
  # Data-kinded function parameter actually has Bend kind Data.
  defp check_fun_kinds!(env, fun, body) do
    Enum.each(fun.params, fn p ->
      unless type_param?(p), do: check_lay_kinds!(env, IR.param_lay(p), fun.name)
    end)

    check_lay_kinds!(env, fun.ret, fun.name)
    check_term_kinds!(env, body, fun.name)
  end

  defp check_lay_kinds!(env, lay, where) do
    case lay do
      {:data, name, args} when is_list(args) ->
        targs = data_type_args(env, name, args)

        if Map.get(env.data_kind, name, :data) == :data do
          Enum.each(targs, fn arg ->
            if lay_kind(env, arg) != :data do
              bend!("unsupported non-Data type argument in #{where}")
            end
          end)
        end

        Enum.each(targs, &check_lay_kinds!(env, &1, where))

      {:opt, p} ->
        check_lay_kinds!(env, p, where)

      {:pair, a, b} ->
        check_lay_kinds!(env, a, where)
        check_lay_kinds!(env, b, where)

      {:fn, a, b} ->
        check_lay_kinds!(env, a, where)
        check_lay_kinds!(env, b, where)

      _ ->
        :ok
    end
  end

  defp check_term_kinds!(env, term, where) do
    case term do
      {:targ, lay} ->
        check_lay_kinds!(env, lay, where)

      {:call, callee, args} ->
        slots = Map.get(env.fun_tparams, callee, [])
        ckinds = Map.get(env.fun_tparam_kinds, callee, %{})

        Enum.each(slots, fn {idx, ctp} ->
          if Map.get(ckinds, ctp) == :data do
            case Enum.at(args, idx) do
              {:targ, arg_lay} ->
                if lay_kind(env, arg_lay) != :data do
                  bend!("unsupported non-Data type argument in #{where}")
                end

              _ ->
                :ok
            end
          end
        end)

        Enum.each(args, &check_term_kinds!(env, &1, where))

      {:let, _, :erased, _, _, body} ->
        check_term_kinds!(env, body, where)

      {:let, _, lay, _, val, body} ->
        check_lay_kinds!(env, lay, where)
        check_term_kinds!(env, val, where)
        check_term_kinds!(env, body, where)

      {:letp, _, _, lay, e, body} ->
        check_lay_kinds!(env, lay, where)
        check_term_kinds!(env, e, where)
        check_term_kinds!(env, body, where)

      {:lam, _, lay, _, body} ->
        check_lay_kinds!(env, lay, where)
        check_term_kinds!(env, body, where)

      {:match, scrut, kind, arms} ->
        check_lay_kinds!(env, kind, where)
        check_term_kinds!(env, scrut, where)
        check_term_kinds!(env, arms, where)

      t when is_tuple(t) ->
        t |> Tuple.to_list() |> Enum.each(&check_term_kinds!(env, &1, where))

      t when is_list(t) ->
        Enum.each(t, &check_term_kinds!(env, &1, where))

      _ ->
        :ok
    end
  end

  defp subst_lay({:tparam, x}, subst), do: Map.get(subst, x, {:tparam, x})
  defp subst_lay({:pair, a, b}, subst), do: {:pair, subst_lay(a, subst), subst_lay(b, subst)}
  defp subst_lay({:opt, p}, subst), do: {:opt, subst_lay(p, subst)}
  defp subst_lay({:fn, a, b}, subst), do: {:fn, subst_lay(a, subst), subst_lay(b, subst)}

  defp subst_lay({:data, n, args}, subst) when is_list(args),
    do: {:data, n, Enum.map(args, &subst_lay(&1, subst))}

  defp subst_lay(other, _subst), do: other

  defp subst_call_ret(ret, [], _args), do: ret

  defp subst_call_ret(ret, slots, args) do
    subst =
      Enum.reduce(slots, %{}, fn {idx, tp}, acc ->
        case Enum.at(args, idx) do
          {:targ, lay} -> Map.put(acc, tp, lay)
          _ -> acc
        end
      end)

    subst_lay(ret, subst)
  end

  defp data_type_args(env, n, args) do
    params = Map.get(env.tparams, n, [])
    positions = Map.get(env.tpositions, n, [])

    cond do
      params == [] ->
        []

      args == [] ->
        []

      length(args) == length(params) ->
        args

      positions != [] ->
        Enum.map(positions, &Enum.at(args, &1, :opaque))

      true ->
        Enum.take(args, -length(params))
    end
  end

  # -- order -----------------------------------------------------------------

  defp order_funs(funs) do
    names = Enum.map(funs, & &1.name)
    index = Map.new(Enum.with_index(names))
    known = MapSet.new(names)

    deps =
      Map.new(funs, fn f ->
        {f.name,
         f.body
         |> calls()
         |> Enum.filter(&(&1 != f.name and MapSet.member?(known, &1)))
         |> Enum.uniq()}
      end)

    ready = Enum.filter(names, &(deps[&1] == [])) |> Enum.sort_by(&index[&1])
    emit_ready(ready, deps, index, MapSet.new(), [])
  end

  defp emit_ready([], deps, index, seen, acc) do
    rest = deps |> Map.keys() |> Enum.reject(&MapSet.member?(seen, &1))

    if rest == [] do
      {:ok, Enum.reverse(acc)}
    else
      {:error, Enum.sort_by(rest, &index[&1])}
    end
  end

  defp emit_ready([n | ready], deps, index, seen, acc) do
    seen = MapSet.put(seen, n)

    fresh =
      deps
      |> Enum.filter(fn {m, ds} ->
        not MapSet.member?(seen, m) and Enum.all?(ds, &MapSet.member?(seen, &1))
      end)
      |> Enum.map(&elem(&1, 0))

    ready =
      (ready ++ fresh)
      |> Enum.uniq()
      |> Enum.sort_by(&index[&1])

    emit_ready(ready, deps, index, seen, [n | acc])
  end

  defp calls(t), do: calls(t, []) |> Enum.reverse() |> Enum.uniq()
  defp calls({:call, name, args}, acc) when is_binary(name), do: calls(args, [name | acc])
  defp calls(t, acc) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.reduce(acc, &calls/2)
  defp calls(t, acc) when is_list(t), do: Enum.reduce(t, acc, &calls/2)
  defp calls(_, acc), do: acc

  # -- data source -----------------------------------------------------------

  defp data_source(env, data_defs, atoms) do
    atom_src =
      if atoms == [] do
        ""
      else
        tname = Map.fetch!(env.type_of, "Atom")
        ctors = Enum.map(atoms, &"  #{Map.fetch!(env.ctors, {"Atom", &1})}{}")
        "type #{tname} is Data:\n" <> Enum.join(ctors, "\n") <> "\n"
      end

    rows =
      Enum.map(data_defs, fn d ->
        tname = Map.fetch!(env.type_of, d.name)
        params = Map.fetch!(env.tparams, d.name)
        kind = Map.get(env.data_kind, d.name, :data)
        pk = if kind == :data, do: "Data", else: "Type"

        head =
          case params do
            [] -> "type #{tname} is #{pk}:"
            ps -> "type #{tname}<" <> Enum.map_join(ps, ", ", &"-#{&1}: #{pk}") <> "> is #{pk}:"
          end

        ctors =
          Enum.map(d.ctors, fn c ->
            cname = Map.fetch!(env.ctors, {d.name, c.name})
            fs = Map.get(env.fields, {d.name, c.name}, [])

            denv = %{
              env
              | where: d.name,
                tparam_kinds: Map.new(params, &{&1, kind}),
                tparam_names: Map.new(params, &{&1, &1})
            }

            inner =
              Enum.map_join(
                fs,
                ", ",
                &"#{&1.bend}: #{ty(denv, ast_lay(%{data: env}, &1.ast, MapSet.new(params)), kind)}"
              )

            "  #{cname}{#{inner}}"
          end)

        body = if ctors == [], do: "", else: "\n" <> Enum.join(ctors, "\n")
        head <> body <> "\n"
      end)

    atom_src <> Enum.join(rows, "\n")
  end

  defp ty(env, lay, quant \\ :data) do
    case lay do
      :nat -> "Nat"
      :unit -> "Unit"
      :empty -> "Empty"
      :wbool -> "Bool"
      :u32 -> "U32"
      :string -> "String"
      {:tparam, n} -> Map.get(Map.get(env, :tparam_names, %{}), n, n)
      {:pair, a, b} -> "(#{ty(env, a, quant)} & #{ty(env, b, quant)})"
      {:fn, a, b} -> "(#{ty(env, a, :type)} -> #{ty(env, b, :type)})"
      {:opt, p} -> "Maybe<#{maybe_q(env, p)}, #{ty(env, p, quant)}>"
      {:data, n} -> render_data(env, n, [])
      {:data, n, args} -> render_data(env, n, args)
      :opaque -> bend!("unsupported opaque in #{ty_where(env)}")
      other -> bend!("unsupported #{inspect(other)} in #{ty_where(env)}")
    end
  end

  defp maybe_q(env, p), do: if(lay_kind(env, p) == :data, do: "&2", else: "&1")

  defp render_data(env, n, args) do
    tname = Map.get(env.type_of, n) || bend!("unsupported data #{n} in #{ty_where(env)}")
    params = Map.get(env.tparams, n, [])
    kind = Map.get(env.data_kind, n, :data)

    type_args =
      case {params, args} do
        {[], _} ->
          []

        {_ps, []} ->
          bend!("unsupported opaque in #{ty_where(env)}")

        {_ps, args} ->
          env |> data_type_args(n, args) |> Enum.map(&ty(env, &1, kind))
      end

    case type_args do
      [] -> tname
      xs -> "#{tname}<" <> Enum.join(xs, ", ") <> ">"
    end
  end

  defp ty_where(env), do: Map.get(env, :where) || "type"

  # -- functions -------------------------------------------------------------

  defp emit_fun(env, fun, body, words) do
    params = fun.params
    bend = Map.fetch!(env.fun_of, fun.name)

    case rec_plan(fun.name, params, body) do
      :refuse ->
        bend!("recursion in #{fun.name} is not structural")

      :direct ->
        {src, words, _calls, _used} =
          emit_one(env, fun, bend, params, body, bend, params, words)

        {src, words}

      {:reorder, order} ->
        rec_params = Enum.map(order, &Enum.at(params, &1))
        body = rewrite_self(body, fun.name, order)
        {rec, used} = claim_ident(bend <> "_rec", env.used)
        env = %{env | used: used}

        {rec_src, words, _calls, _used} =
          emit_one(env, fun, rec, rec_params, body, rec, rec_params, words)

        wrap = wrapper(env, fun, bend, params, rec, rec_params)
        {rec_src <> "\n" <> wrap, words}
    end
  end

  defp emit_one(env, fun, bend_name, sig_params, body, self_name, self_params, words) do
    plus = plus_params(env, fun.name, sig_params, body)

    live_positions =
      sig_params
      |> Enum.with_index()
      |> Enum.reject(fn {p, _i} -> type_param?(p) end)
      |> Map.new(fn {p, i} -> {IR.param_name(p), i} end)

    st = %{
      env: %{env | where: fun.name, tparam_names: %{}},
      fun: fun.name,
      self: self_name,
      self_params: self_params,
      self_tparams: fun_tparam_slots(self_params),
      tparams_in_scope: [],
      locals: %{},
      legal: MapSet.new(Map.keys(live_positions)),
      direct_params: MapSet.new(Map.keys(live_positions)),
      var_pos: live_positions,
      matched_after: -1,
      helpers: [],
      n: 0,
      calls_self: false,
      words: words,
      depth: 0,
      ret: fun.ret
    }

    {local_rows, st} =
      Enum.map_reduce(sig_params, st, fn p, st ->
        src = IR.param_name(p)

        if type_param?(p) do
          {b, st} = bind_name(st, src)
          kind = Map.get(st.env.tparam_kinds, src, :type)
          kstr = if kind == :data, do: "Data", else: "Type"
          tp_names = Map.put(st.env.tparam_names, src, b)

          st = %{
            st
            | env: %{st.env | tparam_names: tp_names},
              tparams_in_scope: st.tparams_in_scope ++ [{src, kind}]
          }

          {"-#{b}: #{kstr}", st}
        else
          {b, st} = bind_name(st, src)
          mark = if MapSet.member?(plus, src), do: "+", else: ""
          row = "#{mark}#{b}: #{ty(st.env, IR.param_lay(p))}"
          st = put_local(st, src, b, IR.param_lay(p), IR.param_grade(p))
          {row, st}
        end
      end)

    {text, st} = emit_block(st, body, fun.ret)

    note = if Map.get(fun, :export, true) == false, do: "# run internal #{fun.name}\n", else: ""

    src =
      note <>
        Enum.join(Enum.reverse(st.helpers), "\n") <>
        if(st.helpers == [], do: "", else: "\n") <>
        "def #{bend_name}(#{Enum.join(local_rows, ", ")}) -> #{ty(st.env, fun.ret)}:\n" <>
        indent(text, 1) <>
        "\n"

    {src, st.words, st.calls_self, st.env.used}
  end

  defp wrapper(env, fun, bend, params, rec, rec_params) do
    {named, {_, tp_names}} =
      Enum.map_reduce(params, {env.used, %{}}, fn p, {used, tp_names} ->
        src = IR.param_name(p)
        {b, used} = claim_ident(src, used)

        if type_param?(p) do
          kind = Map.get(env.tparam_kinds, src, :type)
          {{:tparam, src, b, kind}, {used, Map.put(tp_names, src, b)}}
        else
          {{:live, src, b, IR.param_lay(p)}, {used, tp_names}}
        end
      end)

    wenv = %{env | where: fun.name, tparam_names: tp_names}

    by_key =
      Map.new(named, fn
        {:tparam, src, b, _} -> {{:tparam, src}, b}
        {:live, src, b, _} -> {{:live, src}, b}
      end)

    rows =
      Enum.map(named, fn
        {:tparam, _src, b, kind} -> "-#{b}: #{if kind == :data, do: "Data", else: "Type"}"
        {:live, _src, b, lay} -> "#{b}: #{ty(wenv, lay)}"
      end)

    args =
      Enum.map_join(rec_params, ", ", fn p ->
        key = if type_param?(p), do: {:tparam, IR.param_name(p)}, else: {:live, IR.param_name(p)}
        Map.fetch!(by_key, key)
      end)

    "def #{bend}(#{Enum.join(rows, ", ")}) -> #{ty(wenv, fun.ret)}:\n  #{rec}(#{args})\n"
  end

  defp plus_params(env, fname, params, body) do
    counts = uses(body)

    Enum.reduce(params, MapSet.new(), fn p, acc ->
      if type_param?(p) do
        acc
      else
        src = IR.param_name(p)
        n = Map.get(counts, src, 0)
        grade = IR.param_grade(p)
        lay = IR.param_lay(p)

        cond do
          n <= 1 ->
            acc

          grade in [:linear, :affine] ->
            bend!("#{grade} #{src} used more than once in #{fname}")

          lay_kind(env, lay) != :data ->
            bend!("#{non_data_label(lay)} #{src} used more than once in #{fname}")

          true ->
            MapSet.put(acc, src)
        end
      end
    end)
  end

  defp bind_name(st, src) do
    {b, used} = claim_ident(src, st.env.used)
    {b, %{st | env: %{st.env | used: used}}}
  end

  defp put_local(st, src, bend, lay, grade) do
    %{st | locals: Map.put(st.locals, src, %{bend: bend, lay: lay, grade: grade})}
  end

  # -- recursion shape -------------------------------------------------------

  defp rec_plan(name, params, body) do
    shapes = self_shapes(body, name, params, %{})
    match_edges = match_order_edges(body, params)
    dep_edges = tparam_dep_edges(params)
    n = length(params)
    id = Enum.to_list(0..(n - 1)//1)

    if valid_order?(id, shapes, match_edges, dep_edges) do
      :direct
    else
      case find_order(params, shapes, match_edges, dep_edges) do
        {:ok, order} ->
          {:reorder, order}

        :none ->
          if shapes == [], do: :direct, else: :refuse
      end
    end
  end

  defp valid_order?(order, shapes, match_edges, dep_edges) do
    pos = Map.new(Enum.with_index(order))

    edges_ok =
      Enum.all?(dep_edges, fn {a, b} -> Map.fetch!(pos, a) < Map.fetch!(pos, b) end) and
        Enum.all?(match_edges, fn {a, b} -> Map.fetch!(pos, a) < Map.fetch!(pos, b) end)

    rec_ok =
      shapes == [] or
        Enum.all?(shapes, fn shape ->
          re = Enum.map(order, &Enum.at(shape, &1))
          shrinks_first?(re)
        end)

    edges_ok and rec_ok
  end

  defp find_order(params, shapes, match_edges, dep_edges) do
    {erased_idxs, live_idxs} =
      params
      |> Enum.with_index()
      |> Enum.split_with(fn {p, _i} -> type_param?(p) end)
      |> then(fn {es, ls} -> {Enum.map(es, &elem(&1, 1)), Enum.map(ls, &elem(&1, 1))} end)

    live_set = MapSet.new(live_idxs)

    live_edges =
      Enum.filter(match_edges, fn {a, b} ->
        MapSet.member?(live_set, a) and MapSet.member?(live_set, b)
      end)

    prio_fn = fn i -> {param_rec_rank(shapes, i), i} end
    plain_fn = fn i -> i end

    candidates =
      [
        topo_order(live_idxs, live_edges, plain_fn),
        topo_order(live_idxs, live_edges, prio_fn)
      ] ++
        Enum.map(live_idxs, fn first ->
          if Enum.any?(live_edges, fn {_a, b} -> b == first end) do
            :error
          else
            case topo_order(live_idxs -- [first], live_edges, prio_fn) do
              {:ok, rest} -> {:ok, [first | rest]}
              :error -> :error
            end
          end
        end)

    Enum.find_value(candidates, :none, fn
      {:ok, live_order} ->
        order = erased_idxs ++ live_order
        if valid_order?(order, shapes, match_edges, dep_edges), do: {:ok, order}, else: nil

      :error ->
        nil
    end)
  end

  defp param_rec_rank([], _i), do: 0

  defp param_rec_rank(shapes, i) do
    tags = Enum.map(shapes, &Enum.at(&1, i))

    cond do
      Enum.all?(tags, &(&1 == :shrink)) -> 0
      Enum.all?(tags, &(&1 in [:shrink, :same])) -> 1
      Enum.all?(tags, &(&1 == :same)) -> 2
      true -> 3
    end
  end

  defp topo_order(nodes, edges, rank_fn) do
    node_set = MapSet.new(nodes)

    edges =
      Enum.filter(edges, fn {a, b} ->
        a != b and MapSet.member?(node_set, a) and MapSet.member?(node_set, b)
      end)

    topo_step(nodes, edges, rank_fn, [])
  end

  defp topo_step([], _edges, _rank_fn, acc), do: {:ok, Enum.reverse(acc)}

  defp topo_step(remaining, edges, rank_fn, acc) do
    blocked = MapSet.new(edges, fn {_a, b} -> b end)
    ready = Enum.reject(remaining, &MapSet.member?(blocked, &1))

    case Enum.min_by(ready, rank_fn, fn -> nil end) do
      nil ->
        :error

      pick ->
        rest = remaining -- [pick]
        edges2 = Enum.reject(edges, fn {a, _b} -> a == pick end)
        topo_step(rest, edges2, rank_fn, [pick | acc])
    end
  end

  defp tparam_dep_edges(params) do
    indexed = Enum.with_index(params)

    for {{tp, :type, :erased}, ei} <- indexed,
        {p, li} <- indexed,
        not type_param?(p),
        mentions_tparam?(IR.param_lay(p), tp) do
      {ei, li}
    end
  end

  defp mentions_tparam?({:tparam, x}, x), do: true

  defp mentions_tparam?(t, x) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.any?(&mentions_tparam?(&1, x))

  defp mentions_tparam?(t, x) when is_list(t), do: Enum.any?(t, &mentions_tparam?(&1, x))
  defp mentions_tparam?(_, _), do: false

  defp match_order_edges(body, params) do
    param_idx =
      params
      |> Enum.with_index()
      |> Enum.reject(fn {p, _i} -> type_param?(p) end)
      |> Map.new(fn {p, i} -> {IR.param_name(p), i} end)

    collect_match_edges(body, param_idx, MapSet.new(), []) |> Enum.uniq()
  end

  defp collect_match_edges(term, param_idx, ancestors, acc) do
    case term do
      {:match, {:var, v}, _k, arms} ->
        case Map.fetch(param_idx, v) do
          {:ok, idx} ->
            acc =
              Enum.reduce(ancestors, acc, fn anc, a ->
                if anc != idx, do: [{anc, idx} | a], else: a
              end)

            anc2 = MapSet.put(ancestors, idx)

            Enum.reduce(arms, acc, fn {:arm, _, binders, abody}, a ->
              pidx2 = Map.drop(param_idx, binders)
              collect_match_edges(abody, pidx2, anc2, a)
            end)

          :error ->
            Enum.reduce(arms, acc, fn {:arm, _, binders, abody}, a ->
              pidx2 = Map.drop(param_idx, binders)
              collect_match_edges(abody, pidx2, ancestors, a)
            end)
        end

      {:letp, a, b, _lay, {:var, v}, body} ->
        case Map.fetch(param_idx, v) do
          {:ok, idx} ->
            acc =
              Enum.reduce(ancestors, acc, fn anc, acc2 ->
                if anc != idx, do: [{anc, idx} | acc2], else: acc2
              end)

            pidx2 = Map.drop(param_idx, [a, b])
            collect_match_edges(body, pidx2, MapSet.put(ancestors, idx), acc)

          :error ->
            pidx2 = Map.drop(param_idx, [a, b])
            collect_match_edges(body, pidx2, ancestors, acc)
        end

      {:letp, a, b, _lay, e, body} ->
        acc = collect_match_edges(e, param_idx, ancestors, acc)
        collect_match_edges(body, Map.drop(param_idx, [a, b]), ancestors, acc)

      {:let, x, _, _, val, body} ->
        acc = collect_match_edges(val, param_idx, ancestors, acc)
        collect_match_edges(body, Map.delete(param_idx, x), ancestors, acc)

      {:lam, x, _, _, body} ->
        collect_match_edges(body, Map.delete(param_idx, x), ancestors, acc)

      t when is_tuple(t) ->
        t
        |> Tuple.to_list()
        |> Enum.reduce(acc, &collect_match_edges(&1, param_idx, ancestors, &2))

      t when is_list(t) ->
        Enum.reduce(t, acc, &collect_match_edges(&1, param_idx, ancestors, &2))

      _ ->
        acc
    end
  end

  defp shrinks_first?(tags) do
    case Enum.drop_while(tags, &(&1 in [:same, :erased])) do
      [:shrink | _] -> true
      _ -> false
    end
  end

  defp self_shapes(term, name, params, smaller) do
    case term do
      {:call, ^name, args} ->
        [shape_of(args, params, smaller)]

      {:match, {:var, v}, _k, arms} ->
        origin = origin_of(v, params, smaller)

        Enum.flat_map(arms, fn {:arm, _, binders, body} ->
          smaller2 =
            if origin == nil do
              smaller
            else
              Enum.reduce(binders, smaller, &Map.put(&2, &1, origin))
            end

          self_shapes(body, name, params, smaller2)
        end)

      {:let, x, _, _, val, body} ->
        self_shapes(val, name, params, smaller) ++
          self_shapes(body, name, params, Map.delete(smaller, x))

      {:letp, a, b, _lay, {:var, v}, body} ->
        origin = origin_of(v, params, smaller)

        smaller2 =
          if origin == nil do
            smaller |> Map.delete(a) |> Map.delete(b)
          else
            smaller |> Map.put(a, origin) |> Map.put(b, origin)
          end

        self_shapes(body, name, params, smaller2)

      {:letp, a, b, _lay, e, body} ->
        self_shapes(e, name, params, smaller) ++
          self_shapes(body, name, params, smaller |> Map.delete(a) |> Map.delete(b))

      {:lam, x, _, _, body} ->
        self_shapes(body, name, params, Map.delete(smaller, x))

      t when is_tuple(t) ->
        t |> Tuple.to_list() |> Enum.flat_map(&self_shapes(&1, name, params, smaller))

      t when is_list(t) ->
        Enum.flat_map(t, &self_shapes(&1, name, params, smaller))

      _ ->
        []
    end
  end

  defp origin_of(v, params, smaller) do
    idx = Enum.find_index(params, &(not type_param?(&1) and IR.param_name(&1) == v))
    idx || Map.get(smaller, v)
  end

  defp shape_of(args, params, smaller) do
    Enum.map(Enum.zip(args, Enum.with_index(params)), fn {arg, {p, i}} ->
      if type_param?(p) do
        :erased
      else
        pname = IR.param_name(p)

        case arg do
          {:var, ^pname} -> :same
          {:var, v} -> if Map.get(smaller, v) == i, do: :shrink, else: :change
          _ -> :change
        end
      end
    end)
  end

  # -- float -----------------------------------------------------------------

  # `extra` is the enclosing parameters. A fresh arm name must not reuse
  # one of them, even when that parameter is absent from this subterm.
  defp float_term(t, extra) do
    taken = MapSet.union(name_set(t), MapSet.new(extra))
    {t, _} = float_one(t, 0, taken)
    t
  end

  defp float_one(_t, d, _taken) when d > 400, do: bend!("unsupported match position")

  defp float_one({:let, _x, :erased, _, _, body}, d, taken), do: float_one(body, d + 1, taken)

  defp float_one({:let, x, _lay, _g, {:var, y}, body}, d, taken) do
    {body, taken} = subst(body, x, {:var, y}, taken)
    float_one(body, d + 1, taken)
  end

  defp float_one({:let, x, lay, g, val, body}, d, taken) do
    {val, taken} = float_one(val, d + 1, taken)
    {body, taken} = float_one(body, d + 1, taken)

    cond do
      match?(val) ->
        {s, k, arms} = unpack(val)

        {arms, taken} =
          shield(arms, body, [x], taken, fn ab -> {:let, x, lay, g, ab, body} end)

        float_one({:match, s, k, arms}, d + 1, taken)

      match?(body) ->
        {s, k, arms} = unpack(body)

        if mentions?(s, x) do
          {{:let, x, lay, g, val, body}, taken}
        else
          {arms, taken} =
            shield(arms, val, [x], taken, fn ab -> {:let, x, lay, g, val, ab} end)

          float_one({:match, s, k, arms}, d + 1, taken)
        end

      true ->
        {{:let, x, lay, g, val, body}, taken}
    end
  end

  defp float_one({:letp, a, b, lay, e, body}, d, taken) do
    {e, taken} = float_one(e, d + 1, taken)
    {body, taken} = float_one(body, d + 1, taken)

    cond do
      match?(e) ->
        {s, k, arms} = unpack(e)

        {arms, taken} =
          shield(arms, body, [a, b], taken, fn ab -> {:letp, a, b, lay, ab, body} end)

        float_one({:match, s, k, arms}, d + 1, taken)

      match?({:let, _, _, _, _, _}, e) ->
        {:let, x, xlay, g, val, inner} = e
        {[x2], inner, taken} = avoid([x], inner, body, [], taken)
        float_one({:let, x2, xlay, g, val, {:letp, a, b, lay, inner, body}}, d + 1, taken)

      match?({:letp, _, _, _, _, _}, e) ->
        {:letp, c, d2, elay, inner_e, inner_body} = e

        {[c2, d3], inner_body, taken} =
          if c == d2 do
            {c2, taken} = freshen(c, taken)
            {[d3], inner_body, taken} = avoid([d2], inner_body, body, [c2], taken)
            {[c2, d3], inner_body, taken}
          else
            avoid([c, d2], inner_body, body, [], taken)
          end

        float_one(
          {:letp, c2, d3, elay, inner_e, {:letp, a, b, lay, inner_body, body}},
          d + 1,
          taken
        )

      match?({:pair, _, _}, e) ->
        {:pair, p, q} = e
        {la, lb} = pair_lays(lay)

        {a2, body, taken} =
          if MapSet.member?(free_set(q), a) do
            if a == b do
              {fresh, taken} = freshen(a, taken)
              {fresh, body, taken}
            else
              {[fresh], body, taken} = avoid([a], body, q, [b], taken)
              {fresh, body, taken}
            end
          else
            {a, body, taken}
          end

        float_one(
          {:let, a2, la, :reuse, p, {:let, b, lb, :reuse, q, body}},
          d + 1,
          taken
        )

      match?(body) ->
        {s, k, arms} = unpack(body)

        if mentions?(s, a) or mentions?(s, b) do
          {{:letp, a, b, lay, e, body}, taken}
        else
          {arms, taken} =
            shield(arms, e, [a, b], taken, fn ab -> {:letp, a, b, lay, e, ab} end)

          float_one({:match, s, k, arms}, d + 1, taken)
        end

      true ->
        {{:letp, a, b, lay, e, body}, taken}
    end
  end

  defp float_one({:match, s, k, arms}, d, taken) do
    {s, taken} = float_one(s, d + 1, taken)

    {arms, taken} =
      Enum.map_reduce(arms, taken, fn {:arm, c, bs, b}, taken ->
        {b, taken} = float_one(b, d + 1, taken)
        {{:arm, c, bs, b}, taken}
      end)

    case s do
      {:match, s2, k2, arms2} ->
        # The outer arms move under the scrutinee's binders. Rename
        # those binders where the outer arms mention them. The outer
        # arms keep their own names.
        {arms2, taken} =
          shield(arms2, arms, [], taken, fn ab -> {:match, ab, k, arms} end)

        float_one({:match, s2, k2, arms2}, d + 1, taken)

      _ ->
        {{:match, s, k, arms}, taken}
    end
  end

  defp float_one({:lam, n, lay, g, body}, d, taken) do
    {body, taken} = float_one(body, d + 1, taken)
    {{:lam, n, lay, g, body}, taken}
  end

  defp float_one({:appv, {:lam, n, lay, g, body}, arg}, d, taken),
    do: float_one({:let, n, lay, g, arg, body}, d + 1, taken)

  defp float_one({:su, t}, d, taken), do: hoist_one(t, d, taken, &{:su, &1})
  defp float_one({:slen, t}, d, taken), do: hoist_one(t, d, taken, &{:slen, &1})

  defp float_one({:pair, a, b}, d, taken),
    do: hoist_two(a, b, d, taken, fn a, b -> {:pair, a, b} end)

  defp float_one({:scat, a, b}, d, taken),
    do: hoist_two(a, b, d, taken, fn a, b -> {:scat, a, b} end)

  defp float_one({:seq, a, b}, d, taken),
    do: hoist_two(a, b, d, taken, fn a, b -> {:seq, a, b} end)

  defp float_one({:appv, f, a}, d, taken),
    do: hoist_two(f, a, d, taken, fn f, a -> {:appv, f, a} end)

  defp float_one({:call, name, args}, d, taken), do: hoist_args([:call, name], args, d, taken)
  defp float_one({:con, a, b, args}, d, taken), do: hoist_args([:con, a, b], args, d, taken)
  defp float_one({:wrd, k, op, args}, d, taken), do: hoist_args([:wrd, k, op], args, d, taken)
  defp float_one(t, _d, taken), do: {t, taken}

  defp hoist_one(t, d, taken, wrap) do
    case float_one(t, d + 1, taken) do
      {{:match, s, k, arms}, taken} ->
        {arms, taken} = shield(arms, [], [], taken, wrap)
        float_one({:match, s, k, arms}, d + 1, taken)

      {t, taken} ->
        {wrap.(t), taken}
    end
  end

  defp hoist_two(a, b, d, taken, wrap) do
    case float_one(a, d + 1, taken) do
      {{:match, s, k, arms}, taken} ->
        {arms, taken} = shield(arms, b, [], taken, fn ab -> wrap.(ab, b) end)
        float_one({:match, s, k, arms}, d + 1, taken)

      {a, taken} ->
        case float_one(b, d + 1, taken) do
          {{:match, s, k, arms}, taken} ->
            {arms, taken} = shield(arms, a, [], taken, fn ab -> wrap.(a, ab) end)
            float_one({:match, s, k, arms}, d + 1, taken)

          {b, taken} ->
            {wrap.(a, b), taken}
        end
    end
  end

  defp hoist_args(prefix, args, d, taken) do
    case hoist_list(args, [], d, taken) do
      {{:match, s, k, arms}, taken} ->
        # The call name adds no free variable. The arm list is already
        # renamed against the other arguments.
        arms =
          Enum.map(arms, fn {:arm, c, bs, ab} ->
            {:arm, c, bs, List.to_tuple(prefix ++ [ab])}
          end)

        float_one({:match, s, k, arms}, d + 1, taken)

      {args, taken} ->
        {List.to_tuple(prefix ++ [args]), taken}
    end
  end

  defp hoist_list([], acc, _d, taken), do: {Enum.reverse(acc), taken}

  defp hoist_list([h | t], acc, d, taken) do
    case float_one(h, d + 1, taken) do
      {{:match, s, k, arms}, taken} ->
        foreign = Enum.reverse(acc) ++ t

        {arms, taken} =
          shield(arms, foreign, [], taken, fn ab -> Enum.reverse(acc) ++ [ab | t] end)

        {{:match, s, k, arms}, taken}

      {h, taken} ->
        hoist_list(t, [h | acc], d, taken)
    end
  end

  # Place `foreign` under each arm. Rename an arm binder that occurs
  # free in `foreign`, or that is about to be shadowed by a binder in
  # `also`, and substitute that fresh name through the arm.
  defp shield(arms, foreign, also, taken, rebuild) do
    Enum.map_reduce(arms, taken, fn {:arm, c, bs, body}, taken ->
      {bs, body, taken} = avoid(bs, body, foreign, also, taken)
      {{:arm, c, bs, rebuild.(body)}, taken}
    end)
  end

  defp avoid(bs, body, foreign, also, taken) do
    conflicts = MapSet.union(free_set(foreign), MapSet.new(also))

    taken =
      taken
      |> MapSet.union(name_set(body))
      |> MapSet.union(name_set(foreign))
      |> MapSet.union(MapSet.new(bs))
      |> MapSet.union(MapSet.new(also))

    Enum.reduce(bs, {[], body, taken}, fn b, {acc, body, taken} ->
      if MapSet.member?(conflicts, b) do
        {fresh, taken} = freshen(b, taken)
        {acc ++ [fresh], rename_var(body, b, fresh), taken}
      else
        {acc ++ [b], body, taken}
      end
    end)
  end

  defp freshen(base, taken), do: freshen(base, 2, taken)

  defp freshen(base, n, taken) do
    cand = "#{base}_#{n}"

    if MapSet.member?(taken, cand) do
      freshen(base, n + 1, taken)
    else
      {cand, MapSet.put(taken, cand)}
    end
  end

  defp match?({:match, _, _, _}), do: true
  defp match?(_), do: false
  defp unpack({:match, s, k, arms}), do: {s, k, arms}

  defp subst({:var, x}, x, v, taken), do: {v, taken}
  defp subst({:var, y}, _x, _v, taken), do: {{:var, y}, taken}

  defp subst({:let, x, lay, g, val, body}, x, v, taken) do
    {val, taken} = subst(val, x, v, taken)
    {{:let, x, lay, g, val, body}, taken}
  end

  defp subst({:let, y, lay, g, val, body}, x, v, taken) do
    {val, taken} = subst(val, x, v, taken)
    {[y2], body, taken} = avoid([y], body, v, [], taken)
    {body, taken} = subst(body, x, v, taken)
    {{:let, y2, lay, g, val, body}, taken}
  end

  defp subst({:lam, x, lay, g, body}, x, _v, taken), do: {{:lam, x, lay, g, body}, taken}

  defp subst({:lam, y, lay, g, body}, x, v, taken) do
    {[y2], body, taken} = avoid([y], body, v, [], taken)
    {body, taken} = subst(body, x, v, taken)
    {{:lam, y2, lay, g, body}, taken}
  end

  defp subst({:letp, a, b, lay, e, body}, x, v, taken) when x in [a, b] do
    {e, taken} = subst(e, x, v, taken)
    {{:letp, a, b, lay, e, body}, taken}
  end

  defp subst({:letp, a, b, lay, e, body}, x, v, taken) do
    {e, taken} = subst(e, x, v, taken)
    {[a2, b2], body, taken} = avoid([a, b], body, v, [], taken)
    {body, taken} = subst(body, x, v, taken)
    {{:letp, a2, b2, lay, e, body}, taken}
  end

  defp subst({:match, s, k, arms}, x, v, taken) do
    {s, taken} = subst(s, x, v, taken)
    {arms, taken} = Enum.map_reduce(arms, taken, fn arm, taken -> subst(arm, x, v, taken) end)
    {{:match, s, k, arms}, taken}
  end

  defp subst({:arm, c, bs, b}, x, v, taken) do
    if x in bs do
      {{:arm, c, bs, b}, taken}
    else
      {bs, b, taken} = avoid(bs, b, v, [], taken)
      {b, taken} = subst(b, x, v, taken)
      {{:arm, c, bs, b}, taken}
    end
  end

  defp subst(t, x, v, taken) when is_tuple(t) do
    {els, taken} =
      t
      |> Tuple.to_list()
      |> Enum.map_reduce(taken, fn el, taken -> subst(el, x, v, taken) end)

    {List.to_tuple(els), taken}
  end

  defp subst(t, x, v, taken) when is_list(t) do
    Enum.map_reduce(t, taken, fn el, taken -> subst(el, x, v, taken) end)
  end

  defp subst(t, _x, _v, taken), do: {t, taken}

  defp rename_var({:var, x}, x, y), do: {:var, y}
  defp rename_var({:var, z}, _x, _y), do: {:var, z}

  defp rename_var({:let, x, lay, g, val, body}, x, y),
    do: {:let, x, lay, g, rename_var(val, x, y), body}

  defp rename_var({:let, z, lay, g, val, body}, x, y),
    do: {:let, z, lay, g, rename_var(val, x, y), rename_var(body, x, y)}

  defp rename_var({:lam, x, lay, g, body}, x, _y), do: {:lam, x, lay, g, body}
  defp rename_var({:lam, z, lay, g, body}, x, y), do: {:lam, z, lay, g, rename_var(body, x, y)}

  defp rename_var({:letp, a, b, lay, e, body}, x, y) when x in [a, b],
    do: {:letp, a, b, lay, rename_var(e, x, y), body}

  defp rename_var({:letp, a, b, lay, e, body}, x, y),
    do: {:letp, a, b, lay, rename_var(e, x, y), rename_var(body, x, y)}

  defp rename_var({:match, s, k, arms}, x, y) do
    {:match, rename_var(s, x, y), k, Enum.map(arms, &rename_var(&1, x, y))}
  end

  defp rename_var({:arm, c, bs, b}, x, y) do
    if x in bs, do: {:arm, c, bs, b}, else: {:arm, c, bs, rename_var(b, x, y)}
  end

  defp rename_var(t, x, y) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.map(&rename_var(&1, x, y)) |> List.to_tuple()
  end

  defp rename_var(t, x, y) when is_list(t), do: Enum.map(t, &rename_var(&1, x, y))
  defp rename_var(t, _x, _y), do: t

  defp free_set(t), do: free_set(t, MapSet.new())

  defp free_set({:var, n}, bound) do
    if MapSet.member?(bound, n), do: MapSet.new(), else: MapSet.new([n])
  end

  defp free_set({:let, x, _, _, val, body}, bound) do
    MapSet.union(free_set(val, bound), free_set(body, MapSet.put(bound, x)))
  end

  defp free_set({:lam, n, _, _, body}, bound), do: free_set(body, MapSet.put(bound, n))

  defp free_set({:letp, a, b, _lay, e, body}, bound) do
    MapSet.union(free_set(e, bound), free_set(body, bound |> MapSet.put(a) |> MapSet.put(b)))
  end

  defp free_set({:match, s, _, arms}, bound) do
    Enum.reduce(arms, free_set(s, bound), fn arm, acc ->
      MapSet.union(acc, free_set(arm, bound))
    end)
  end

  defp free_set({:arm, _, bs, body}, bound),
    do: free_set(body, MapSet.union(bound, MapSet.new(bs)))

  defp free_set(t, bound) when is_tuple(t) do
    t
    |> Tuple.to_list()
    |> Enum.reduce(MapSet.new(), fn el, acc -> MapSet.union(acc, free_set(el, bound)) end)
  end

  defp free_set(t, bound) when is_list(t) do
    Enum.reduce(t, MapSet.new(), fn el, acc -> MapSet.union(acc, free_set(el, bound)) end)
  end

  defp free_set(_t, _bound), do: MapSet.new()

  defp name_set({:var, n}), do: MapSet.new([n])

  defp name_set({:let, x, _, _, val, body}),
    do: MapSet.union(MapSet.new([x]), MapSet.union(name_set(val), name_set(body)))

  defp name_set({:lam, n, _, _, body}), do: MapSet.union(MapSet.new([n]), name_set(body))

  defp name_set({:letp, a, b, _lay, e, body}),
    do: MapSet.union(MapSet.new([a, b]), MapSet.union(name_set(e), name_set(body)))

  defp name_set({:match, s, _, arms}) do
    Enum.reduce(arms, name_set(s), fn arm, acc -> MapSet.union(acc, name_set(arm)) end)
  end

  defp name_set({:arm, _, bs, body}), do: MapSet.union(MapSet.new(bs), name_set(body))

  defp name_set(t) when is_tuple(t) do
    t
    |> Tuple.to_list()
    |> Enum.reduce(MapSet.new(), fn el, acc -> MapSet.union(acc, name_set(el)) end)
  end

  defp name_set(t) when is_list(t) do
    Enum.reduce(t, MapSet.new(), fn el, acc -> MapSet.union(acc, name_set(el)) end)
  end

  defp name_set(_t), do: MapSet.new()

  defp mentions?({:var, n}, n), do: true
  defp mentions?(t, n) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.any?(&mentions?(&1, n))
  defp mentions?(t, n) when is_list(t), do: Enum.any?(t, &mentions?(&1, n))
  defp mentions?(_, _), do: false

  # -- use counts ------------------------------------------------------------

  defp uses(t), do: uses(t, %{})
  defp uses(:ze, acc), do: acc
  defp uses({:nat, _}, acc), do: acc
  defp uses(:tt, acc), do: acc
  defp uses(:abort, acc), do: acc
  defp uses({:str, _}, acc), do: acc
  defp uses({:var, name}, acc), do: Map.update(acc, name, 1, &(&1 + 1))

  defp uses({:match, scrut, _, arms}, acc) do
    acc = uses(scrut, acc)

    arm_uses =
      Enum.map(arms, fn {:arm, _, binders, body} ->
        body |> uses(%{}) |> Map.drop(binders)
      end)

    merge_sum(acc, max_maps(arm_uses))
  end

  defp uses({:let, name, _, _, val, body}, acc) do
    acc = uses(val, acc)
    merge_sum(acc, body |> uses(%{}) |> Map.delete(name))
  end

  defp uses({:letp, a, b, _lay, e, body}, acc) do
    acc = uses(e, acc)
    merge_sum(acc, body |> uses(%{}) |> Map.drop([a, b]))
  end

  defp uses({:lam, name, _, _, body}, acc) do
    merge_sum(acc, body |> uses(%{}) |> Map.delete(name))
  end

  defp uses(t, acc) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.reduce(acc, &uses/2)
  end

  defp uses(t, acc) when is_list(t), do: Enum.reduce(t, acc, &uses/2)
  defp uses(_, acc), do: acc

  defp max_maps([]), do: %{}

  defp max_maps(maps) do
    Enum.reduce(maps, %{}, fn m, acc ->
      Map.merge(acc, m, fn _k, a, b -> max(a, b) end)
    end)
  end

  defp merge_sum(a, b), do: Map.merge(a, b, fn _k, x, y -> x + y end)

  # -- emit terms ------------------------------------------------------------

  defp emit_block(st, term, expected) do
    {stmts, expr, st} = emit_stmts(st, term, expected)
    text = Enum.join(stmts ++ [expr], "\n")
    {text, st}
  end

  defp emit_stmts(st, {:let, name, :erased, _, _, body}, expected) do
    if mentions?(body, name), do: bend!("erased #{name} used in #{st.fun}")
    emit_stmts(st, body, expected)
  end

  defp emit_stmts(st, {:let, name, lay, grade, val, body}, expected) do
    if match?(val), do: bend!("unsupported match position in #{st.fun}")
    val_expected = if lay in [:opaque, nil], do: nil, else: lay
    {vstmts, vexpr, st} = emit_stmts(st, val, val_expected)
    lay = refine_lay(st.env, val_expected, result_lay(st, val, %{}))

    if lay not in [:opaque, nil] and not complete_lay?(st.env, lay),
      do: bend!("unsupported opaque in #{st.fun}")

    if lay not in [:opaque, nil], do: check_lay_kinds!(st.env, lay, st.fun)
    {mark, st} = plus_mark(st, name, grade, lay, body)
    {b, st} = bind_name(st, name)
    ann = if lay in [:opaque, nil], do: " ", else: ": #{ty(st.env, lay)} "
    line = "#{mark}#{b}#{ann}= #{vexpr}"

    st =
      st
      |> put_local(name, b, lay, grade)
      |> Map.put(:legal, MapSet.delete(st.legal, name))

    {sstmts, sexpr, st} = emit_stmts(st, body, expected)
    {vstmts ++ [line | sstmts], sexpr, st}
  end

  defp emit_stmts(st, {:letp, a, b, letp_lay, e, body}, expected) do
    if match?(e), do: bend!("unsupported match position in #{st.fun}")

    case e do
      {:var, v} ->
        if legal?(st, v) do
          lay = refine_lay(st.env, local_lay(st, v), letp_lay)
          grade = local_grade(st, v)
          {la, lb} = pair_lays(lay)
          {am, st} = plus_mark(st, a, grade, la, body)
          {bm, st} = plus_mark(st, b, grade, lb, body)
          {ba, st} = bind_name(st, a)
          {bb, st} = bind_name(st, b)
          line = "(#{am}#{ba}, #{bm}#{bb}) = #{local_bend(st, v)}"
          pos = Map.get(st.var_pos, v, st.matched_after)

          legal =
            st.legal
            |> MapSet.delete(v)
            |> MapSet.delete(a)
            |> MapSet.delete(b)

          st =
            st
            |> put_local(a, ba, la, grade)
            |> put_local(b, bb, lb, grade)
            |> Map.put(:legal, legal)
            |> Map.put(:matched_after, max(st.matched_after, pos))

          {sstmts, sexpr, st} = emit_stmts(st, body, expected)
          {[line | sstmts], sexpr, st}
        else
          lift_letp(st, a, b, letp_lay, e, body, expected)
        end

      _ ->
        lift_letp(st, a, b, letp_lay, e, body, expected)
    end
  end

  defp emit_stmts(st, {:match, _, _, _} = m, expected) do
    {expr, st} = emit_match(st, m, expected)
    {[], expr, st}
  end

  defp emit_stmts(st, term, expected) do
    {expr, st} = emit_expr(st, term, expected)
    {[], expr, st}
  end

  defp plus_mark(st, name, grade, lay, body) do
    n = Map.get(uses(body), name, 0)

    cond do
      n <= 1 ->
        {"", st}

      grade in [:linear, :affine] ->
        bend!("#{grade} #{name} used more than once in #{st.fun}")

      lay_kind(st.env, lay) != :data ->
        bend!("#{non_data_label(lay)} #{name} used more than once in #{st.fun}")

      true ->
        {"+", st}
    end
  end

  defp emit_expr(st, {:match, _, _, _} = m, expected), do: emit_match(st, m, expected)

  defp emit_expr(st, {:targ, lay}, _expected), do: {ty(st.env, lay), st}

  defp emit_expr(st, :ze, _expected), do: nat_lit!(st, 0)
  defp emit_expr(st, {:nat, n}, _expected) when is_integer(n) and n >= 0, do: nat_lit!(st, n)
  defp emit_expr(st, :tt, _expected), do: {"Unit{}", st}
  defp emit_expr(st, :abort, _expected), do: bend!("unsupported empty in #{st.fun}")

  defp emit_expr(st, {:su, t}, _expected) do
    case nat_lit(t) do
      {:ok, n} ->
        nat_lit!(st, n + 1)

      :error ->
        {inner, st} = emit_expr(st, t, :nat)
        {"Nat.add(1n, #{atom(inner)})", st}
    end
  end

  defp emit_expr(st, {:var, name}, _expected) do
    case Map.fetch(st.locals, name) do
      {:ok, %{bend: b}} -> {b, st}
      :error -> bend!("unsupported #{name} in #{st.fun}")
    end
  end

  defp emit_expr(st, {:call, name, args}, _expected) do
    target =
      cond do
        name == st.fun -> st.self
        true -> Map.get(st.env.fun_of, name) || bend!("unsupported #{name} in #{st.fun}")
      end

    arg_exps = call_arg_expecteds(st, name, args)
    {as, st} = emit_args(st, args, arg_exps)
    st = if name == st.fun, do: %{st | calls_self: true}, else: st
    {"#{target}(#{Enum.join(as, ", ")})", st}
  end

  defp emit_expr(st, {:con, "Atom", name, []}, _expected) do
    c = Map.get(st.env.ctors, {"Atom", name}) || bend!("unsupported atom in #{st.fun}")
    {"#{c}{}", st}
  end

  defp emit_expr(st, {:con, dname, cname, args}, expected) do
    c = Map.get(st.env.ctors, {dname, cname}) || bend!("unsupported #{cname} in #{st.fun}")
    arg_exps = con_arg_expecteds(st, dname, cname, args, expected)
    {as, st} = emit_args(st, args, arg_exps)
    {"#{c}{#{Enum.join(as, ", ")}}", st}
  end

  defp emit_expr(st, {:pair, a, b}, expected) do
    {ea_exp, eb_exp} =
      case expected do
        {:pair, x, y} -> {x, y}
        _ -> {nil, nil}
      end

    {ea, st} = emit_expr(st, a, ea_exp)
    {eb, st} = emit_expr(st, b, eb_exp)
    {"(#{ea}, #{eb})", st}
  end

  defp emit_expr(st, {:str, bin}, _expected) when is_binary(bin), do: {bend_string(bin), st}

  defp emit_expr(st, {:scat, a, b}, _expected) do
    {ea, st} = emit_expr(st, a, :string)
    {eb, st} = emit_expr(st, b, :string)
    {"String.append(#{atom(ea)}, #{atom(eb)})", st}
  end

  defp emit_expr(st, {:slen, a}, _expected) do
    {ea, st} = emit_expr(st, a, :string)
    {"String.length(#{atom(ea)})", st}
  end

  defp emit_expr(st, {:seq, a, b}, _expected) do
    {ea, st} = emit_expr(st, a, :string)
    {eb, st} = emit_expr(st, b, :string)
    {"String.eq(#{atom(ea)}, #{atom(eb)})", st}
  end

  defp emit_expr(st, {:wrd, k, op, args}, expected) do
    emit_wrd(st, k, op, args, expected)
  end

  defp emit_expr(st, {:lam, n, lay, g, body}, expected) do
    emit_lambda(st, n, lay, g, body, expected)
  end

  defp emit_expr(st, {:appv, f, a}, expected) do
    f_lay = result_lay(st, f, %{})

    a_exp =
      case f_lay do
        {:fn, dom, _} -> dom
        _ -> nil
      end

    f_exp =
      if expected != nil do
        a_lay = refine_lay(st.env, a_exp, result_lay(st, a, %{}))
        {:fn, a_lay, expected}
      else
        nil
      end

    {ef, st} = emit_expr(st, f, f_exp)
    {ea, st} = emit_expr(st, a, a_exp)
    {"#{atom(ef)}(#{ea})", st}
  end

  defp emit_expr(st, {:f32, _, _}, _expected), do: bend!("unsupported F32 in #{st.fun}")
  defp emit_expr(st, other, _expected), do: bend!("unsupported #{term_name(other)} in #{st.fun}")

  # Bend 2.0.41 accepts `0n` through `4294967295n`. A larger closed
  # numeral is refused here, including `suc` of a literal that lands
  # past that ceiling. It is not rewritten as `Nat.add`.
  defp nat_lit!(st, n) when is_integer(n) and n >= 0 and n <= @nat_lit_max, do: {"#{n}n", st}

  defp nat_lit!(st, n) when is_integer(n) and n > @nat_lit_max,
    do: bend!("nat literal above #{@nat_lit_max} in #{st.fun}")

  defp term_name(t) when is_tuple(t) and tuple_size(t) > 0, do: t |> elem(0) |> to_string()
  defp term_name(t), do: inspect(t)

  defp emit_args(st, args, expecteds) do
    args
    |> Enum.with_index()
    |> Enum.map_reduce(st, fn {a, i}, st ->
      emit_expr(st, a, Enum.at(expecteds, i))
    end)
  end

  defp call_arg_expecteds(st, name, args) do
    params =
      if name == st.fun,
        do: st.self_params,
        else: Map.get(st.env.fun_params, name, [])

    slots =
      if name == st.fun,
        do: st.self_tparams,
        else: Map.get(st.env.fun_tparams, name, [])

    subst =
      Enum.reduce(slots, %{}, fn {idx, tp}, acc ->
        case Enum.at(args, idx) do
          {:targ, lay} -> Map.put(acc, tp, lay)
          _ -> acc
        end
      end)

    Enum.map(params, fn p ->
      if type_param?(p), do: nil, else: subst_lay(IR.param_lay(p), subst)
    end)
  end

  defp con_arg_expecteds(st, dname, cname, args, expected) do
    con_lay = refine_lay(st.env, expected, con_result_lay(st, dname, cname, args, %{}))

    con_args =
      case con_lay do
        {:data, ^dname, targs} when is_list(targs) -> targs
        _ -> []
      end

    if con_args != [] or Map.get(st.env.tparams, dname, []) == [] do
      data_field_lays(st.env, dname, con_args, cname)
      |> Enum.map(fn {flay, _grade} -> flay end)
    else
      List.duplicate(nil, length(args))
    end
  end

  # `order` is the permutation from original parameter positions to the
  # recursive signature. A self-call still passes arguments in the
  # original order, so the recursive def receives them rearranged.
  defp rewrite_self({:call, name, args}, name, order) do
    args = Enum.map(args, &rewrite_self(&1, name, order))
    {:call, name, Enum.map(order, &Enum.at(args, &1))}
  end

  defp rewrite_self({:lam, x, lay, g, body}, name, order),
    do: {:lam, x, lay, g, rewrite_self(body, name, order)}

  defp rewrite_self({:let, x, lay, g, val, body}, name, order) do
    {:let, x, lay, g, rewrite_self(val, name, order), rewrite_self(body, name, order)}
  end

  defp rewrite_self({:letp, a, b, lay, e, body}, name, order) do
    {:letp, a, b, lay, rewrite_self(e, name, order), rewrite_self(body, name, order)}
  end

  defp rewrite_self({:match, s, k, arms}, name, order) do
    {:match, rewrite_self(s, name, order), k,
     Enum.map(arms, fn {:arm, c, bs, b} ->
       {:arm, c, bs, rewrite_self(b, name, order)}
     end)}
  end

  defp rewrite_self(t, name, order) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.map(&rewrite_self(&1, name, order)) |> List.to_tuple()
  end

  defp rewrite_self(t, name, order) when is_list(t),
    do: Enum.map(t, &rewrite_self(&1, name, order))

  defp rewrite_self(t, _name, _order), do: t

  defp emit_match(st, {:match, scrut, kind, arms}, expected) do
    case scrut do
      {:var, name} ->
        if legal?(st, name) do
          emit_match_var(st, name, kind, arms, expected)
        else
          lift_match(st, scrut, kind, arms, expected)
        end

      _ ->
        lift_match(st, scrut, kind, arms, expected)
    end
  end

  defp legal?(st, name) do
    if MapSet.member?(st.legal, name) do
      if MapSet.member?(st.direct_params, name) do
        Map.fetch!(st.var_pos, name) > st.matched_after
      else
        Map.get(st.var_pos, name, 0) >= st.matched_after
      end
    else
      false
    end
  end

  defp emit_match_var(st, name, kind, arms, expected) do
    b = local_bend(st, name)
    grade = local_grade(st, name)
    scrut_lay = best_match_lay(st.env, local_lay(st, name), kind)
    pos = Map.get(st.var_pos, name, st.matched_after)
    lines = ["match #{b}:"]

    {alines, st} =
      Enum.map_reduce(arms_of(scrut_lay, arms), st, fn arm, st ->
        {line, st} = emit_arm(st, scrut_lay, arm, grade, name, pos, expected)
        {line, st}
      end)

    {Enum.join(lines ++ alines, "\n"), st}
  end

  defp arms_of(:nat, arms) do
    z = find_arm(arms, "zero") || bend!("unsupported nat match")
    s = find_arm(arms, "suc") || bend!("unsupported nat match")
    [z, s]
  end

  defp arms_of(:wbool, arms) do
    t = find_arm(arms, "wtrue") || bend!("unsupported bool match")
    f = find_arm(arms, "wfalse") || bend!("unsupported bool match")
    [t, f]
  end

  defp arms_of({:opt, _}, arms) do
    s = find_arm(arms, "wsome") || bend!("unsupported option match")
    n = find_arm(arms, "wnone") || bend!("unsupported option match")
    [s, n]
  end

  defp arms_of(_, arms), do: arms

  defp find_arm(arms, name), do: Enum.find(arms, &match?({:arm, ^name, _, _}, &1))

  defp emit_arm(
         st,
         kind,
         {:arm, cname, binders, body},
         scrut_grade,
         scrut_name,
         scrut_pos,
         expected
       ) do
    # Pattern binders and lets inside the arm end with the arm. The next
    # arm still resolves names bound outside the match.
    locals = st.locals
    parent_legal = st.legal
    parent_direct = st.direct_params
    parent_pos = st.var_pos
    parent_after = st.matched_after

    {pat, st} = pattern(st, kind, cname, binders, body, scrut_grade)

    if indexed_conflict?(st, kind, body) do
      bend!("unsupported indexed match in #{st.fun}")
    end

    legal =
      binders
      |> Enum.reduce(MapSet.delete(parent_legal, scrut_name), &MapSet.put(&2, &1))

    direct = Enum.reduce(binders, parent_direct, &MapSet.delete(&2, &1))
    var_pos = Enum.reduce(binders, parent_pos, &Map.put(&2, &1, scrut_pos))
    next_after = max(parent_after, scrut_pos)

    arm_st = %{
      st
      | legal: legal,
        direct_params: direct,
        var_pos: var_pos,
        matched_after: next_after
    }

    {text, st} = emit_block(arm_st, body, expected)

    restored = %{
      st
      | legal: parent_legal,
        direct_params: parent_direct,
        var_pos: parent_pos,
        matched_after: parent_after,
        locals: locals
    }

    {"  case #{pat}:\n" <> indent(text, 2), restored}
  end

  defp indexed_conflict?(st, {:data, dname}, body),
    do: indexed_conflict_data?(st, dname, body)

  defp indexed_conflict?(st, {:data, dname, _}, body),
    do: indexed_conflict_data?(st, dname, body)

  defp indexed_conflict?(_st, _kind, _body), do: false

  defp indexed_conflict_data?(st, dname, body) do
    if MapSet.member?(st.env.indexed, dname) do
      got = result_lay(st, body, %{})
      branch_conflict?(st.env, got, st.ret)
    else
      false
    end
  end

  defp branch_conflict?(_env, _, nil), do: false
  defp branch_conflict?(_env, :opaque, _), do: false
  defp branch_conflict?(_env, _, :opaque), do: false
  defp branch_conflict?(_env, a, a), do: false

  defp branch_conflict?(_env, {:tparam, x}, {:tparam, y}) when x != y, do: true

  defp branch_conflict?(env, {:data, n, a1}, {:data, n, a2})
       when is_list(a1) and is_list(a2) do
    t1 = data_type_args(env, n, a1)
    t2 = data_type_args(env, n, a2)
    Enum.zip(t1, t2) |> Enum.any?(fn {x, y} -> branch_conflict?(env, x, y) end)
  end

  defp branch_conflict?(env, {:pair, a1, b1}, {:pair, a2, b2}),
    do: branch_conflict?(env, a1, a2) or branch_conflict?(env, b1, b2)

  defp branch_conflict?(env, {:opt, a}, {:opt, b}), do: branch_conflict?(env, a, b)

  defp branch_conflict?(env, {:fn, a1, b1}, {:fn, a2, b2}),
    do: branch_conflict?(env, a1, a2) or branch_conflict?(env, b1, b2)

  defp branch_conflict?(_env, a, b) do
    (ground_lay?(a) and ground_lay?(b) and a != b) or
      (ground_lay?(a) and shaped_lay?(b)) or
      (shaped_lay?(a) and ground_lay?(b)) or
      shape_clash?(a, b)
  end

  defp ground_lay?(t), do: t in [:nat, :unit, :u32, :wbool, :string]

  defp shaped_lay?({:tparam, _}), do: true
  defp shaped_lay?({:data, _}), do: true
  defp shaped_lay?({:data, _, _}), do: true
  defp shaped_lay?({:pair, _, _}), do: true
  defp shaped_lay?({:opt, _}), do: true
  defp shaped_lay?({:fn, _, _}), do: true
  defp shaped_lay?(_), do: false

  defp shape_clash?({:data, n}, {:data, m}) when n != m, do: true
  defp shape_clash?({:data, n, _}, {:data, m}) when n != m, do: true
  defp shape_clash?({:data, n}, {:data, m, _}) when n != m, do: true
  defp shape_clash?({:data, n, _}, {:data, m, _}) when n != m, do: true
  defp shape_clash?({:data, _}, {:data, _}), do: false
  defp shape_clash?({:data, _, _}, {:data, _}), do: false
  defp shape_clash?({:data, _}, {:data, _, _}), do: false
  defp shape_clash?({:data, _, _}, {:data, _, _}), do: false
  defp shape_clash?(a, b), do: shape_tag(a) != shape_tag(b)

  defp shape_tag({:tparam, _}), do: :tparam
  defp shape_tag({:data, _}), do: :data
  defp shape_tag({:data, _, _}), do: :data
  defp shape_tag({:pair, _, _}), do: :pair
  defp shape_tag({:opt, _}), do: :opt
  defp shape_tag({:fn, _, _}), do: :fn
  defp shape_tag(other), do: other

  defp pattern(st, :nat, "zero", _, _, _), do: {"0n", st}

  defp pattern(st, :nat, "suc", [binder], body, grade) do
    n = Map.get(uses(body), binder, 0)

    if n > 1 and grade in [:linear, :affine] do
      bend!("#{grade} #{binder} used more than once in #{st.fun}")
    end

    {b, st} = bind_name(st, binder)
    mark = if n > 1, do: "1n++#{b}", else: "1n+#{b}"
    g = if n > 1, do: :reuse, else: grade
    st = put_local(st, binder, b, :nat, g)
    {mark, st}
  end

  defp pattern(st, :wbool, "wtrue", _, _, _), do: {"True{}", st}
  defp pattern(st, :wbool, "wfalse", _, _, _), do: {"False{}", st}
  defp pattern(st, :unit, _, _, _, _), do: {"Unit{}", st}

  defp pattern(st, {:opt, _pay}, "wnone", _, _, _), do: {"None{}", st}

  defp pattern(st, {:opt, pay}, "wsome", binders, body, grade) do
    pattern_fields(st, "Some", binders, body, grade, [%{lay: pay, grade: :reuse}])
  end

  defp pattern(st, :atom, cname, _, _, _) do
    c = Map.get(st.env.ctors, {"Atom", cname}) || bend!("unsupported atom in #{st.fun}")
    {"#{c}{}", st}
  end

  defp pattern(st, {:data, dname}, cname, binders, body, grade) do
    pattern_data(st, dname, [], cname, binders, body, grade)
  end

  defp pattern(st, {:data, dname, args}, cname, binders, body, grade) do
    pattern_data(st, dname, args, cname, binders, body, grade)
  end

  defp pattern(_st, kind, _, _, _, _), do: bend!("unsupported match #{inspect(kind)}")

  defp pattern_data(st, dname, scrut_args, cname, binders, body, grade) do
    c = Map.get(st.env.ctors, {dname, cname}) || bend!("unsupported #{cname} in #{st.fun}")

    lays =
      data_field_lays(st.env, dname, scrut_args, cname)
      |> Enum.map(fn {lay, g} -> %{lay: lay, grade: g} end)

    pattern_fields(st, c, binders, body, grade, lays)
  end

  defp pattern_fields(st, cname, binders, body, scrut_grade, field_info) do
    {bits, st} =
      Enum.map_reduce(Enum.with_index(binders), st, fn {binder, i}, st ->
        info = Enum.at(field_info, i)
        lay = field_lay(info)
        fgrade = field_grade(info, scrut_grade)
        n = Map.get(uses(body), binder, 0)

        cond do
          n > 1 and fgrade in [:linear, :affine] ->
            bend!("#{fgrade} #{binder} used more than once in #{st.fun}")

          n > 1 and lay_kind(st.env, lay) != :data ->
            bend!("#{non_data_label(lay)} #{binder} used more than once in #{st.fun}")

          true ->
            {b, st} = bind_name(st, binder)
            mark = if n > 1, do: "+", else: ""
            st = put_local(st, binder, b, lay, fgrade)
            {"#{mark}#{b}", st}
        end
      end)

    {"#{cname}{#{Enum.join(bits, ", ")}}", st}
  end

  defp field_lay(%{ast: ast, lay: nil}), do: ast_lay(%{data: %{}}, ast, MapSet.new())
  defp field_lay(%{lay: lay}) when lay != nil, do: lay
  defp field_lay(lay), do: lay

  defp field_grade(%{grade: g}, scrut) when g in [:linear, :affine, :reuse] do
    tighter(g, scrut)
  end

  defp field_grade(_, scrut), do: scrut

  defp tighter(:linear, _), do: :linear
  defp tighter(_, :linear), do: :linear
  defp tighter(:affine, _), do: :affine
  defp tighter(_, :affine), do: :affine
  defp tighter(_, _), do: :reuse

  defp lift_match(st, scrut, kind, arms, expected) do
    frees = arm_frees(arms) |> Enum.reject(&(&1 == scrut_var(scrut)))
    bound = Enum.flat_map(arms, fn {:arm, _, bs, _} -> bs end)
    src = fresh_binder(frees ++ bound, "s")
    scrut_lay = scrut_param_lay(st, scrut, kind)

    params = [
      {src, scrut_lay, scrut_grade(st, scrut)} | free_params(st, frees)
    ]

    body = {:match, {:var, src}, kind, arms}
    call_args = [scrut | Enum.map(frees, &{:var, &1})]
    call_exps = [scrut_lay | Enum.map(frees, &local_lay(st, &1))]
    ret = expected || fun_ret(st)
    emit_lifted(st, params, body, call_args, call_exps, ret)
  end

  # Bend rejects `(x, y) = f(p)` inline. A helper whose parameter is the
  # pair is accepted, and the open is then on that parameter.
  defp lift_letp(st, a, b, letp_lay, e, body, expected) do
    lay = pair_param_lay(st, e, letp_lay)
    {la, lb} = pair_lays(lay)
    frees = body |> uses() |> Map.drop([a, b]) |> Map.keys()
    src = fresh_binder(frees ++ [a, b], "s")
    params = [{src, lay, scrut_grade(st, e)} | free_params(st, frees)]
    helper_body = {:letp, a, b, lay, {:var, src}, body}
    call_args = [e | Enum.map(frees, &{:var, &1})]
    call_exps = [lay | Enum.map(frees, &local_lay(st, &1))]
    ret = refine_lay(st.env, expected, result_lay(st, body, %{a => la, b => lb}))
    ret = if ret in [:opaque, nil], do: fun_ret(st), else: ret
    {expr, st} = emit_lifted(st, params, helper_body, call_args, call_exps, ret)
    {[], expr, st}
  end

  defp pair_param_lay(st, e, letp_lay) do
    case refine_lay(st.env, letp_lay, result_lay(st, e, %{})) do
      {:pair, _, _} = lay -> lay
      _ -> bend!("unsupported pair in #{st.fun}")
    end
  end

  defp emit_lifted(st, params, body, call_args, call_exps, ret) do
    {hname, st} = fresh_helper(st)
    used_tps = helper_tparams(st, params, ret, body)
    tp_params = Enum.map(used_tps, fn {tp, _k} -> {tp, :type, :erased} end)
    tp_args = Enum.map(used_tps, fn {tp, _k} -> {:targ, {:tparam, tp}} end)
    all_params = tp_params ++ params
    all_exps = List.duplicate(nil, length(tp_args)) ++ call_exps
    {as, st} = emit_args(st, tp_args ++ call_args, all_exps)

    # Emit the helper under the surrounding function's name so a refusal
    # names the run, and with self-calls still aimed at this function.
    env = %{
      st.env
      | fun_of: Map.put(st.env.fun_of, hname, hname),
        tparam_kinds: Map.new(used_tps),
        tparam_names: %{}
    }

    {src, words, calls, used} =
      emit_one(
        env,
        %{name: st.fun, export: true, params: all_params, ret: ret, body: body},
        hname,
        all_params,
        float_term(body, Enum.map(all_params, &IR.param_name/1)),
        st.self,
        st.self_params,
        st.words
      )

    if calls, do: bend!("recursion in #{st.fun} is not structural")

    st = %{st | helpers: [src | st.helpers], words: words, env: %{st.env | used: used}}
    {"#{hname}(#{Enum.join(as, ", ")})", st}
  end

  defp helper_tparams(st, params, ret, body) do
    if st.tparams_in_scope == [] do
      []
    else
      refs =
        MapSet.new()
        |> collect_tparam_refs(params)
        |> collect_tparam_refs(ret)
        |> collect_tparam_refs(body)

      Enum.filter(st.tparams_in_scope, fn {tp, _k} -> MapSet.member?(refs, tp) end)
    end
  end

  defp collect_tparam_refs(acc, {:tparam, x}), do: MapSet.put(acc, x)

  defp collect_tparam_refs(acc, t) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.reduce(acc, &collect_tparam_refs(&2, &1))

  defp collect_tparam_refs(acc, t) when is_list(t),
    do: Enum.reduce(t, acc, &collect_tparam_refs(&2, &1))

  defp collect_tparam_refs(acc, _), do: acc

  defp fun_ret(st) do
    # `emit_one` stores the enclosing result on the state. A lifted
    # match or pair open is the whole remaining expression.
    Map.get(st, :ret) || bend!("unsupported match position in #{st.fun}")
  end

  defp scrut_var({:var, n}), do: n
  defp scrut_var(_), do: nil

  # A variable keeps the layout it was bound at. A computed scrutinee
  # takes the match kind, which is the layout the elaborator recorded.
  defp scrut_param_lay(st, scrut, kind) do
    lay =
      case scrut do
        {:var, n} -> local_lay(st, n)
        term -> result_lay(st, term, %{})
      end

    refine_lay(st.env, lay, kind_lay(kind))
  end

  defp kind_lay(:nat), do: :nat
  defp kind_lay(:wbool), do: :wbool
  defp kind_lay(:u32), do: :u32
  defp kind_lay(:unit), do: :unit
  defp kind_lay(:atom), do: {:data, "Atom"}
  defp kind_lay({:opt, p}), do: {:opt, p}
  defp kind_lay({:data, n}), do: {:data, n}
  defp kind_lay({:data, n, args}) when is_list(args), do: {:data, n, args}
  defp kind_lay({:pair, a, b}), do: {:pair, a, b}
  defp kind_lay(other), do: bend!("unsupported match #{inspect(other)}")

  # A variable uses the grade it was bound at. A computed scrutinee is
  # affine, the grade Muro.IR.Check gives that scrutinee.
  defp scrut_grade(st, {:var, n}), do: local_grade(st, n)
  defp scrut_grade(_st, _), do: :affine

  defp free_params(st, frees), do: Enum.map(frees, &free_param(st, &1))

  defp free_param(st, name), do: {name, local_lay(st, name), local_grade(st, name)}

  defp arm_frees(arms) do
    Enum.flat_map(arms, fn {:arm, _, binders, body} ->
      body |> uses() |> Map.drop(binders) |> Map.keys()
    end)
    |> Enum.uniq()
  end

  defp fresh_binder(taken, base) do
    if base in taken, do: fresh_binder(taken, base <> "_"), else: base
  end

  defp fresh_helper(st) do
    n = st.n + 1
    base = "muro__#{Map.fetch!(st.env.fun_of, st.fun)}_m#{n}"
    {name, used} = claim(base, st.env.used)
    {name, %{st | n: n, env: %{st.env | used: used}}}
  end

  defp emit_lambda(st, n, lay, g, body, expected) do
    # A lambda parameter is not a legal scrutinee. The helper is a def,
    # so it can match that parameter. The lambda calls the helper once.
    frees = body |> uses() |> Map.delete(n) |> Map.keys()
    {hname, st} = fresh_helper(st)
    live_params = [{n, lay, g} | Enum.map(frees, &free_param(st, &1))]

    exp_cod =
      case expected do
        {:fn, _, cod} -> cod
        _ -> nil
      end

    ret = refine_lay(st.env, exp_cod, result_lay(st, body, %{n => lay}))

    cond do
      ret in [:opaque, nil] ->
        bend!("unsupported closure in #{st.fun}")

      not complete_lay?(st.env, ret) ->
        bend!("unsupported opaque in #{st.fun}")

      true ->
        :ok
    end

    check_lay_kinds!(st.env, ret, st.fun)
    used_tps = helper_tparams(st, live_params, ret, body)
    tp_params = Enum.map(used_tps, fn {tp, _k} -> {tp, :type, :erased} end)
    params = tp_params ++ live_params

    env = %{
      st.env
      | fun_of: Map.put(st.env.fun_of, hname, hname),
        tparam_kinds: Map.new(used_tps),
        tparam_names: %{}
    }

    dummy = %{name: st.fun, export: false, params: params, ret: ret, body: body}

    {src, words, calls, used} =
      emit_one(
        env,
        dummy,
        hname,
        params,
        float_term(body, Enum.map(params, &IR.param_name/1)),
        st.self,
        st.self_params,
        st.words
      )

    if calls, do: bend!("recursion in #{st.fun} is not structural")

    st = %{
      st
      | helpers: [src | st.helpers],
        words: words,
        env: %{st.env | used: used}
    }

    {ba, st} = bind_name(st, n)
    tp_call_args = Enum.map(used_tps, fn {tp, _k} -> Map.fetch!(st.env.tparam_names, tp) end)
    live_call_args = [ba | Enum.map(frees, &local_bend(st, &1))]
    call_args = Enum.join(tp_call_args ++ live_call_args, ", ")
    {"(#{ba}: #{ty(st.env, lay)}) => #{hname}(#{call_args})", st}
  end

  # -- words -----------------------------------------------------------------

  defp emit_wrd(st, _k, {:lit, :u32, n}, [], _expected) when is_integer(n), do: {u32_lit(n), st}

  defp emit_wrd(st, _k, {:lit, k, _n}, _, _expected),
    do: bend!("unsupported #{word_name(k)} in #{st.fun}")

  defp emit_wrd(st, :u32, {:of, :u32}, [t], _expected) do
    case nat_lit(t) do
      {:ok, n} ->
        {u32_lit(Muro.Word.of(:u32, n)), st}

      :error ->
        {e, st} = emit_expr(st, t, :nat)
        {"U32.from_nat(#{atom(e)})", st}
    end
  end

  defp emit_wrd(st, :u32, :ton, [t], _expected) do
    {e, st} = emit_expr(st, t, :u32)
    {"U32.to_nat(#{atom(e)})", st}
  end

  defp emit_wrd(st, :u32, {:cast, :u32}, [t], _expected), do: emit_expr(st, t, :u32)

  defp emit_wrd(st, _, true, [], _expected), do: {"True{}", st}
  defp emit_wrd(st, _, false, [], _expected), do: {"False{}", st}
  defp emit_wrd(st, _, :none, [], _expected), do: {"None{}", st}

  defp emit_wrd(st, _, :some, [t], expected) do
    exp_pay =
      case expected do
        {:opt, p} -> p
        _ -> nil
      end

    {e, st} = emit_expr(st, t, exp_pay)
    {"Some{#{e}}", st}
  end

  defp emit_wrd(st, :wbool, op, args, _expected) when op in [:and, :or, :xor, :not] do
    {as, st} = emit_args(st, args, List.duplicate(:wbool, length(args)))

    text =
      case op do
        :not -> "Bool.not(#{hd(as)})"
        :and -> "Bool.and(#{Enum.at(as, 0)}, #{Enum.at(as, 1)})"
        :or -> "Bool.or(#{Enum.at(as, 0)}, #{Enum.at(as, 1)})"
        :xor -> "Bool.xor(#{Enum.at(as, 0)}, #{Enum.at(as, 1)})"
      end

    {text, st}
  end

  defp emit_wrd(st, :u32, op, [a, b], _expected) when op in [:add, :sub, :mul] do
    {ea, st} = emit_expr(st, a, :u32)
    {eb, st} = emit_expr(st, b, :u32)
    sym = %{add: "+", sub: "-", mul: "*"}[op]
    {"(#{ea} #{sym} #{eb} : U32)", st}
  end

  defp emit_wrd(st, :u32, op, [a, b], _expected) when op in [:and, :or, :xor] do
    {ea, st} = emit_expr(st, a, :u32)
    {eb, st} = emit_expr(st, b, :u32)
    {"U32.#{op}(#{atom(ea)}, #{atom(eb)})", st}
  end

  defp emit_wrd(st, :u32, :not, [a], _expected) do
    {ea, st} = emit_expr(st, a, :u32)
    {"U32.not(#{atom(ea)})", st}
  end

  defp emit_wrd(st, :u32, op, [a, b], _expected) when op in [:eq, :lt, :le] do
    {ea, st} = emit_expr(st, a, :u32)
    {eb, st} = emit_expr(st, b, :u32)
    meth = %{eq: "is_eq", lt: "is_lt", le: "is_le"}[op]
    {"U32.#{meth}(#{atom(ea)}, #{atom(eb)})", st}
  end

  defp emit_wrd(st, :u32, op, [a, n], _expected) when op in [:shl, :shr] do
    {ea, st} = emit_expr(st, a, :u32)
    {en, st} = emit_expr(st, n, :nat)
    meth = if op == :shl, do: "shln", else: "shrn"
    {"U32.#{meth}(#{atom(ea)}, #{atom(en)})", st}
  end

  defp emit_wrd(st, :u32, op, [a, b], _expected) when op in [:cadd, :csub, :cmul, :div, :rem] do
    {ea, st} = emit_expr(st, a, :u32)
    {eb, st} = emit_expr(st, b, :u32)
    st = %{st | words: MapSet.put(st.words, op)}
    {"muro__#{op}(#{atom(ea)}, #{atom(eb)})", st}
  end

  defp emit_wrd(st, k, _op, _args, _expected),
    do: bend!("unsupported #{word_name_k(k)} in #{st.fun}")

  defp word_name_k(k) when is_atom(k), do: k |> Atom.to_string() |> String.upcase()
  defp word_name_k(_), do: "word"

  defp u32_lit(n) do
    n = rem(n, @u32_max + 1)
    "(#{n} : U32)"
  end

  defp word_helpers(words) do
    Enum.map_join(Enum.sort(words), "\n", &word_helper/1)
  end

  defp word_helper(:cadd) do
    """
    def muro__cadd_go(over: Bool, a: U32, b: U32) -> Maybe<&2, U32>:
      match over:
        case True{}:
          None{}
        case False{}:
          Some{(a + b : U32)}

    def muro__cadd(+a: U32, +b: U32) -> Maybe<&2, U32>:
      muro__cadd_go(U32.is_lt((a + b : U32), a), a, b)
    """
  end

  defp word_helper(:csub) do
    """
    def muro__csub_go(ok: Bool, a: U32, b: U32) -> Maybe<&2, U32>:
      match ok:
        case True{}:
          Some{(a - b : U32)}
        case False{}:
          None{}

    def muro__csub(+a: U32, +b: U32) -> Maybe<&2, U32>:
      muro__csub_go(U32.is_le(b, a), a, b)
    """
  end

  defp word_helper(:cmul) do
    """
    def muro__cmul_ok(ok: Bool, a: U32, b: U32) -> Maybe<&2, U32>:
      match ok:
        case True{}:
          Some{(a * b : U32)}
        case False{}:
          None{}

    def muro__cmul_b(z: Bool, +a: U32, +b: U32) -> Maybe<&2, U32>:
      match z:
        case True{}:
          Some{(0 : U32)}
        case False{}:
          muro__cmul_ok(U32.is_le(b, U32.div(U32.not((0 : U32)), a)), a, b)

    def muro__cmul_z(z: Bool, +a: U32, +b: U32) -> Maybe<&2, U32>:
      match z:
        case True{}:
          Some{(0 : U32)}
        case False{}:
          muro__cmul_b(U32.is_zero(b), a, b)

    def muro__cmul(+a: U32, +b: U32) -> Maybe<&2, U32>:
      muro__cmul_z(U32.is_zero(a), a, b)
    """
  end

  defp word_helper(:div) do
    """
    def muro__div_go(z: Bool, a: U32, b: U32) -> Maybe<&2, U32>:
      match z:
        case True{}:
          None{}
        case False{}:
          Some{U32.div(a, b)}

    def muro__div(a: U32, +b: U32) -> Maybe<&2, U32>:
      muro__div_go(U32.is_zero(b), a, b)
    """
  end

  defp word_helper(:rem) do
    """
    def muro__rem_go(z: Bool, a: U32, b: U32) -> Maybe<&2, U32>:
      match z:
        case True{}:
          None{}
        case False{}:
          Some{U32.mod(a, b)}

    def muro__rem(a: U32, +b: U32) -> Maybe<&2, U32>:
      muro__rem_go(U32.is_zero(b), a, b)
    """
  end

  defp word_helper(_), do: ""

  defp result_lay(st, term, extra) do
    case term do
      :ze ->
        :nat

      {:nat, _} ->
        :nat

      {:su, _} ->
        :nat

      :tt ->
        :unit

      {:str, _} ->
        :string

      {:var, n} ->
        Map.get(extra, n) || local_lay(st, n)

      {:call, name, args} ->
        ret = Map.get(st.env.rets, name, :opaque)

        slots =
          if name == st.fun,
            do: st.self_tparams,
            else: Map.get(st.env.fun_tparams, name, [])

        subst_call_ret(ret, slots, args)

      {:con, dname, cname, args} ->
        con_result_lay(st, dname, cname, args, extra)

      {:pair, a, b} ->
        {:pair, result_lay(st, a, extra), result_lay(st, b, extra)}

      {:let, _n, :erased, _, _, body} ->
        result_lay(st, body, extra)

      {:let, n, lay, _, val, body} ->
        vlay =
          if lay in [:opaque, nil],
            do: result_lay(st, val, extra),
            else: refine_lay(st.env, lay, result_lay(st, val, extra))

        result_lay(st, body, Map.put(extra, n, vlay))

      {:letp, a, b, letp_lay, e, body} ->
        {la, lb} = pair_lays(refine_lay(st.env, letp_lay, result_lay(st, e, extra)))
        result_lay(st, body, extra |> Map.put(a, la) |> Map.put(b, lb))

      {:match, scrut, kind, arms} ->
        slay = best_match_lay(st.env, result_lay(st, scrut, extra), kind)

        Enum.reduce(arms, :opaque, fn {:arm, cname, bs, b}, acc ->
          flays = arm_field_lays(st.env, slay, cname)

          extra2 =
            bs
            |> Enum.with_index()
            |> Enum.reduce(extra, fn {bn, i}, ex ->
              {flay, _g} = Enum.at(flays, i, {:opaque, :affine})
              Map.put(ex, bn, flay)
            end)

          refine_lay(st.env, acc, result_lay(st, b, extra2))
        end)

      {:lam, n, lay, _, body} ->
        {:fn, lay, result_lay(st, body, Map.put(extra, n, lay))}

      {:appv, f, _} ->
        case result_lay(st, f, extra) do
          {:fn, _, r} -> r
          _ -> :opaque
        end

      {:scat, _, _} ->
        :string

      {:slen, _} ->
        :nat

      {:seq, _, _} ->
        :wbool

      {:wrd, k, op, args} ->
        wrd_lay(st, k, op, args, extra)

      _ ->
        :opaque
    end
  end

  defp con_result_lay(st, dname, cname, args, extra) do
    arg_lays = Enum.map(args, &result_lay(st, &1, extra))
    con_lay_from_args(st.env, dname, cname, arg_lays)
  end

  defp con_lay_from_args(env, dname, cname, arg_lays) do
    tparams = Map.get(env.tparams, dname, [])

    if tparams == [] or arg_lays == [] do
      {:data, dname}
    else
      tp_set = MapSet.new(tparams)
      fields = Map.get(env.fields, {dname, cname}, [])

      subst =
        fields
        |> Enum.zip(arg_lays)
        |> Enum.reduce(%{}, fn {f, lay}, acc ->
          flay = ast_lay(%{data: env}, f.ast, tp_set)
          unify_lay_tparams(env, flay, lay, tp_set, acc)
        end)

      if map_size(subst) == 0 do
        {:data, dname}
      else
        {:data, dname, Enum.map(tparams, &Map.get(subst, &1, :opaque))}
      end
    end
  end

  defp refine_lay(_env, lay, nil), do: lay
  defp refine_lay(_env, lay, :opaque), do: lay
  defp refine_lay(_env, nil, fallback), do: fallback
  defp refine_lay(_env, :opaque, fallback), do: fallback

  defp refine_lay(env, {:data, n}, {:data, n, fargs}) when is_list(fargs) do
    if Map.get(env.tparams, n, []) == [] do
      {:data, n}
    else
      targs = data_type_args(env, n, fargs)
      if targs == [], do: {:data, n}, else: {:data, n, targs}
    end
  end

  defp refine_lay(env, {:data, n, pargs}, {:data, n}) when is_list(pargs) do
    if Map.get(env.tparams, n, []) == [], do: {:data, n}, else: {:data, n, pargs}
  end

  defp refine_lay(env, {:data, n, pargs}, {:data, n, fargs})
       when is_list(pargs) and is_list(fargs) do
    if Map.get(env.tparams, n, []) == [] do
      {:data, n}
    else
      ptargs = data_type_args(env, n, pargs)
      ftargs = data_type_args(env, n, fargs)

      cond do
        ptargs == [] and ftargs == [] ->
          {:data, n}

        ptargs == [] ->
          {:data, n, ftargs}

        ftargs == [] ->
          {:data, n, ptargs}

        true ->
          {:data, n, Enum.zip_with(ptargs, ftargs, &refine_lay(env, &1, &2))}
      end
    end
  end

  defp refine_lay(env, {:opt, pp}, {:opt, fp}), do: {:opt, refine_lay(env, pp, fp)}

  defp refine_lay(env, {:pair, pa, pb}, {:pair, fa, fb}),
    do: {:pair, refine_lay(env, pa, fa), refine_lay(env, pb, fb)}

  defp refine_lay(env, {:fn, pa, pb}, {:fn, fa, fb}),
    do: {:fn, refine_lay(env, pa, fa), refine_lay(env, pb, fb)}

  defp refine_lay(_env, primary, _fallback), do: primary

  defp complete_lay?(_env, nil), do: false
  defp complete_lay?(_env, :opaque), do: false
  defp complete_lay?(env, {:opt, p}), do: complete_lay?(env, p)
  defp complete_lay?(env, {:pair, a, b}), do: complete_lay?(env, a) and complete_lay?(env, b)
  defp complete_lay?(env, {:fn, a, b}), do: complete_lay?(env, a) and complete_lay?(env, b)

  defp complete_lay?(env, {:data, n}) do
    Map.get(env.tparams, n, []) == []
  end

  defp complete_lay?(env, {:data, n, args}) when is_list(args) do
    params = Map.get(env.tparams, n, [])

    if params == [] do
      true
    else
      targs = data_type_args(env, n, args)
      length(targs) == length(params) and Enum.all?(targs, &complete_lay?(env, &1))
    end
  end

  defp complete_lay?(_env, _), do: true

  defp unify_lay_tparams(env, {:tparam, x}, lay, tp_set, acc) do
    if MapSet.member?(tp_set, x) and lay not in [:opaque, nil] do
      Map.update(acc, x, lay, &refine_lay(env, &1, lay))
    else
      acc
    end
  end

  defp unify_lay_tparams(env, {:pair, a, b}, {:pair, la, lb}, tp_set, acc) do
    acc = unify_lay_tparams(env, a, la, tp_set, acc)
    unify_lay_tparams(env, b, lb, tp_set, acc)
  end

  defp unify_lay_tparams(env, {:opt, a}, {:opt, la}, tp_set, acc),
    do: unify_lay_tparams(env, a, la, tp_set, acc)

  defp unify_lay_tparams(env, {:fn, a, b}, {:fn, la, lb}, tp_set, acc) do
    acc = unify_lay_tparams(env, a, la, tp_set, acc)
    unify_lay_tparams(env, b, lb, tp_set, acc)
  end

  defp unify_lay_tparams(env, {:data, n, xs}, {:data, n, ys}, tp_set, acc)
       when is_list(xs) and is_list(ys) do
    Enum.zip(data_type_args(env, n, xs), data_type_args(env, n, ys))
    |> Enum.reduce(acc, fn {a, l}, acc -> unify_lay_tparams(env, a, l, tp_set, acc) end)
  end

  defp unify_lay_tparams(_env, _flay, _lay, _tp_set, acc), do: acc

  defp wrd_lay(_st, _k, true, _, _), do: :wbool
  defp wrd_lay(_st, _k, false, _, _), do: :wbool
  defp wrd_lay(_st, :wbool, _op, _, _), do: :wbool
  defp wrd_lay(_st, _k, op, _, _) when op in [:eq, :lt, :le], do: :wbool
  defp wrd_lay(_st, _k, :ton, _, _), do: :nat
  defp wrd_lay(_st, _k, {:of, _}, _, _), do: :u32
  defp wrd_lay(_st, _k, {:lit, _, _}, _, _), do: :u32
  defp wrd_lay(_st, _k, {:cast, k}, _, _), do: k
  defp wrd_lay(_st, _k, op, _, _) when op in [:cadd, :csub, :cmul, :div, :rem], do: {:opt, :u32}
  defp wrd_lay(st, _k, :some, [t], extra), do: {:opt, result_lay(st, t, extra)}
  defp wrd_lay(_st, _k, :none, _, _), do: {:opt, :opaque}
  defp wrd_lay(_st, k, _op, _, _) when is_atom(k), do: k
  defp wrd_lay(_st, _k, _op, _, _), do: :opaque

  defp local_bend(st, name) do
    case Map.fetch(st.locals, name) do
      {:ok, %{bend: b}} -> b
      :error -> bend!("unsupported #{name} in #{st.fun}")
    end
  end

  defp local_lay(st, name) do
    case Map.fetch(st.locals, name) do
      {:ok, %{lay: lay}} -> lay
      :error -> :opaque
    end
  end

  defp local_grade(st, name) do
    case Map.fetch(st.locals, name) do
      {:ok, %{grade: g}} -> g
      :error -> :affine
    end
  end

  defp pair_lays({:pair, a, b}), do: {a, b}
  defp pair_lays(_), do: {:opaque, :opaque}

  defp nat_lit(:ze), do: {:ok, 0}
  defp nat_lit({:nat, n}) when is_integer(n) and n >= 0, do: {:ok, n}

  defp nat_lit({:su, t}) do
    case nat_lit(t) do
      {:ok, n} -> {:ok, n + 1}
      :error -> :error
    end
  end

  defp nat_lit(_), do: :error

  defp atom(s) do
    if s =~ ~r/^[A-Za-z_][A-Za-z0-9_]*$/ or s =~ ~r/^[0-9]+n$/ or s =~ ~r/^\([0-9]+ : U32\)$/ or
         s =~ ~r/^(True|False|Unit)\{\}$/ or
         (String.starts_with?(s, "\"") and String.ends_with?(s, "\"")),
       do: s,
       else: s
  end

  defp bend_string(bin) do
    body =
      for <<cp::utf8 <- bin>>, into: "" do
        cond do
          cp == ?" -> "\\\""
          cp == ?\\ -> "\\\\"
          cp == ?\n -> "\\n"
          cp == ?\r -> "\\r"
          cp == ?\t -> "\\t"
          cp < 32 or cp == 127 -> "\\u{#{Integer.to_string(cp, 16)}}"
          true -> <<cp::utf8>>
        end
      end

    "\"" <> body <> "\""
  end

  defp indent(s, n) do
    pad = String.duplicate("  ", n)

    s
    |> String.split("\n", trim: false)
    |> Enum.map_join("\n", fn
      "" -> ""
      line -> pad <> line
    end)
  end

  defp bend!(msg), do: throw({:bend, "bend: #{msg}"})
end
