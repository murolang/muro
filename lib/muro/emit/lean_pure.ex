defmodule Muro.Emit.Lean.Pure do
  @moduledoc false

  # Lean 4 image of the `data` types and closed `run` functions of a book.
  #
  # The image is `Muro.IR.elaborate/2` with `closures: true`, the same
  # image the Go backend reads, emitted as total Lean definitions:
  #
  #   * a `data` type is an `inductive`. Its `Type` parameters stay; a
  #     value index and an erased field are dropped. A group of types
  #     that refer to each other is one `mutual` block.
  #   * a run is a `def` whose body is the IR term. A group of runs that
  #     call each other is one `mutual` block. Lean checks termination;
  #     Muro's checker has already accepted the recursion.
  #   * `Nat` is `Nat`, a word is `UInt8`, `UInt32`, `UInt64`, or `Int64`,
  #     `Bool` is `Bool`, `Opt` is `Option`, a pair is `×`, a string is
  #     `String`, and `Bytes` and `Slice` are `ByteArray`. A function
  #     value is a Lean function.
  #
  # A stream is refused (`lean: stream in f`), and so is a value whose
  # layout is not known (`lean: opaque in f`). An `abort` (the match of an
  # empty type, which the book's proof makes unreachable) is `panic!`,
  # which needs `Inhabited` of its type.

  alias Muro.Emit.Lean.{Idents, Name, Runtime}
  alias Muro.Emit.NatPrim
  alias Muro.IR

  @doc false
  # `{:ok, image}`, `:skip` when the book has no run and no data, or
  # `{:error, message}`.
  def compile(book, used) when is_list(book) do
    has_user_data = Enum.any?(book, &Muro.Emit.QuotientRaw.user_data?/1)
    has_run = Enum.any?(book, &(Map.get(&1, :mode) == :run))

    cond do
      not has_run and not has_user_data ->
        :skip

      true ->
        funs =
          if has_run do
            IR.elaborate(book, closures: true, refuse_f32: true)
          else
            {:ok, []}
          end

        case funs do
          {:ok, funs} ->
            book = Muro.Emit.QuotientRaw.prune(book, funs: funs)
            data_defs = Enum.filter(book, &(Map.get(&1, :kind) == :data))
            funs = Enum.map(funs, &IR.normalize_fun/1)
            build(book, data_defs, funs, used)

          {:error, reason} ->
            {:error, elab_error(reason)}
        end
    end
  end

  defp elab_error({:named, "c:lambda", name}), do: "lean: lambda in #{name}"
  defp elab_error({:named, "c:stream", name}), do: "lean: stream in #{name}"
  defp elab_error({:named, "c:machine", name}), do: "lean: machine in #{name}"
  defp elab_error({:named, "c:erased", name}), do: "lean: erased in #{name}"
  defp elab_error({:named, _reason, name}), do: "lean: unsupported in #{name}"
  defp elab_error(_reason), do: "lean: unsupported"

  # -- environment ---------------------------------------------------------

  defp build(book, data_defs, funs, used) do
    data = Map.new(data_defs, &{&1.name, &1})
    atoms = Muro.Ast.atoms(book)

    with :ok <- check_atoms(atoms, data),
         :ok <- scan_funs(funs) do
      used = MapSet.union(used, reserved())
      {type_lean, used} = claim_types(data_defs, atoms, used)
      {ctors, used} = claim_ctors(data_defs, atoms, used)
      {fun_lean, used} = claim_funs(funs, used)

      env = %{
        book: book,
        data: data,
        order: Enum.map(data_defs, & &1.name),
        atoms: atoms,
        type_lean: type_lean,
        ctors: ctors,
        funs: funs,
        fun_by: Map.new(funs, &{fun_key(&1), &1}),
        fun_lean: fun_lean,
        used: used,
        locals: %{},
        erased: MapSet.new(),
        fun: nil
      }

      with {:ok, fields} <- data_fields(env),
           env = Map.put(env, :fields, fields),
           {:ok, data_src} <- data_source(env),
           {:ok, run_src} <- runs_source(env) do
        {:ok,
         %{
           data: data_src,
           runs: run_src,
           used: used,
           names: Map.new(Enum.reject(funs, &generated?/1), &{&1.name, fun_lean[fun_key(&1)]}),
           ctor_names: ctors,
           type_names: type_lean,
           funs: funs,
           env: env
         }}
      end
    end
  end

  defp check_atoms([], _data), do: :ok

  defp check_atoms(_atoms, data) do
    if Map.has_key?(data, "Atom"), do: {:error, "lean: unsupported in Atom"}, else: :ok
  end

  defp generated?(fun), do: Map.get(fun, :generated, false) == true

  # A generated fold or stream step may share a source run's name.
  defp fun_key(fun), do: if(generated?(fun), do: {:gen, fun.name}, else: fun.name)

  defp scan_funs(funs) do
    Enum.reduce_while(funs, :ok, fn fun, :ok ->
      problem =
        lay_problem(fun.ret) ||
          Enum.find_value(fun.params, fn p -> lay_problem(IR.param_lay(p)) end) ||
          term_problem(fun.body)

      case problem do
        nil -> {:cont, :ok}
        kind -> {:halt, {:error, "lean: #{kind} in #{fun.name}"}}
      end
    end)
  end

  defp lay_problem({:stream, _}), do: "stream"
  defp lay_problem(:opaque), do: "opaque"

  defp lay_problem(t) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.find_value(&lay_problem/1)

  defp lay_problem(t) when is_list(t), do: Enum.find_value(t, &lay_problem/1)
  defp lay_problem(_), do: nil

  defp term_problem({:stream, _, _, _}), do: "stream"
  defp term_problem({:stream, _}), do: "stream"
  defp term_problem({:uncons, _}), do: "stream"
  defp term_problem({:loop, _, _, _, _, _, _, _, _}), do: "unsupported"

  defp term_problem(t) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.find_value(&term_problem/1)

  defp term_problem(t) when is_list(t), do: Enum.find_value(t, &term_problem/1)
  defp term_problem(_), do: nil

  defp claim_types(data_defs, atoms, used) do
    names = Enum.map(data_defs, & &1.name) ++ if(atoms == [], do: [], else: ["Atom"])

    Enum.reduce(names, {%{}, used}, fn name, {map, used} ->
      base = if name in Name.core(), do: name <> "_", else: name
      {raw, used} = Name.claim(base, used)
      {Map.put(map, name, Name.ident(raw)), used}
    end)
  end

  # One set is seeded with Lean core names, the runtime helpers, and
  # every unqualified identifier the emitted image relies on (`rfl`,
  # `min`, `linter`), then types, then constructor
  # short names as Lean sees them in the namespace, then runs. A second
  # inductive may reuse a constructor short name (`Tree.leaf` and
  # `Bush.leaf`); those names are still reserved so a run cannot take
  # them. A constructor that collides with a reserved name is renamed
  # at every use site (`some` becomes `some_2`).
  @doc false
  def reserved do
    MapSet.new(Name.core() ++ Runtime.names() ++ Idents.external(Idents.emitter_source()))
  end

  @doc false
  # Constructor short names as the emitter would claim them, for tests
  # of reserved clashes and of two inductives sharing a short name.
  def claimed_ctors(data_defs, atoms \\ []) do
    used = reserved()
    {_types, used} = claim_types(data_defs, atoms, used)
    {ctors, _used} = claim_ctors(data_defs, atoms, used)
    ctors
  end

  defp claim_ctors(data_defs, atoms, used) do
    # Each inductive is claimed against reserved ∪ types ∪ inductive_aux
    # and its own siblings, not against other inductives' shorts.
    rows =
      Enum.map(data_defs, fn d ->
        claim_ctor_group(d.name, Enum.map(d.ctors, & &1.name), used)
      end)

    atom_rows = claim_ctor_group("Atom", atoms, used)
    all = List.flatten(rows) ++ atom_rows
    {Map.new(all), remember_shorts(used, all)}
  end

  defp claim_ctor_group(tname, names, reserved) do
    seed = MapSet.union(reserved, MapSet.new(Name.inductive_aux()))

    {pairs, _} =
      Enum.map_reduce(names, seed, fn name, tused ->
        {raw, tused} = Name.claim(name, tused)
        {{{tname, name}, Name.ident(raw)}, tused}
      end)

    pairs
  end

  defp remember_shorts(used, pairs) do
    Enum.reduce(pairs, used, fn {_key, ident}, acc -> MapSet.put(acc, Name.raw(ident)) end)
  end

  defp claim_funs(funs, used) do
    # Source runs first, so a generated step never takes a source name.
    {src, gen} = Enum.split_with(funs, &(not generated?(&1)))

    {map, used} =
      Enum.reduce(src, {%{}, used}, fn fun, {map, used} ->
        {raw, used} = Name.claim(fun.name, used)
        {Map.put(map, fun.name, Name.ident(raw)), used}
      end)

    Enum.reduce(gen, {map, used}, fn fun, {map, used} ->
      {raw, used} = Name.claim("muro_" <> fun.name, used)
      {Map.put(map, {:gen, fun.name}, Name.ident(raw)), used}
    end)
  end

  # -- data ------------------------------------------------------------------

  defp type_params(d) do
    Enum.flat_map(Map.get(d, :params, []), fn
      {_q, x, a} when is_binary(x) -> if type_type?(a), do: [x], else: []
      _ -> []
    end)
  end

  # Positions, among all of a type's arguments, of its `Type` parameters.
  defp type_positions(d) do
    d
    |> Map.get(:params, [])
    |> Enum.with_index()
    |> Enum.flat_map(fn
      {{_q, x, a}, i} when is_binary(x) -> if type_type?(a), do: [i], else: []
      _ -> []
    end)
  end

  defp type_type?(:typ), do: true
  defp type_type?({:ann, t, _}), do: type_type?(t)
  defp type_type?(_), do: false

  defp telescope(t), do: telescope(t, [])
  defp telescope({:pi, q, a, x, b}, acc), do: telescope(b, [{q, a, x} | acc])
  defp telescope(_t, acc), do: Enum.reverse(acc)

  # %{{data, ctor} => [layout]} of the live fields.
  defp data_fields(env) do
    Enum.reduce_while(env.order, {:ok, %{}}, fn dname, {:ok, acc} ->
      d = Map.fetch!(env.data, dname)
      tparams = MapSet.new(type_params(d))

      result =
        Enum.reduce_while(d.ctors, {:ok, acc}, fn c, {:ok, acc} ->
          lays =
            c.type
            |> telescope()
            |> Enum.reject(fn {q, _ast, _x} -> q == :erased or IR.erased_qty?(q) end)
            |> Enum.map(fn {_q, ast, _x} -> ast_lay(env, ast, tparams) end)

          case lay_problem(lays) do
            nil -> {:cont, {:ok, Map.put(acc, {dname, c.name}, lays)}}
            kind -> {:halt, {:error, "lean: #{kind} in #{dname}"}}
          end
        end)

      case result do
        {:ok, acc} -> {:cont, {:ok, acc}}
        err -> {:halt, err}
      end
    end)
  end

  defp ast_lay(_env, :nat, _), do: :nat
  defp ast_lay(_env, :unit, _), do: :unit
  defp ast_lay(_env, :string, _), do: :string
  defp ast_lay(_env, :bytes, _), do: :slice
  defp ast_lay(_env, :slice, _), do: :slice
  defp ast_lay(_env, :i64, _), do: :i64
  defp ast_lay(_env, :atom, _), do: {:data, "Atom"}
  defp ast_lay(_env, {:word, {:ty, k}, []}, _) when k in [:u8, :u32, :u64], do: k
  defp ast_lay(_env, {:word, :bool, []}, _), do: :wbool
  defp ast_lay(_env, {:word, {:optk, k}, []}, _), do: {:opt, k}
  defp ast_lay(env, {:word, :opt, [a]}, tp), do: {:opt, ast_lay(env, a, tp)}
  defp ast_lay(env, {:ann, t, _}, tp), do: ast_lay(env, t, tp)
  defp ast_lay(env, {:prod, a, b}, tp), do: {:pair, ast_lay(env, a, tp), ast_lay(env, b, tp)}

  defp ast_lay(env, {:pi, q, a, _x, b}, tp) do
    if q == :erased or IR.erased_qty?(q),
      do: :opaque,
      else: {:fn, ast_lay(env, a, tp), ast_lay(env, b, tp)}
  end

  defp ast_lay(env, {:var, n}, tp) do
    cond do
      MapSet.member?(tp, n) -> {:tparam, n}
      Map.has_key?(env.data, n) -> {:data, n, []}
      true -> :opaque
    end
  end

  defp ast_lay(env, {:def, n}, tp), do: ast_lay(env, {:var, n}, tp)

  defp ast_lay(env, {:app, _, _} = t, tp) do
    {head, args} = spine(t, [])

    case ast_lay(env, head, tp) do
      {:data, name, []} -> {:data, name, Enum.map(args, &ast_lay(env, &1, tp))}
      _ -> :opaque
    end
  end

  defp ast_lay(_env, _, _), do: :opaque

  defp spine({:app, f, a}, acc), do: spine(f, [a | acc])
  defp spine(head, acc), do: {head, acc}

  @doc false
  # Lean type of a layout.
  def lean_ty(env, lay)
  def lean_ty(_env, :nat), do: "Nat"
  def lean_ty(_env, :unit), do: "Unit"
  def lean_ty(_env, :u8), do: "UInt8"
  def lean_ty(_env, :u32), do: "UInt32"
  def lean_ty(_env, :u64), do: "UInt64"
  def lean_ty(_env, :i64), do: "Int64"
  def lean_ty(_env, :wbool), do: "Bool"
  def lean_ty(_env, :string), do: "String"
  def lean_ty(_env, :slice), do: "ByteArray"
  def lean_ty(env, {:opt, p}), do: "Option " <> paren_ty(env, p)
  def lean_ty(env, {:pair, a, b}), do: paren_ty(env, a) <> " × " <> paren_ty(env, b)
  def lean_ty(env, {:fn, a, b}), do: paren_ty(env, a) <> " → " <> lean_ty(env, b)
  def lean_ty(_env, {:tparam, x}), do: Name.ident(x)
  def lean_ty(env, {:data, name}), do: lean_ty(env, {:data, name, []})

  def lean_ty(env, {:data, name, args}) do
    head = Map.fetch!(env.type_lean, name)

    keep =
      case Map.get(env.data, name) do
        nil -> []
        d -> type_positions(d)
      end

    targs =
      keep
      |> Enum.map(fn i -> Enum.at(args, i) end)
      |> Enum.map(fn
        nil -> "_"
        lay -> paren_ty(env, lay)
      end)

    Enum.join([head | targs], " ")
  end

  def lean_ty(_env, other), do: raise(ArgumentError, "lean: no type for #{inspect(other)}")

  defp paren_ty(env, lay) do
    s = lean_ty(env, lay)
    if String.contains?(s, " "), do: "(" <> s <> ")", else: s
  end

  defp data_source(env) do
    names = env.order
    deps = Map.new(names, fn n -> {n, data_deps(env, n)} end)
    groups = scc(names, deps)
    nested = nested_set(env, groups)
    fnful = fn_set(env, names)
    inhabited = inhabited_set(env)

    atom_src =
      if env.atoms == [] do
        ""
      else
        ctors =
          Enum.map_join(env.atoms, "\n", fn a -> "  | " <> Map.fetch!(env.ctors, {"Atom", a}) end)

        """
        /-- The atoms the book names. -/
        inductive #{Map.fetch!(env.type_lean, "Atom")} where
        #{ctors}
          deriving Repr, BEq, DecidableEq, Inhabited
        """
      end

    srcs =
      Enum.map(groups, fn group ->
        blocks =
          Enum.map(group, fn n ->
            inductive_src(
              env,
              n,
              MapSet.member?(nested, n),
              MapSet.member?(fnful, n),
              MapSet.member?(inhabited, n)
            )
          end)

        if length(group) > 1 do
          "mutual\n\n" <> Enum.join(blocks, "\n") <> "\nend\n"
        else
          Enum.join(blocks, "\n")
        end
      end)

    {:ok, Enum.join(Enum.reject([atom_src | srcs], &(&1 == "")), "\n")}
  end

  defp data_deps(env, name) do
    d = Map.fetch!(env.data, name)

    d.ctors
    |> Enum.flat_map(fn c -> Map.fetch!(env.fields, {name, c.name}) end)
    |> lay_datas()
    |> Enum.filter(&Map.has_key?(env.data, &1))
    |> Enum.uniq()
  end

  defp lay_datas({:data, n, args}), do: [n | lay_datas(args)]
  defp lay_datas({:data, n}), do: [n]
  defp lay_datas(t) when is_tuple(t), do: t |> Tuple.to_list() |> lay_datas()
  defp lay_datas(t) when is_list(t), do: Enum.flat_map(t, &lay_datas/1)
  defp lay_datas(_), do: []

  # A type is nested when a field passes a type of its own group as an
  # argument of another type. Lean derives no `DecidableEq` for those.
  defp nested_set(env, groups) do
    Enum.reduce(groups, MapSet.new(), fn group, acc ->
      gset = MapSet.new(group)

      hit =
        Enum.any?(group, fn n ->
          d = Map.fetch!(env.data, n)

          Enum.any?(d.ctors, fn c ->
            env.fields
            |> Map.fetch!({n, c.name})
            |> Enum.any?(&nested_lay?(&1, gset))
          end)
        end)

      if hit, do: MapSet.union(acc, gset), else: acc
    end)
  end

  defp nested_lay?({:data, _n, args}, gset), do: Enum.any?(args, &mentions?(&1, gset))

  defp nested_lay?(t, gset) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.any?(&nested_lay?(&1, gset))

  defp nested_lay?(t, gset) when is_list(t), do: Enum.any?(t, &nested_lay?(&1, gset))
  defp nested_lay?(_, _), do: false

  defp mentions?({:data, n, args}, gset),
    do: MapSet.member?(gset, n) or Enum.any?(args, &mentions?(&1, gset))

  defp mentions?(t, gset) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.any?(&mentions?(&1, gset))

  defp mentions?(t, gset) when is_list(t), do: Enum.any?(t, &mentions?(&1, gset))
  defp mentions?(_, _), do: false

  # Types that hold a function, directly or through another type.
  defp fn_set(env, names) do
    direct =
      names
      |> Enum.filter(fn n ->
        d = Map.fetch!(env.data, n)
        Enum.any?(d.ctors, fn c -> has_fn?(Map.fetch!(env.fields, {n, c.name})) end)
      end)
      |> MapSet.new()

    grow_fn(env, names, direct)
  end

  defp grow_fn(env, names, set) do
    more =
      Enum.reduce(names, set, fn n, acc ->
        if Enum.any?(data_deps(env, n), &MapSet.member?(acc, &1)),
          do: MapSet.put(acc, n),
          else: acc
      end)

    if MapSet.equal?(more, set), do: set, else: grow_fn(env, names, more)
  end

  defp has_fn?({:fn, _, _}), do: true
  defp has_fn?(t) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.any?(&has_fn?/1)
  defp has_fn?(t) when is_list(t), do: Enum.any?(t, &has_fn?/1)
  defp has_fn?(_), do: false

  # Types with a constructor whose fields are all inhabited, as a fixpoint.
  defp inhabited_set(env) do
    grow_inhabited(env, MapSet.new())
  end

  defp grow_inhabited(env, set) do
    more =
      Enum.reduce(env.order, set, fn n, acc ->
        d = Map.fetch!(env.data, n)

        if Enum.any?(d.ctors, fn c ->
             Enum.all?(Map.fetch!(env.fields, {n, c.name}), &inhabited?(&1, acc))
           end),
           do: MapSet.put(acc, n),
           else: acc
      end)

    if MapSet.equal?(more, set), do: set, else: grow_inhabited(env, more)
  end

  defp inhabited?({:data, n, _}, set), do: MapSet.member?(set, n) or n == "Atom"
  defp inhabited?({:data, n}, set), do: MapSet.member?(set, n) or n == "Atom"
  defp inhabited?({:pair, a, b}, set), do: inhabited?(a, set) and inhabited?(b, set)
  defp inhabited?({:fn, _a, b}, set), do: inhabited?(b, set)
  defp inhabited?(_, _), do: true

  defp inductive_src(env, name, nested?, fn?, inhabited?) do
    d = Map.fetch!(env.data, name)
    tname = Map.fetch!(env.type_lean, name)
    params = Enum.map_join(type_params(d), "", fn x -> " (#{Name.ident(x)} : Type)" end)
    self_ty = Enum.join([tname | Enum.map(type_params(d), &Name.ident/1)], " ")

    ctors =
      Enum.map_join(d.ctors, "\n", fn c ->
        lays = Map.fetch!(env.fields, {name, c.name})
        cname = Map.fetch!(env.ctors, {name, c.name})
        arrows = Enum.map_join(lays, "", fn lay -> paren_arrow(env, lay) <> " → " end)
        "  | #{cname} : #{arrows}#{self_ty}"
      end)

    derives =
      cond do
        fn? -> []
        nested? -> ["Repr", "BEq"]
        true -> ["Repr", "BEq", "DecidableEq"]
      end

    derives = if inhabited?, do: derives ++ ["Inhabited"], else: derives

    deriving =
      if derives == [], do: "", else: "\n  deriving " <> Enum.join(derives, ", ")

    "/-- `data #{name}` -/\ninductive #{tname}#{params} : Type where\n#{ctors}#{deriving}\n"
  end

  defp paren_arrow(env, {:fn, _, _} = lay), do: "(" <> lean_ty(env, lay) <> ")"
  defp paren_arrow(env, lay), do: lean_ty(env, lay)

  # Tarjan's strongly connected components over `names` in their order.
  # A component comes after every component it depends on.
  @doc false
  def scc(names, deps) do
    state = %{index: 0, idx: %{}, low: %{}, stack: [], on: MapSet.new(), out: []}

    state =
      Enum.reduce(names, state, fn n, st ->
        if Map.has_key?(st.idx, n), do: st, else: strong(n, deps, st)
      end)

    order = names |> Enum.with_index() |> Map.new()

    state.out
    |> Enum.reverse()
    |> Enum.map(fn group -> Enum.sort_by(group, &Map.fetch!(order, &1)) end)
  end

  defp strong(v, deps, st) do
    st = %{
      st
      | idx: Map.put(st.idx, v, st.index),
        low: Map.put(st.low, v, st.index),
        index: st.index + 1,
        stack: [v | st.stack],
        on: MapSet.put(st.on, v)
    }

    st =
      Enum.reduce(Map.get(deps, v, []), st, fn w, st ->
        cond do
          not Map.has_key?(deps, w) ->
            st

          not Map.has_key?(st.idx, w) ->
            st = strong(w, deps, st)
            %{st | low: Map.put(st.low, v, min(st.low[v], st.low[w]))}

          MapSet.member?(st.on, w) ->
            %{st | low: Map.put(st.low, v, min(st.low[v], st.idx[w]))}

          true ->
            st
        end
      end)

    if st.low[v] == st.idx[v] do
      {group, rest} = pop_until(st.stack, v, [])
      on = Enum.reduce(group, st.on, &MapSet.delete(&2, &1))
      %{st | stack: rest, on: on, out: [group | st.out]}
    else
      st
    end
  end

  defp pop_until([v | rest], v, acc), do: {[v | acc], rest}
  defp pop_until([w | rest], v, acc), do: pop_until(rest, v, [w | acc])

  # -- runs ------------------------------------------------------------------

  defp runs_source(env) do
    keys = Enum.map(env.funs, &fun_key/1)
    deps = Map.new(env.funs, fn f -> {fun_key(f), fun_calls(f.body)} end)
    groups = scc(keys, deps)

    Enum.reduce_while(groups, {:ok, []}, fn group, {:ok, acc} ->
      result =
        Enum.reduce_while(group, {:ok, []}, fn key, {:ok, srcs} ->
          fun = Map.fetch!(env.fun_by, key)

          case fun_src(env, fun) do
            {:ok, src} -> {:cont, {:ok, srcs ++ [src]}}
            err -> {:halt, err}
          end
        end)

      recursive? =
        length(group) > 1

      case result do
        {:ok, srcs} when recursive? ->
          {:cont, {:ok, acc ++ ["mutual\n\n" <> Enum.join(srcs, "\n") <> "\nend\n"]}}

        {:ok, srcs} ->
          {:cont, {:ok, acc ++ srcs}}

        err ->
          {:halt, err}
      end
    end)
    |> case do
      {:ok, srcs} -> {:ok, Enum.join(srcs, "\n")}
      err -> err
    end
  end

  defp fun_calls(t), do: t |> calls([]) |> Enum.reverse() |> Enum.uniq()

  defp calls({:call, name, args}, acc), do: calls(args, [name | acc])
  defp calls({:bfold, step, caps, z, s}, acc), do: calls([caps, z, s], [{:gen, step} | acc])
  defp calls(t, acc) when is_tuple(t), do: calls(Tuple.to_list(t), acc)
  defp calls(t, acc) when is_list(t), do: Enum.reduce(t, acc, &calls/2)
  defp calls(_, acc), do: acc

  defp fun_src(env, fun) do
    globals = global_raw(env)

    {params, locals} =
      Enum.map_reduce(fun.params, %{}, fn p, locals ->
        name = IR.param_name(p)
        {lean, locals} = bind_local(locals, name, globals)
        {{lean, IR.param_lay(p)}, locals}
      end)

    env = %{env | locals: locals, erased: MapSet.new(), fun: fun.name}
    env = Map.put(env, :globals, globals)

    try do
      body =
        case lean_nat(env, fun, params) do
          {:ok, text} -> text
          :error -> lower(env, fun.body, 1)
        end

      lname = Map.fetch!(env.fun_lean, fun_key(fun))
      ps = Enum.map_join(params, "", fn {n, lay} -> " (#{n} : #{lean_ty(env, lay)})" end)

      doc =
        cond do
          generated?(fun) -> "/-- A step `#{fun.name}` the elaborator generated. -/\n"
          Map.get(fun, :export, true) == false -> "/-- `run internal #{fun.name}` -/\n"
          true -> "/-- `run #{fun.name}` -/\n"
        end

      {:ok, doc <> "def #{lname}#{ps} : #{lean_ty(env, fun.ret)} :=\n  #{body}\n"}
    catch
      {:lean_refuse, kind} -> {:error, "lean: #{kind} in #{fun.name}"}
      {:lean_f32, op} -> {:error, Muro.Emit.F32Refuse.line(:lean, {fun.name, op})}
    end
  end

  # Library Nat arithmetic is Lean `Nat`. Subtraction saturates. A zero
  # divisor is 0, including remainder: Lean's `x % 0` is `x`.
  defp lean_nat(env, fun, params) do
    if generated?(fun) do
      :error
    else
      case NatPrim.op_of(fun.name, env.book) do
        {:ok, op} -> lean_nat_body(env, op, params)
        :error -> :error
      end
    end
  end

  defp lean_nat_body(env, op, params) do
    names = Enum.map(params, fn {n, _lay} -> n end)

    case {op, names} do
      {:pred, [x]} -> {:ok, "if #{x} = 0 then 0 else #{x} - 1"}
      {:plus, [x, y]} -> {:ok, "#{x} + #{y}"}
      {:times, [x, y]} -> {:ok, "#{x} * #{y}"}
      {:max, [x, y]} -> {:ok, "max #{x} #{y}"}
      {:min, [x, y]} -> {:ok, "min #{x} #{y}"}
      {:minus, [x, y]} -> {:ok, "#{x} - #{y}"}
      {:quot, [x, y]} -> {:ok, "if #{y} = 0 then 0 else #{x} / #{y}"}
      {:rem, [x, y]} -> {:ok, "if #{y} = 0 then 0 else #{x} % #{y}"}
      {:compare, [x, y]} -> lean_compare(env, x, y)
      _ -> :error
    end
  end

  defp lean_compare(env, x, y) do
    with {:ok, ty} <- Map.fetch(env.type_lean, "Ordering"),
         {:ok, lt} <- Map.fetch(env.ctors, {"Ordering", "lt"}),
         {:ok, eq} <- Map.fetch(env.ctors, {"Ordering", "eq"}),
         {:ok, gt} <- Map.fetch(env.ctors, {"Ordering", "gt"}) do
      {:ok,
       "if #{x} < #{y} then #{ty}.#{lt} else if #{x} = #{y} then #{ty}.#{eq} else #{ty}.#{gt}"}
    else
      :error -> :error
    end
  end

  defp global_raw(env), do: env.used

  defp bind_local(locals, "_", _globals), do: {"_", locals}

  defp bind_local(locals, name, globals) do
    used = MapSet.union(globals, local_raws(locals))
    raw = if MapSet.member?(used, name), do: name <> "_l", else: name
    {raw, _} = Name.claim(raw, used)
    lean = Name.ident(raw)
    {lean, Map.put(locals, name, lean)}
  end

  defp local_raws(locals) do
    locals
    |> Map.values()
    |> Enum.map(&Name.raw/1)
    |> MapSet.new()
  end

  defp refuse(kind), do: throw({:lean_refuse, kind})

  defp pad(ind), do: String.duplicate("  ", ind)

  # `lower/3` returns Lean text. A line break inside it continues at
  # `ind`. A compound result is parenthesized by the caller (`arg/3`).
  defp lower(env, tm, ind) do
    case tm do
      :ze ->
        "0"

      {:nat, n} when is_integer(n) and n >= 0 ->
        Integer.to_string(n)

      {:su, u} ->
        case nat_lit(u) do
          {:ok, n} -> Integer.to_string(n + 1)
          :error -> "Nat.succ " <> arg(env, u, ind)
        end

      :tt ->
        "()"

      :abort ->
        "panic! \"muro: empty\""

      {:var, name} ->
        cond do
          MapSet.member?(env.erased, name) -> refuse("erased")
          Map.has_key?(env.locals, name) -> Map.fetch!(env.locals, name)
          true -> refuse("unsupported")
        end

      {:call, name, args} ->
        case Map.fetch(env.fun_lean, name) do
          {:ok, lname} -> app(env, lname, args, ind)
          :error -> refuse("unsupported")
        end

      {:con, "Atom", name, []} ->
        Map.fetch!(env.type_lean, "Atom") <> "." <> Map.fetch!(env.ctors, {"Atom", name})

      {:con, dname, cname, args} ->
        case Map.fetch(env.ctors, {dname, cname}) do
          {:ok, c} -> app(env, Map.fetch!(env.type_lean, dname) <> "." <> c, args, ind)
          :error -> refuse("unsupported")
        end

      {:pair, a, b} ->
        "(" <> lower(env, a, ind + 1) <> ", " <> lower(env, b, ind + 1) <> ")"

      {:let, name, :erased, _g, _v, body} ->
        lower(%{env | erased: MapSet.put(env.erased, name)}, body, ind)

      {:let, name, lay, _g, val, body} ->
        lay_ok!(lay)
        v = lower(env, val, ind + 1)
        {lean, locals} = bind_local(env.locals, name, env.globals)
        env2 = %{env | locals: locals, erased: MapSet.delete(env.erased, name)}

        "let #{lean} : #{lean_ty(env, lay)} := #{v};\n#{pad(ind)}" <> lower(env2, body, ind)

      {:letp, a, b, e, body} ->
        s = arg(env, e, ind + 1)
        {la, locals} = bind_local(env.locals, a, env.globals)
        {lb, locals} = bind_local(locals, b, env.globals)
        env2 = %{env | locals: locals, erased: env.erased |> MapSet.delete(a) |> MapSet.delete(b)}

        "match #{s} with\n#{pad(ind)}| (#{la}, #{lb}) =>\n#{pad(ind + 1)}" <>
          lower(env2, body, ind + 1)

      {:match, scrut, kind, arms} ->
        lower_match(env, scrut, kind, arms, ind)

      {:wrd, k, op, args} ->
        lower_wrd(env, k, op, args, ind)

      {:f32, op, _} ->
        throw({:lean_f32, Muro.Emit.F32Refuse.op_name(op)})

      {:str, bin} when is_binary(bin) ->
        Name.string_lit(bin)

      {:scat, a, b} ->
        arg(env, a, ind) <> " ++ " <> arg(env, b, ind)

      {:slen, a} ->
        "String.length " <> arg(env, a, ind)

      {:seq, a, b} ->
        "decide (" <> lower(env, a, ind) <> " = " <> lower(env, b, ind) <> ")"

      {:sbytes, a} ->
        "String.toUTF8 " <> arg(env, a, ind)

      {:byt, bin} when is_binary(bin) ->
        bytes_lit(bin)

      {:bcat, a, b} ->
        "muroBCat " <> arg(env, a, ind) <> " " <> arg(env, b, ind)

      {:blen, a} ->
        "muroBLen " <> arg(env, a, ind)

      {:beq, a, b} ->
        "muroBEq " <> arg(env, a, ind) <> " " <> arg(env, b, ind)

      {:bsub, s, off, len} ->
        "muroBSub " <> Enum.map_join([s, off, len], " ", &arg(env, &1, ind))

      {:bget, s, i} ->
        "muroBGet " <> arg(env, s, ind) <> " " <> arg(env, i, ind)

      {:btil, s, b} ->
        "muroBTil " <> arg(env, s, ind) <> " " <> arg(env, b, ind)

      {:baft, s, b} ->
        "muroBAft " <> arg(env, s, ind) <> " " <> arg(env, b, ind)

      {:bunc, s} ->
        lower_bunc(env, s, ind)

      {:bfold, step, caps, z, s} ->
        lower_bfold(env, step, caps, z, s, ind)

      {:lam, x, lay, _g, body} ->
        lay_ok!(lay)
        {lx, locals} = bind_local(env.locals, x, env.globals)
        env2 = %{env | locals: locals, erased: MapSet.delete(env.erased, x)}
        "fun (#{lx} : #{lean_ty(env, lay)}) =>\n#{pad(ind + 1)}" <> lower(env2, body, ind + 1)

      {:appv, f, a} ->
        arg(env, f, ind) <> " " <> arg(env, a, ind)

      _ ->
        refuse("unsupported")
    end
  end

  defp lay_ok!(lay) do
    case lay_problem(lay) do
      nil -> :ok
      kind -> refuse(kind)
    end
  end

  defp nat_lit(:ze), do: {:ok, 0}
  defp nat_lit({:nat, n}) when is_integer(n) and n >= 0, do: {:ok, n}

  defp nat_lit({:su, t}) do
    case nat_lit(t) do
      {:ok, n} -> {:ok, n + 1}
      :error -> :error
    end
  end

  defp nat_lit(_), do: :error

  defp app(_env, head, [], _ind), do: head

  defp app(env, head, args, ind),
    do: head <> " " <> Enum.map_join(args, " ", &arg(env, &1, ind + 1))

  # An argument: atomic text stays, anything else is parenthesized.
  defp arg(env, tm, ind) do
    s = lower(env, tm, ind + 1)
    if atomic?(s), do: s, else: "(" <> s <> ")"
  end

  defp atomic?(s) do
    s =~ ~r/^[A-Za-z_][A-Za-z0-9_'.]*$/u or s =~ ~r/^«[^»]*»$/u or s =~ ~r/^[0-9]+$/ or
      s == "()" or
      (String.starts_with?(s, "\"") and not String.contains?(s, "\n") and string_atom?(s))
  end

  defp string_atom?(s), do: Regex.match?(~r/^"(?:[^"\\]|\\.)*"$/su, s)

  defp bytes_lit(""), do: "muroBytes []"

  defp bytes_lit(bin) do
    "muroBytes [" <> Enum.map_join(:binary.bin_to_list(bin), ", ", &Integer.to_string/1) <> "]"
  end

  defp lower_match(env, scrut, kind, arms, ind) do
    s = lower(env, scrut, ind + 1)
    head = "match #{s} with"

    alts =
      case kind do
        :nat ->
          zarm = find_arm(arms, "zero") || refuse("unsupported")
          sarm = find_arm(arms, "suc") || refuse("unsupported")
          [alt(env, "0", [], zarm, ind), alt(env, "{0} + 1", arm_binders(sarm), sarm, ind)]

        :wbool ->
          t = find_arm(arms, "wtrue") || refuse("unsupported")
          f = find_arm(arms, "wfalse") || refuse("unsupported")
          [alt(env, "true", [], t, ind), alt(env, "false", [], f, ind)]

        {:opt, _} ->
          some = find_arm(arms, "wsome") || refuse("unsupported")
          none = find_arm(arms, "wnone") || refuse("unsupported")
          [alt(env, "some {0}", arm_binders(some), some, ind), alt(env, "none", [], none, ind)]

        :atom ->
          tname = Map.fetch!(env.type_lean, "Atom")

          Enum.map(arms, fn {:arm, a, _, _} = arm ->
            c = Map.get(env.ctors, {"Atom", a}) || refuse("unsupported")
            alt(env, tname <> "." <> c, [], arm, ind)
          end)

        :unit ->
          [alt(env, "()", [], hd(arms), ind)]

        {:data, dname} ->
          data_alts(env, dname, arms, ind)

        {:data, dname, _} ->
          data_alts(env, dname, arms, ind)

        _ ->
          refuse("unsupported")
      end

    head <> Enum.join(alts)
  end

  defp data_alts(env, dname, arms, ind) do
    tname = Map.get(env.type_lean, dname) || refuse("unsupported")

    Enum.map(arms, fn {:arm, cname, binders, _body} = arm ->
      c = Map.get(env.ctors, {dname, cname}) || refuse("unsupported")
      holes = Enum.map_join(1..length(binders)//1, "", fn i -> " {#{i - 1}}" end)
      alt(env, tname <> "." <> c <> holes, binders, arm, ind)
    end)
  end

  defp find_arm(arms, name), do: Enum.find(arms, &match?({:arm, ^name, _, _}, &1))
  defp arm_binders({:arm, _, binders, _}), do: binders

  # One alternative. `pattern` has `{i}` holes for the binders.
  defp alt(env, pattern, binders, {:arm, _, _, body}, ind) do
    {names, locals} =
      Enum.map_reduce(binders, env.locals, fn b, locals ->
        bind_local(locals, b, env.globals)
      end)

    erased = Enum.reduce(binders, env.erased, &MapSet.delete(&2, &1))
    env2 = %{env | locals: locals, erased: erased}

    pat =
      names
      |> Enum.with_index()
      |> Enum.reduce(pattern, fn {n, i}, p -> String.replace(p, "{#{i}}", n) end)

    "\n#{pad(ind)}| #{pat} =>\n#{pad(ind + 1)}" <> wrap_match(lower(env2, body, ind + 1))
  end

  # A match in an alternative is parenthesized, so its alternatives do not
  # absorb the alternatives that follow.
  defp wrap_match(s) do
    if String.starts_with?(s, "match ") or String.contains?(s, "\n"), do: "(" <> s <> ")", else: s
  end

  defp lower_bunc(env, s, ind) do
    tname = Map.get(env.type_lean, "Maybe")
    just = Map.get(env.ctors, {"Maybe", "just"})
    nothing = Map.get(env.ctors, {"Maybe", "nothing"})

    if tname == nil or just == nil or nothing == nil, do: refuse("unsupported")

    sv = arg(env, s, ind + 1)

    "match (#{sv}).data.toList with\n#{pad(ind)}| [] => #{tname}.#{nothing}\n#{pad(ind)}| muro_b :: muro_rest => #{tname}.#{just} (muro_b, ⟨muro_rest.toArray⟩)"
  end

  defp lower_bfold(env, step, caps, z, s, ind) do
    lname =
      Map.get(env.fun_lean, {:gen, step}) || Map.get(env.fun_lean, step) || refuse("unsupported")

    cap_args = Enum.map(caps, fn {_n, t} -> arg(env, t, ind) end)
    f = if cap_args == [], do: lname, else: "(" <> Enum.join([lname | cap_args], " ") <> ")"
    "muroBFold #{f} " <> arg(env, z, ind) <> " " <> arg(env, s, ind)
  end

  # -- words -------------------------------------------------------------------

  defp lower_wrd(env, k, op, args, ind) do
    a = fn i -> arg(env, Enum.at(args, i), ind) end

    case op do
      {:lit, lk, n} ->
        word_lit(lk, n)

      {:of, wk} ->
        case nat_lit(hd(args)) do
          {:ok, n} -> word_lit(wk, Muro.Word.of(wk, n))
          :error -> "(muroOfInt (Int.ofNat #{a.(0)}) : #{word_ty(wk)})"
        end

      :ton ->
        "muroToNat " <> a.(0)

      {:cast, ck} ->
        "(muroCast #{a.(0)} : #{word_ty(ck)})"

      true ->
        "true"

      false ->
        "false"

      :some ->
        "some " <> a.(0)

      :none ->
        "none"

      op when op in [:and, :or, :xor, :not] and k == :wbool ->
        case op do
          :and -> a.(0) <> " && " <> a.(1)
          :or -> a.(0) <> " || " <> a.(1)
          :xor -> a.(0) <> " != " <> a.(1)
          :not -> "!" <> a.(0)
        end

      :add ->
        a.(0) <> " + " <> a.(1)

      :sub ->
        a.(0) <> " - " <> a.(1)

      :mul ->
        a.(0) <> " * " <> a.(1)

      :and ->
        a.(0) <> " &&& " <> a.(1)

      :or ->
        a.(0) <> " ||| " <> a.(1)

      :xor ->
        a.(0) <> " ^^^ " <> a.(1)

      :not ->
        "~~~" <> a.(0)

      :eq ->
        a.(0) <> " == " <> a.(1)

      :lt ->
        "muroLt " <> a.(0) <> " " <> a.(1)

      :le ->
        "muroLe " <> a.(0) <> " " <> a.(1)

      :shl ->
        "muroShl " <> a.(0) <> " " <> a.(1)

      :shr ->
        "muroShr " <> a.(0) <> " " <> a.(1)

      :cadd ->
        "muroCAdd " <> a.(0) <> " " <> a.(1)

      :csub ->
        "muroCSub " <> a.(0) <> " " <> a.(1)

      :cmul ->
        "muroCMul " <> a.(0) <> " " <> a.(1)

      :div ->
        "muroDiv " <> a.(0) <> " " <> a.(1)

      :rem ->
        "muroRem " <> a.(0) <> " " <> a.(1)

      _ ->
        refuse("unsupported")
    end
  end

  @doc false
  def word_ty(:u8), do: "UInt8"
  def word_ty(:u32), do: "UInt32"
  def word_ty(:u64), do: "UInt64"
  def word_ty(:i64), do: "Int64"

  @half 9_223_372_036_854_775_808
  @u64 18_446_744_073_709_551_616

  @doc false
  # A word literal from its residue.
  def word_lit(:i64, n) when n >= @half, do: "(-#{@u64 - n} : Int64)"
  def word_lit(k, n), do: "(#{n} : #{word_ty(k)})"
end
