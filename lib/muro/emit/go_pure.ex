defmodule Muro.Emit.Go.Pure do
  @moduledoc """
  Go image of the closed `run` functions and `data` types of a book.

  The image is `Muro.IR.elaborate/2` with `closures: true`, emitted
  directly. That image records `{:data, name, arg_lays}` and the
  scrutinee layout on `match`, so a field whose type is a parameter is
  instantiated (`List Nat` is not `:opaque`). C, Rust, and Zig keep the
  default image. `Muro.IR.Share` is not run: `share_inside` rebuilds
  only the 3-tuple `match`, and a closure `match` would pass through
  `map_children`. `Muro.IR.Loop` is not run; a byte fold is a `for`.

  A book that declares data and no session is this file alone.
  A data type is a sealed interface with an unexported marker method,
  the same shape as a session `Event`. A nil interface is `RunError`,
  not a panic. A tagged struct would admit a tag with fields no
  constructor built. `Muro.IR.Rep` still classifies enumeration,
  unboxed value, and boxed; the Go type does not change with that
  class. `Opt` is a struct (`Ok`, `Val`), so `none` is not nil. `Pair`
  is a struct. `Nat` is a non-negative `*big.Int` (`math/big`). A
  successor chain plus a recursive match would overflow the Go stack,
  which is a panic. C, Rust, and Zig use a checked `u64`. Only assembly still builds a Peano chain. Every `Nat`
  that enters a run, including one nested in data, a pair, an `Opt`,
  or a list element, is checked on entry. Nil or negative is
  `RunError` with reason `nat`. The body then uses the value as given.

  A leftover `{:lam}`, `{:appv}`, or `{:fn}` is `go: lambda`. A stream
  is `MuroStream[T]`: the current seed and a step closure. `Uncons`
  applies the step once and returns the element paired with the
  advanced stream. Seeds are values. A `ν` that is not a stream of
  pairs is still `go: stream`. `c:machine` is `go: machine`. A use of
  an erased binder is `go: erased`. Anything else this module does not
  lower is `go: unsupported`. A data match whose scrutinee layout is
  `:opaque` is `go: opaque`. The closure elaborator refuses a match on
  an abstract carrier before this module sees it, so that book is
  `go: unsupported`. Each names the definition. Repr codecs are not
  emitted.

  Every run returns `(value, error)`. Callers own values. A slice may
  alias a slice it was cut from; the functions do not mutate their
  arguments.
  """

  alias Muro.Emit.Go
  alias Muro.Emit.Go.Repr, as: GoRepr
  alias Muro.Emit.Go.Session
  alias Muro.Emit.Name
  alias Muro.IR
  alias Muro.IR.Rep

  @helper_keys [
    :nat_lit,
    :of_u8,
    :of_u32,
    :of_u64,
    :of_i64,
    :ton_u8,
    :ton_u32,
    :ton_u64,
    :ton_i64,
    :shl_u8,
    :shl_u32,
    :shl_u64,
    :shl_i64,
    :shr_u8,
    :shr_u32,
    :shr_u64,
    :shr_i64,
    :cadd_u8,
    :cadd_u32,
    :cadd_u64,
    :cadd_i64,
    :csub_u8,
    :csub_u32,
    :csub_u64,
    :csub_i64,
    :cmul_u8,
    :cmul_u32,
    :cmul_u64,
    :cmul_i64,
    :div_u8,
    :div_u32,
    :div_u64,
    :div_i64,
    :rem_u8,
    :rem_u32,
    :rem_u64,
    :rem_i64,
    :bsub,
    :bget,
    :btil,
    :baft,
    :bcat
  ]

  @f32_helper_keys [
    canon: "muroF32Canon",
    neg: "muroF32Neg",
    add: "muroF32Add",
    sub: "muroF32Sub",
    mul: "muroF32Mul",
    div: "muroF32Div",
    min: "muroF32Min",
    max: "muroF32Max",
    rsqrt: "muroF32Rsqrt"
  ]

  @doc false
  def compile(book, used, gfold2_plans \\ nil) when is_list(book) and is_struct(used, MapSet) do
    case prepare(book, used, gfold2_plans) do
      :skip ->
        :skip

      {:error, msg} ->
        {:error, msg}

      {:ok, env} ->
        emit(env)
    end
  end

  @doc false
  def outline(book) when is_list(book) do
    case prepare(book, Go.initial_used(false), nil) do
      {:ok, env} ->
        {:ok,
         Enum.map(env.funs, fn fun ->
           %{
             name: fun.name,
             go: Map.fetch!(env.fun_go, fun.name),
             params: Enum.map(fun.params, &IR.param_lay/1),
             ret: fun.ret,
             export: Map.get(fun, :export, true) != false
           }
         end)}

      other ->
        other
    end
  end

  @doc false
  def bind(book, used, gfold2_plans \\ nil) when is_list(book) and is_struct(used, MapSet) do
    prepare(book, used, gfold2_plans)
  end

  # One live argument, and a data result whose constructors name the arms.
  @doc false
  def run_call(env, fname) when is_map(env) and is_binary(fname) do
    case Map.fetch(env.fun_by, fname) do
      :error ->
        {:error, "go: run case"}

      {:ok, fun} ->
        params = Enum.map(fun.params, &norm_wire(IR.param_lay(&1)))

        case params do
          [lay] ->
            case tag_cases(env, fun.ret) do
              [_ | _] = cases ->
                {:ok, %{go: Map.fetch!(env.fun_go, fname), lay: lay, cases: cases}}

              _ ->
                {:error, "go: run case"}
            end

          _ ->
            {:error, "go: run case"}
        end
    end
  end

  @doc false
  def tag_cases(env, lay) do
    case norm_lay(lay) do
      {:data, name, args} ->
        case Map.get(env.data, name) do
          nil ->
            :error

          d ->
            Enum.map(d.ctors, fn c ->
              info = Map.fetch!(env.ctor, {name, c.name})
              {c.name, struct_type(env, info, args)}
            end)
        end

      _ ->
        :error
    end
  end

  # One converter per layout the run arguments need. Names are claimed
  # after the pure image's names, so they do not rename a run.
  @doc false
  def wires(env, layouts) when is_map(env) and is_list(layouts) do
    layouts = expand_wire(env, Enum.map(layouts, &norm_wire/1), [])

    if Enum.any?(layouts, &(wire_problem(env, &1) != nil)) do
      {:error, "go: run case"}
    else
      {pairs, _} =
        Enum.map_reduce(layouts, env.used, fn lay, used ->
          {name, used} = Name.claim("muroWire", used)
          {{lay, name}, used}
        end)

      names = Map.new(pairs)

      src = Enum.map_join(pairs, "\n", fn {lay, name} -> wire_fn(env, names, lay, name) end)

      needs =
        if Enum.any?(layouts, &(&1 == :nat)),
          do: MapSet.new([:wire, :big]),
          else: MapSet.new([:wire])

      {:ok, src, names, needs}
    end
  end

  defp norm_wire(lay) do
    case norm_lay(lay) do
      {:data, name, args} -> {:data, name, Enum.map(args, &norm_wire/1)}
      {:pair, a, b} -> {:pair, norm_wire(a), norm_wire(b)}
      {:opt, p} -> {:opt, norm_wire(p)}
      other -> other
    end
  end

  defp expand_wire(_env, [], acc), do: acc

  defp expand_wire(env, [lay | rest], acc) do
    lay = norm_wire(lay)

    if lay in acc do
      expand_wire(env, rest, acc)
    else
      nested =
        case lay do
          {:data, _, _} -> field_lays(env, lay)
          {:pair, a, b} -> [a, b]
          _ -> []
        end

      expand_wire(env, nested ++ rest, acc ++ [lay])
    end
  end

  defp wire_problem(_env, :nat), do: nil
  defp wire_problem(_env, :unit), do: nil
  defp wire_problem(_env, {:pair, _, _}), do: nil

  defp wire_problem(env, {:data, name, _}) do
    if Map.has_key?(env.data, name), do: nil, else: :bad
  end

  defp wire_problem(_env, _), do: :bad

  defp wire_fn(env, names, lay, name) do
    ty = go_type(env, lay)
    zero = zero_expr(env, lay)

    """
    func #{name}(v Value) (#{ty}, bool) {
    #{wire_body(env, names, lay, ty, zero)}
    }
    """
  end

  defp wire_body(_env, _names, :nat, _ty, _zero) do
    """
    \tif v.k != valNat || v.n < 0 {
    \t\treturn nil, false
    \t}
    \treturn big.NewInt(int64(v.n)), true
    """
  end

  defp wire_body(_env, _names, :unit, ty, zero) do
    """
    \tif v.k != valUnit {
    \t\treturn #{zero}, false
    \t}
    \treturn #{ty}{}, true
    """
  end

  defp wire_body(_env, names, {:pair, a, b}, ty, zero) do
    an = Map.fetch!(names, norm_wire(a))
    bn = Map.fetch!(names, norm_wire(b))

    """
    \tif v.k != valPair || len(v.fields) != 2 {
    \t\treturn #{zero}, false
    \t}
    \ta, aok := #{an}(v.fields[0])
    \tb, bok := #{bn}(v.fields[1])
    \tif !aok || !bok {
    \t\treturn #{zero}, false
    \t}
    \treturn #{ty}{Fst: a, Snd: b}, true
    """
  end

  defp wire_body(env, names, {:data, dname, args}, _ty, zero) do
    d = Map.fetch!(env.data, dname)

    arms =
      Enum.map_join(d.ctors, "", fn c ->
        info = Map.fetch!(env.ctor, {dname, c.name})
        n = length(info.fields)
        tag = Session.string_lit(c.name)
        call = ctor_invoke(env, info, args, n)

        inner =
          if n == 0 do
            "\t\treturn #{call}, true\n"
          else
            binds =
              info.fields
              |> Enum.with_index()
              |> Enum.map_join("", fn {field, i} ->
                flay = norm_wire(instantiate(env, dname, args, field.lay))
                fname = Map.fetch!(names, flay)
                "\t\tf#{i}, ok#{i} := #{fname}(v.fields[#{i}])\n"
              end)

            guard = Enum.map_join(0..(n - 1), " || ", &"!ok#{&1}")

            """
            #{binds}\t\tif #{guard} {
            \t\t\treturn #{zero}, false
            \t\t}
            \t\treturn #{call}, true
            """
          end

        """
        \tif muroWire(v, #{tag}, #{n}) {
        #{inner}\t}
        """
      end)

    """
    #{arms}\treturn #{zero}, false
    """
  end

  defp ctor_invoke(env, info, args, nfields) do
    params = Map.get(env.tparams, info.data, [])

    spec =
      if params == [] do
        ""
      else
        n = length(params)

        inst =
          args
          |> pad_opaque(n)
          |> Enum.take(n)
          |> Enum.map_join(", ", &go_type(env, &1))

        "[#{inst}]"
      end

    inner =
      if nfields == 0 do
        ""
      else
        Enum.map_join(0..(nfields - 1), ", ", &"f#{&1}")
      end

    "#{info.fun}#{spec}(#{inner})"
  end

  defp struct_type(env, info, args) do
    params = Map.get(env.tparams, info.data, [])

    if params == [] do
      info.struct
    else
      n = length(params)

      inst =
        args
        |> pad_opaque(n)
        |> Enum.take(n)
        |> Enum.map_join(", ", &go_type(env, &1))

      "#{info.struct}[#{inst}]"
    end
  end

  defp prepare(book, used, nil) do
    case Muro.Emit.BufRefuse.prepare(book, :go) do
      {:error, msg} ->
        {:error, msg}

      :ok ->
        gfold2_plans = Muro.Emit.Gfold2.plans(book)

        case Muro.Emit.F32Refuse.prepare(book, :go) do
          {:error, msg} -> {:error, msg}
          {:ok, book, _notes} -> prepare_kept(book, used, gfold2_plans)
        end
    end
  end

  defp prepare(book, used, gfold2_plans) when is_map(gfold2_plans) do
    prepare_kept(book, used, gfold2_plans)
  end

  defp prepare_kept(book, used, gfold2_plans) do
    book = Muro.Emit.Gfold2.filter_book(book, gfold2_plans)
    book = drop_unused_gpu_monoid(book, gfold2_plans)

    case GoRepr.plans(book) do
      {:error, msg} ->
        {:error, msg}

      reprs ->
        # Data with no run is emitted only when the book has no session,
        # choreography, or family. A session book that already emitted keeps
        # its image: its data stays in the session values.
        data_only? =
          Enum.any?(book, &Muro.Emit.QuotientRaw.user_data?/1) and
            not Enum.any?(book, &(Map.get(&1, :kind) in [:session, :choreography, :family]))

        if reprs != :none or Enum.any?(book, &(Map.get(&1, :mode) == :run)) or data_only? do
          case IR.elaborate(book,
                 closures: true,
                 refuse_f32: true,
                 gfold2: gfold2_plans
               ) do
            {:ok, funs} ->
              book = Muro.Emit.QuotientRaw.prune(book, funs: funs)

              with :ok <- scan(funs),
                   {:ok, env} <- build_env(book, funs, used, reprs),
                   :ok <- scan_data(env) do
                {:ok, env}
              end

            {:error, reason} ->
              {:error, elab_error(reason)}
          end
        else
          :skip
        end
    end
  end

  # `std:gpu.muro` declares `data Monoid` with a function field. When a book
  # uses lowered `gfold2` and no kept run mentions `Monoid`, drop that
  # unused imported data declaration so `scan_data` does not reject it.
  defp drop_unused_gpu_monoid(book, gfold2_plans) when map_size(gfold2_plans) == 0, do: book

  defp drop_unused_gpu_monoid(book, _gfold2_plans) do
    used_monoid? =
      book
      |> Enum.filter(&(Map.get(&1, :mode) == :run))
      |> Enum.any?(fn d -> "Monoid" in Muro.Emit.F32Refuse.refs(d) end)

    if used_monoid? do
      book
    else
      Enum.reject(book, fn d ->
        Map.get(d, :kind) == :data and Map.get(d, :name) == "Monoid" and
          Map.get(d, :file) == "std:gpu.muro"
      end)
    end
  end

  defp elab_error({:named, "c:lambda", name}), do: "go: lambda in #{name}"
  defp elab_error({:named, "c:stream", name}), do: "go: stream in #{name}"
  defp elab_error({:named, "c:machine", name}), do: "go: machine in #{name}"
  defp elab_error({:named, "c:erased", name}), do: "go: erased in #{name}"
  defp elab_error({:named, _reason, name}), do: "go: unsupported in #{name}"
  defp elab_error(_reason), do: "go: unsupported"

  defp scan(funs) do
    Enum.reduce_while(funs, :ok, fn fun, :ok ->
      case fun_problem(fun) do
        nil -> {:cont, :ok}
        kind -> {:halt, {:error, "go: #{kind_label(kind)} in #{fun.name}"}}
      end
    end)
  end

  defp fun_problem(fun) do
    lay_problem(fun.ret) ||
      Enum.find_value(fun.params, fn p -> lay_problem(IR.param_lay(p)) end) ||
      term_problem(fun.body)
  end

  defp lay_problem({:fn, _, _}), do: :lambda

  defp lay_problem(t) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.find_value(&lay_problem/1)

  defp lay_problem(t) when is_list(t), do: Enum.find_value(t, &lay_problem/1)
  defp lay_problem(_), do: nil

  defp term_problem({:gfold2, _}), do: nil
  defp term_problem({:lam, _, _, _, _}), do: :lambda
  defp term_problem({:appv, _, _}), do: :lambda
  defp term_problem({:fn, _, _}), do: :lambda
  defp term_problem({:loop, _, _, _, _, _, _, _, _}), do: :unsupported

  defp term_problem(t) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.find_value(&term_problem/1)

  defp term_problem(t) when is_list(t), do: Enum.find_value(t, &term_problem/1)
  defp term_problem(_), do: nil

  defp kind_label(:lambda), do: "lambda"
  defp kind_label(:stream), do: "stream"
  defp kind_label(:machine), do: "machine"
  defp kind_label(:erased), do: "erased"
  defp kind_label(:opaque), do: "opaque"
  defp kind_label(:unsupported), do: "unsupported"

  defp build_env(book, funs, used, reprs) do
    # Source order, not map order. OTP 27 and OTP 29 iterate a large map
    # differently, and `Name.claim` gives the first declaration the bare Go
    # name. A later one that camel-cases to the same name gets a numeric suffix.
    data_list = Enum.filter(book, &(Map.get(&1, :kind) == :data))
    data = Map.new(data_list, &{&1.name, &1})

    atoms = Muro.Ast.atoms(book)

    if atoms != [] and Map.has_key?(data, "Atom") do
      {:error, "go: unsupported in Atom"}
    else
      reps = Rep.of_book(book)
      needs = needs_of(funs, data_list, data)

      {runtime, used} = claim_runtime(used)
      {type_go, ctor, tparams, used} = claim_data(data_list, data, used)
      {atom_type, atom_struct, used} = claim_atom_type(atoms, used)
      {fun_go, used} = claim_funs(funs, used)
      {atom_fun, used} = claim_atom_funs(atoms, atom_struct, used)
      {helpers, used} = claim_helpers(used)
      {f32_helpers, used} = claim_f32_helpers(funs, used)

      {repr, used} =
        case reprs do
          {:ok, plans} -> GoRepr.claim(plans, data_list, used)
          :none -> {nil, used}
        end

      {:ok,
       %{
         book: book,
         data: data,
         data_list: data_list,
         reps: reps,
         atoms: atoms,
         funs: funs,
         fun_by: Map.new(funs, &{&1.name, &1}),
         used: used,
         needs: needs,
         helper_used: MapSet.new(),
         runtime: runtime,
         type_go: type_go,
         ctor: ctor,
         tparams: tparams,
         atom_type: atom_type,
         atom_fun: atom_fun,
         fun_go: fun_go,
         helpers: helpers,
         f32_helpers: f32_helpers,
         repr: repr,
         nat_helpers: %{},
         nat_helper_text: "",
         locals: %{},
         local_used: MapSet.new(),
         erased: MapSet.new(),
         src: nil,
         go_fun: nil,
         ret: nil,
         zero: "nil",
         needs_err: false
       }}
    end
  end

  defp claim_runtime(used) do
    names = [
      nat: "MuroNat",
      unit: "MuroUnit",
      pair: "MuroPair",
      opt: "MuroOpt",
      stream: "MuroStream",
      err: "RunError",
      sentinel: "ErrRun"
    ]

    {map, used} =
      Enum.reduce(names, {%{}, used}, fn {key, base}, {map, used} ->
        {chosen, used} = Name.claim(base, used)
        {Map.put(map, key, chosen), used}
      end)

    {map, used}
  end

  defp claim_data(data_list, data, used) do
    Enum.reduce(data_list, {%{}, %{}, %{}, used}, fn d, {type_go, ctor, tparams, used} ->
      {tgo, used} = Name.claim(Go.camel(d.name), used)
      params = claim_tparams(type_params(d))
      {ctor, used} = claim_ctors(data, d, tgo, params, ctor, used)
      {Map.put(type_go, d.name, tgo), ctor, Map.put(tparams, d.name, params), used}
    end)
  end

  defp claim_tparams(srcs) do
    {rows, _} =
      Enum.reduce(srcs, {[], MapSet.new(Go.surface_idents())}, fn src, {rows, used} ->
        base = if src =~ ~r/^[A-Za-z_][A-Za-z0-9_]*$/, do: src, else: Go.camel(src)
        {go, used} = Name.claim(base, used)
        {rows ++ [%{src: src, go: go}], used}
      end)

    rows
  end

  defp claim_ctors(data, d, tgo, params, ctor, used) do
    Enum.reduce(d.ctors, {ctor, used}, fn c, {ctor, used} ->
      {sname, used} = Name.claim(tgo <> Go.camel(c.name), used)
      {fname, used} = Name.claim(Go.camel(c.name), used)
      fields = ctor_fields(data, c, params, tgo)
      info = %{struct: sname, fun: fname, fields: fields, data: d.name, ctor: c.name}
      {Map.put(ctor, {d.name, c.name}, info), used}
    end)
  end

  # `data` is the book's data map, so a field whose type is that data
  # (a recursive `Tree`) stays `{:data, name}` rather than `:opaque`.
  defp ctor_fields(data, ctor, params, tgo) do
    subst = Map.new(params, fn %{src: src, go: go} -> {src, {:tparam, go}} end)
    marker = "is" <> tgo

    ctor.type
    |> telescope()
    |> Enum.with_index()
    |> Enum.reduce({[], MapSet.new(Go.surface_idents() ++ [marker])}, fn
      {{q, _ast, _x}, _i}, {fields, used} when q == :erased ->
        {fields, used}

      {{q, ast, x}, i}, {fields, used} ->
        if IR.erased_qty?(q) do
          {fields, used}
        else
          base = field_base(x, length(fields))
          {go, used} = Name.claim(base, used)
          lay = subst_layout(%{data: data, tparams: %{}}, ast, subst)
          field = %{go: go, ast: ast, lay: lay, index: i}
          {fields ++ [field], used}
        end
    end)
    |> elem(0)
  end

  defp field_base(name, i) when name in [nil, "_", ""], do: "F#{i}"

  defp field_base(name, i) do
    cond do
      name =~ ~r/^[A-Za-z][A-Za-z0-9_]*$/ ->
        {first, rest} = String.split_at(name, 1)
        String.upcase(first) <> rest

      true ->
        camel = Go.camel(name)
        if camel in ["X", "_"], do: "F#{i}", else: camel
    end
  end

  defp claim_atom_type([], used), do: {nil, %{}, used}

  defp claim_atom_type(atoms, used) do
    {tgo, used} = Name.claim("Atom", used)

    {structs, used} =
      Enum.reduce(atoms, {%{}, used}, fn name, {map, used} ->
        {sname, used} = Name.claim(tgo <> Go.camel(name), used)
        {Map.put(map, name, sname), used}
      end)

    {tgo, structs, used}
  end

  defp claim_funs(funs, used) do
    Enum.reduce(funs, {%{}, used}, fn fun, {map, used} ->
      base =
        if Map.get(fun, :export, true) == false,
          do: "muro" <> Go.camel(fun.name),
          else: Go.camel(fun.name)

      {go, used} = Name.claim(base, used)
      {Map.put(map, fun.name, go), used}
    end)
  end

  defp claim_atom_funs(atoms, structs, used) do
    Enum.reduce(atoms, {%{}, used}, fn name, {map, used} ->
      {fname, used} = Name.claim(Go.camel(name), used)
      {Map.put(map, name, %{struct: Map.fetch!(structs, name), fun: fname}), used}
    end)
  end

  defp claim_helpers(used) do
    Enum.reduce(@helper_keys, {%{}, used}, fn key, {map, used} ->
      {go, used} = Name.claim(helper_base(key), used)
      {Map.put(map, key, go), used}
    end)
  end

  defp claim_f32_helpers(funs, used) do
    if Muro.Emit.Gfold2.any_f32_in_funs?(funs) do
      Enum.reduce(@f32_helper_keys, {%{}, used}, fn {key, base}, {map, used} ->
        {go, used} = Name.claim(base, used)
        {Map.put(map, key, go), used}
      end)
    else
      {%{}, used}
    end
  end

  defp helper_base(:nat_lit), do: "muroNatLit"
  defp helper_base(:bsub), do: "muroBSub"
  defp helper_base(:bget), do: "muroBGet"
  defp helper_base(:btil), do: "muroBTil"
  defp helper_base(:baft), do: "muroBAft"
  defp helper_base(:bcat), do: "muroBCat"

  defp helper_base(key) do
    "muro" <>
      (key
       |> Atom.to_string()
       |> String.split("_")
       |> Enum.map_join(&Macro.camelize/1))
  end

  defp scan_data(env) do
    Enum.reduce_while(env.data_list, :ok, fn d, :ok ->
      bad =
        Enum.find_value(d.ctors, fn c ->
          info = Map.fetch!(env.ctor, {d.name, c.name})

          Enum.find_value(info.fields, fn field ->
            lay_problem(field.lay)
          end)
        end)

      if bad, do: {:halt, {:error, "go: #{kind_label(bad)} in #{d.name}"}}, else: {:cont, :ok}
    end)
  end

  defp needs_of(funs, data_list, data) do
    acc = MapSet.new()

    acc =
      Enum.reduce(funs, acc, fn fun, acc -> walk_needs(fun.ret, walk_needs(fun.body, acc)) end)

    acc =
      Enum.reduce(funs, acc, fn fun, acc ->
        Enum.reduce(fun.params, acc, fn p, a -> walk_needs(IR.param_lay(p), a) end)
      end)

    Enum.reduce(data_list, acc, fn d, acc ->
      Enum.reduce(d.ctors, acc, fn c, acc ->
        Enum.reduce(telescope(c.type), acc, fn {_q, ast, _x}, acc ->
          walk_needs(subst_layout(%{data: data, tparams: %{}}, ast, %{}), acc)
        end)
      end)
    end)
  end

  defp walk_needs({:gfold2, plan}, acc) do
    acc = MapSet.put(acc, :nat)

    if Muro.Emit.Gfold2.plan_uses_f32?(plan) do
      MapSet.put(acc, {:pkg, "math"})
    else
      acc
    end
  end

  defp walk_needs(:nat, acc), do: MapSet.put(acc, :nat)
  defp walk_needs(:unit, acc), do: MapSet.put(acc, :unit)
  defp walk_needs(:ze, acc), do: MapSet.put(acc, :nat)
  defp walk_needs(:tt, acc), do: MapSet.put(acc, :unit)
  defp walk_needs({:pair, a, b}, acc), do: walk_needs(b, walk_needs(a, MapSet.put(acc, :pair)))
  defp walk_needs({:opt, p}, acc), do: walk_needs(p, MapSet.put(acc, :opt))

  defp walk_needs({:stream, a}, acc) when not is_list(a),
    do: walk_needs(a, stream_needs(acc))

  defp walk_needs({:stream, seed, caps, step}, acc) when is_list(caps) and is_binary(step) do
    acc = stream_needs(walk_needs(seed, acc))
    Enum.reduce(caps, acc, fn {_name, tm}, acc -> walk_needs(tm, acc) end)
  end

  defp walk_needs({:uncons, e}, acc), do: walk_needs(e, stream_needs(acc))
  defp walk_needs({:slen, _}, acc), do: acc |> MapSet.put(:nat) |> MapSet.put(:utf8)
  defp walk_needs(t, acc) when is_tuple(t), do: Enum.reduce(Tuple.to_list(t), acc, &walk_needs/2)
  defp walk_needs(t, acc) when is_list(t), do: Enum.reduce(t, acc, &walk_needs/2)
  defp walk_needs(_, acc), do: acc

  defp stream_needs(acc), do: acc |> MapSet.put(:stream) |> MapSet.put(:pair)

  defp emit(env) do
    env = install_nat_helpers(env)

    case emit_funs(env, env.funs, []) do
      {:error, msg} ->
        {:error, msg}

      {:ok, env, funs} ->
        {repr_src, pkgs} =
          case env.repr do
            nil -> {"", []}
            claims -> GoRepr.render(env, claims)
          end

        env =
          if repr_src != "" and String.contains?(repr_src, env.runtime.nat),
            do: %{env | needs: MapSet.put(env.needs, :nat)},
            else: env

        f32_src =
          if map_size(env.f32_helpers) > 0, do: f32_runtime_go(env.f32_helpers), else: ""

        src =
          [
            section_comment(),
            runtime_src(env),
            f32_src,
            data_src(env),
            atom_src(env),
            env.nat_helper_text,
            helpers_src(env),
            Enum.join(funs, "\n"),
            repr_src
          ]
          |> Enum.reject(&(&1 == ""))
          |> Enum.join("\n")

        needs =
          env.needs
          |> maybe_need(:big, MapSet.member?(env.needs, :nat) or big_helper?(env))
          |> maybe_need(:utf8, MapSet.member?(env.needs, :utf8))
          |> maybe_need({:pkg, "math"}, f32_src != "")
          |> MapSet.union(MapSet.new(pkgs, &{:pkg, &1}))

        {:ok, src, needs}
    end
  end

  @doc false
  def type_of(env, lay), do: go_type(env, lay)

  @doc false
  def inst(env, name, args, lay), do: norm_lay(instantiate(env, name, args, lay))

  defp maybe_need(needs, _flag, false), do: needs
  defp maybe_need(needs, flag, true), do: MapSet.put(needs, flag)

  defp big_helper?(env) do
    Enum.any?(env.helper_used, fn key ->
      key in [
        :nat_lit,
        :of_u8,
        :of_u32,
        :of_u64,
        :of_i64,
        :ton_u8,
        :ton_u32,
        :ton_u64,
        :ton_i64,
        :shl_u8,
        :shl_u32,
        :shl_u64,
        :shl_i64,
        :shr_u8,
        :shr_u32,
        :shr_u64,
        :shr_i64,
        :cmul_i64
      ]
    end)
  end

  defp section_comment do
    """
    // Run functions and data.
    // A data type is a sealed interface. A nil interface is RunError.
    // Nat is a non-negative *big.Int. Opt is a struct, so none is not nil.
    // A Nat nested in data, a pair, or an Opt is checked on entry.
    // A run returns the value and an error.
    """
  end

  defp emit_funs(env, [], acc), do: {:ok, env, Enum.reverse(acc)}

  defp emit_funs(env, [fun | rest], acc) do
    case emit_fun(env, fun) do
      {:ok, env, src} -> emit_funs(env, rest, [src | acc])
      {:error, _} = err -> err
    end
  end

  defp emit_fun(env, fun) do
    go = Map.fetch!(env.fun_go, fun.name)
    zero = zero_expr(env, fun.ret)

    local_used =
      env.used
      |> MapSet.put("err")
      |> then(fn u ->
        case fun.body do
          {:gfold2, plan} ->
            u = MapSet.put(u, "big")
            if Muro.Emit.Gfold2.plan_uses_f32?(plan), do: MapSet.put(u, "math"), else: u

          _ ->
            u
        end
      end)

    env = %{
      env
      | src: fun.name,
        go_fun: go,
        ret: fun.ret,
        zero: zero,
        locals: %{},
        erased: MapSet.new(),
        needs_err: false,
        local_used: local_used
    }

    {env, guards} = bind_params(env, fun.params, fun.body)

    case fun.body do
      {:gfold2, plan} ->
        emit_gfold2_go(env, fun, go, guards, plan)

      _ ->
        case go_nat(env, fun) do
          {:ok, lines} ->
            {:ok, %{env | src: nil}, fun_text(fun, go, env, guards ++ lines)}

          :error ->
            emit_fun_body(env, fun, go, guards)
        end
    end
  end

  defp emit_fun_body(env, fun, go, guards) do
    case emit_term(env, fun.body, fun.ret, 1) do
      {:error, msg} ->
        {:error, msg}

      {:ok, env, part} ->
        err = if env.needs_err, do: [{1, "var err error"}], else: []
        tail = if part.result == :halt, do: [], else: [{1, "return #{part.result}, nil"}]
        lines = guards ++ err ++ part.lines ++ tail
        {:ok, %{env | src: nil}, fun_text(fun, go, env, lines)}
    end
  end

  # Library Nat arithmetic is `math/big`. The parameter guards above
  # already copied each Nat, so these calls do not write the caller's
  # pointer. A zero divisor is 0.
  defp go_nat(env, fun) do
    if Map.get(fun, :generated, false) do
      :error
    else
      case Muro.Emit.NatPrim.op_of(fun.name, env.book) do
        {:ok, op} -> go_nat_lines(env, fun, op)
        :error -> :error
      end
    end
  end

  defp go_nat_lines(env, fun, op) do
    names =
      Enum.map(fun.params, fn p ->
        Map.fetch!(env.locals, IR.param_name(p)).go
      end)

    case go_nat_op(env, op, names) do
      :error -> :error
      lines -> {:ok, lines}
    end
  end

  defp go_nat_op(_env, :pred, [a]) do
    [
      {1, "r := new(big.Int).Sub(#{a}, big.NewInt(1))"},
      {1, "if r.Sign() < 0 {"},
      {2, "return big.NewInt(0), nil"},
      {1, "}"},
      {1, "return r, nil"}
    ]
  end

  defp go_nat_op(_env, :plus, [a, b]),
    do: [{1, "return new(big.Int).Add(#{a}, #{b}), nil"}]

  defp go_nat_op(_env, :times, [a, b]),
    do: [{1, "return new(big.Int).Mul(#{a}, #{b}), nil"}]

  defp go_nat_op(_env, :max, [a, b]) do
    [
      {1, "if #{a}.Cmp(#{b}) >= 0 {"},
      {2, "return #{a}, nil"},
      {1, "}"},
      {1, "return #{b}, nil"}
    ]
  end

  defp go_nat_op(_env, :min, [a, b]) do
    [
      {1, "if #{a}.Cmp(#{b}) <= 0 {"},
      {2, "return #{a}, nil"},
      {1, "}"},
      {1, "return #{b}, nil"}
    ]
  end

  defp go_nat_op(_env, :minus, [a, b]) do
    [
      {1, "if #{a}.Cmp(#{b}) < 0 {"},
      {2, "return big.NewInt(0), nil"},
      {1, "}"},
      {1, "return new(big.Int).Sub(#{a}, #{b}), nil"}
    ]
  end

  defp go_nat_op(_env, :quot, [a, b]) do
    [
      {1, "if #{b}.Sign() == 0 {"},
      {2, "return big.NewInt(0), nil"},
      {1, "}"},
      {1, "return new(big.Int).Quo(#{a}, #{b}), nil"}
    ]
  end

  defp go_nat_op(_env, :rem, [a, b]) do
    [
      {1, "if #{b}.Sign() == 0 {"},
      {2, "return big.NewInt(0), nil"},
      {1, "}"},
      {1, "return new(big.Int).Rem(#{a}, #{b}), nil"}
    ]
  end

  defp go_nat_op(env, :compare, [a, b]) do
    with {:ok, lt} <- go_ctor(env, "lt"),
         {:ok, eq} <- go_ctor(env, "eq"),
         {:ok, gt} <- go_ctor(env, "gt") do
      [
        {1, "switch #{a}.Cmp(#{b}) {"},
        {1, "case -1:"},
        {2, "return #{lt}, nil"},
        {1, "case 0:"},
        {2, "return #{eq}, nil"},
        {1, "default:"},
        {2, "return #{gt}, nil"},
        {1, "}"}
      ]
    else
      :error -> :error
    end
  end

  defp go_nat_op(_env, _op, _names), do: :error

  defp go_ctor(env, cname) do
    case Map.get(env.ctor, {"Ordering", cname}) do
      %{fun: fun} -> {:ok, "#{fun}()"}
      _ -> :error
    end
  end

  defp fun_text(fun, go, env, lines) do
    param_gos = Map.get(env, :param_gos)

    params =
      if is_list(param_gos) and length(param_gos) == length(fun.params) do
        fun.params
        |> Enum.zip(param_gos)
        |> Enum.map_join(", ", fn {p, g} -> "#{g} #{go_type(env, IR.param_lay(p))}" end)
      else
        Enum.map_join(fun.params, ", ", fn p ->
          src = IR.param_name(p)
          %{go: g} = Map.fetch!(env.locals, src)
          "#{g} #{go_type(env, IR.param_lay(p))}"
        end)
      end

    note =
      if Map.get(fun, :export, true) == false do
        "// #{go} is run #{fun.name}. It is not exported."
      else
        "// #{go} is run #{fun.name}."
      end

    body = Enum.map_join(lines, "\n", fn {ind, text} -> String.duplicate("\t", ind) <> text end)

    """
    #{note}
    func #{go}(#{params}) (#{go_type(env, fun.ret)}, error) {
    #{body}
    }
    """
  end

  defp bind_params(env, params, body) do
    {env, guards, pgos} =
      Enum.reduce(params, {env, [], []}, fn p, {env, guards, pgos} ->
        src = IR.param_name(p)
        lay = IR.param_lay(p)
        go = param_go(env, src, lay, body)
        {go, env} = put_param(env, src, go, lay)
        {env, guards ++ param_guard(env, go, lay), [go | pgos]}
      end)

    {Map.put(env, :param_gos, Enum.reverse(pgos)), guards}
  end

  # An unused `_` is Go's blank identifier. A nat or a data value still
  # needs a name, because the guard reads it. A `_` the body uses is a
  # real name too: Go's blank identifier cannot be read.
  defp param_go(env, "_", lay, body) do
    if free?("_", body) or guard_lay?(env, lay), do: "blank", else: "_"
  end

  defp param_go(env, src, _lay, _body) do
    base =
      cond do
        src =~ ~r/^[A-Za-z_][A-Za-z0-9_]*$/ and src not in Go.surface_idents() and src != "err" ->
          src

        true ->
          Go.camel(src)
      end

    {go, _} = Name.claim(base, env.local_used)
    go
  end

  defp guard_lay?(env, lay) do
    case norm_lay(lay) do
      {:data, _, _} -> true
      _ -> contains_nat?(env, lay)
    end
  end

  defp put_param(env, src, go, lay) do
    {go, used} =
      if go == "_" do
        {"_", env.local_used}
      else
        Name.claim(go, env.local_used)
      end

    env = %{
      env
      | local_used: used,
        locals: Map.put(env.locals, src, %{go: go, lay: lay})
    }

    {go, env}
  end

  # One check at the boundary. A top-level Nat is copied so later
  # arithmetic does not write the caller's pointer. A nested Nat is
  # only read: `suc` allocates, and it does not touch a nil.
  defp param_guard(_env, "_", _lay), do: []

  defp param_guard(env, go, lay) do
    tag =
      case norm_lay(lay) do
        {:data, _, _} -> tag_guard(env, go)
        _ -> []
      end

    copy =
      if norm_lay(lay) == :nat do
        [{1, "#{go} = new(big.Int).Set(#{go})"}]
      else
        []
      end

    tag ++ nat_check_lines(env, go, lay, 1, :run) ++ copy
  end

  defp tag_guard(env, go) do
    [
      {1, "if #{go} == nil {"},
      {2,
       "return #{env.zero}, &#{env.runtime.err}{Def: #{quote_go(env.go_fun)}, Reason: \"tag\"}"},
      {1, "}"}
    ]
  end

  defp norm_lay({:data, name}), do: {:data, name, []}
  defp norm_lay({:data, name, args}) when is_list(args), do: {:data, name, args}
  defp norm_lay(other), do: other

  defp contains_nat?(env, lay), do: contains_nat?(env, lay, MapSet.new())

  defp contains_nat?(env, lay, seen) do
    case norm_lay(lay) do
      :nat ->
        true

      {:pair, a, b} ->
        contains_nat?(env, a, seen) or contains_nat?(env, b, seen)

      {:opt, p} ->
        contains_nat?(env, p, seen)

      {:data, name, _args} = key ->
        cond do
          MapSet.member?(seen, key) ->
            false

          not Map.has_key?(env.data, name) ->
            false

          true ->
            seen = MapSet.put(seen, key)
            Enum.any?(field_lays(env, key), &contains_nat?(env, &1, seen))
        end

      _ ->
        false
    end
  end

  # Instantiated field layouts of every constructor. A missing data
  # name has none. Type-parameter fields are the arguments of this
  # instantiation; a parameter with no argument stays opaque.
  defp field_lays(env, {:data, name, args}) do
    case Map.get(env.data, name) do
      nil ->
        []

      d ->
        Enum.flat_map(d.ctors, fn c ->
          info = Map.fetch!(env.ctor, {name, c.name})
          Enum.map(info.fields, &instantiate(env, name, args, &1.lay))
        end)
    end
  end

  defp instantiate(env, name, args, lay) do
    params = Map.get(env.tparams, name, [])
    n = length(params)
    inst = args |> pad_opaque(n) |> Enum.take(n)
    subst = Map.new(Enum.zip(params, inst), fn {%{go: go}, arg} -> {go, arg} end)
    apply_inst(subst, lay)
  end

  defp apply_inst(subst, lay) do
    case norm_lay(lay) do
      {:tparam, go} ->
        subst |> Map.get(go, {:tparam, go}) |> norm_lay()

      {:pair, a, b} ->
        {:pair, apply_inst(subst, a), apply_inst(subst, b)}

      {:opt, p} ->
        {:opt, apply_inst(subst, p)}

      {:data, name, args} ->
        {:data, name, Enum.map(args, &apply_inst(subst, &1))}

      other ->
        other
    end
  end

  # Data instantiations that contain a Nat, parents before the fields
  # that mention them. A pair and an Opt are inlined at the check, so
  # they are not keys. The same key is recorded once.
  defp collect_keys(env, lay, acc) do
    lay = norm_lay(lay)

    if contains_nat?(env, lay) do
      case lay do
        {:pair, a, b} ->
          collect_keys(env, b, collect_keys(env, a, acc))

        {:opt, p} ->
          collect_keys(env, p, acc)

        {:data, _, _} = key ->
          if key in acc do
            acc
          else
            Enum.reduce(field_lays(env, key), acc ++ [key], &collect_keys(env, &1, &2))
          end

        _ ->
          acc
      end
    else
      acc
    end
  end

  defp install_nat_helpers(env) do
    keys =
      env.funs
      |> Enum.flat_map(fn fun ->
        Enum.reduce(fun.params, [], fn p, acc ->
          collect_keys(env, IR.param_lay(p), acc)
        end)
      end)
      |> Enum.uniq()

    {map, used} =
      Enum.reduce(keys, {%{}, env.used}, fn lay, {map, used} ->
        {name, used} = Name.claim("muroNat" <> nat_suffix(env, lay), used)
        {Map.put(map, lay, name), used}
      end)

    env = %{env | nat_helpers: map, used: used}
    text = Enum.map_join(keys, "\n", &nat_helper_src(env, &1))
    %{env | nat_helper_text: text}
  end

  defp nat_suffix(env, lay) do
    env |> go_type(lay) |> String.replace(~r/[^A-Za-z0-9]/, "")
  end

  defp nat_check_lines(env, expr, lay, ind, mode) do
    lay = norm_lay(lay)

    if contains_nat?(env, lay) do
      case lay do
        :nat ->
          [
            {ind, "if #{expr} == nil || #{expr}.Sign() < 0 {"},
            {ind + 1, nat_fail(env, mode)},
            {ind, "}"}
          ]

        {:pair, a, b} ->
          nat_check_lines(env, "#{expr}.Fst", a, ind, mode) ++
            nat_check_lines(env, "#{expr}.Snd", b, ind, mode)

        {:opt, p} ->
          inner = nat_check_lines(env, "#{expr}.Val", p, ind + 1, mode)

          if inner == [] do
            []
          else
            [{ind, "if #{expr}.Ok {"}] ++ inner ++ [{ind, "}"}]
          end

        {:data, _, _} = key ->
          helper = Map.fetch!(env.nat_helpers, key)

          [
            {ind, "if !#{helper}(#{expr}) {"},
            {ind + 1, nat_fail(env, mode)},
            {ind, "}"}
          ]

        _ ->
          []
      end
    else
      []
    end
  end

  defp nat_fail(_env, :bool), do: "return false"

  defp nat_fail(env, :run) do
    "return #{env.zero}, &#{env.runtime.err}{Def: #{quote_go(env.go_fun)}, Reason: \"nat\"}"
  end

  # True means every Nat inside the value is a non-nil, non-negative
  # integer. A nil interface has no Nat, so it is true; the run's own
  # tag guard already refused a nil parameter. `none` does not read Val.
  defp nat_helper_src(env, {:data, name, args} = lay) do
    fun = Map.fetch!(env.nat_helpers, lay)
    go = go_type(env, lay)
    d = Map.fetch!(env.data, name)
    subst = inst_subst(env, name, args)

    cases =
      Enum.flat_map(d.ctors, fn c ->
        info = Map.fetch!(env.ctor, {name, c.name})

        fields =
          Enum.flat_map(info.fields, fn f ->
            nat_check_lines(env, "x.#{f.go}", instantiate(env, name, args, f.lay), 2, :bool)
          end)

        [{1, "case #{info.struct}#{type_arg_text(env, name, subst)}:"}] ++
          fields ++ [{2, "return true"}]
      end)

    uses_x = Enum.any?(cases, fn {_ind, text} -> String.contains?(text, "x.") end)
    switch = if uses_x, do: "switch x := v.(type) {", else: "switch v.(type) {"

    lines =
      [{1, switch}] ++
        cases ++
        [{1, "default:"}, {2, "return true"}, {1, "}"}]

    body = Enum.map_join(lines, "\n", fn {ind, text} -> String.duplicate("\t", ind) <> text end)

    """
    // #{fun} reports whether every Nat inside a #{go} is present and non-negative.
    func #{fun}(v #{go}) bool {
    #{body}
    }
    """
  end

  defp inst_subst(env, name, args) do
    params = Map.get(env.tparams, name, [])
    n = length(params)
    inst = args |> pad_opaque(n) |> Enum.take(n)
    Map.new(Enum.zip(params, inst), fn {%{src: src}, arg} -> {src, arg} end)
  end

  defp emit_term(env, tm, expect, ind) do
    case tm do
      :ze ->
        {env, expr} = nat_lit(env, 0)
        pure(env, expr, :nat)

      {:nat, n} when is_integer(n) and n >= 0 ->
        {env, expr} = nat_lit(env, n)
        pure(env, expr, :nat)

      {:su, u} ->
        with {:ok, env, p} <- emit_term(env, u, :nat, ind) do
          cont(env, p, "new(big.Int).Add(#{p.result}, big.NewInt(1))", :nat)
        end

      :tt ->
        pure(mark(env, :unit), "#{env.runtime.unit}{}", :unit)

      :abort ->
        {:ok, env, halt(ind, abort_lines(env, ind))}

      {:var, name} ->
        emit_var(env, name)

      {:call, name, args} ->
        emit_call(env, name, args, expect, ind)

      {:con, "Atom", name, []} ->
        emit_atom(env, name)

      {:con, dname, cname, args} ->
        emit_con(env, dname, cname, args, expect, ind)

      {:pair, a, b} ->
        emit_pair(env, a, b, expect, ind)

      {:let, name, :erased, _, _, body} ->
        emit_term(%{env | erased: MapSet.put(env.erased, name)}, body, expect, ind)

      {:let, name, lay, _, val, body} ->
        emit_let(env, name, lay, val, body, expect, ind)

      {:letp, a, b, e, body} ->
        emit_letp(env, a, b, e, body, expect, ind)

      {:match, scrut, kind, arms} ->
        emit_match(env, scrut, kind, arms, expect, ind)

      {:wrd, k, op, args} ->
        emit_wrd(env, k, op, args, expect, ind)

      {:f32, op, _} ->
        {:error, Muro.Emit.F32Refuse.line(:go, {env.src || "run", op})}

      {:str, bin} when is_binary(bin) ->
        pure(env, go_string(bin), :string)

      {:scat, a, b} ->
        emit_op2(env, a, b, :string, :string, ind, fn x, y -> "#{x} + #{y}" end, :string)

      {:slen, a} ->
        with {:ok, env, p} <- emit_term(env, a, :string, ind) do
          env = mark(env, :nat) |> mark(:utf8)
          cont(env, p, "big.NewInt(int64(utf8.RuneCountInString(#{p.result})))", :nat)
        end

      {:seq, a, b} ->
        emit_op2(env, a, b, :string, :string, ind, fn x, y -> "#{x} == #{y}" end, :wbool)

      {:byt, bin} when is_binary(bin) ->
        pure(env, go_bytes(bin), :slice)

      {:bcat, a, b} ->
        emit_bcat(env, a, b, ind)

      {:blen, a} ->
        with {:ok, env, p} <- emit_term(env, a, :slice, ind) do
          cont(env, p, "uint64(len(#{p.result}))", :u64)
        end

      {:beq, a, b} ->
        emit_op2(
          env,
          a,
          b,
          :slice,
          :slice,
          ind,
          fn x, y -> "string(#{x}) == string(#{y})" end,
          :wbool
        )

      {:bsub, s, off, len} ->
        emit_bcall(env, :bsub, [s, off, len], [:slice, :u64, :u64], ind, :slice)

      {:bget, s, i} ->
        emit_bcall(env, :bget, [s, i], [:slice, :u64], ind, {:opt, :u8})

      {:btil, s, b} ->
        emit_bcall(env, :btil, [s, b], [:slice, :u8], ind, :slice)

      {:baft, s, b} ->
        emit_bcall(env, :baft, [s, b], [:slice, :u8], ind, :slice)

      {:sbytes, s} ->
        with {:ok, env, p} <- emit_term(env, s, :string, ind) do
          cont(env, p, "[]byte(#{p.result})", :slice)
        end

      {:bunc, s} ->
        emit_bunc(env, s, expect, ind)

      {:bfold, step, caps, z, s} ->
        emit_bfold(env, step, caps, z, s, expect, ind)

      {:stream, seed, caps, step_name} when is_list(caps) and is_binary(step_name) ->
        emit_stream(env, seed, caps, step_name, expect, ind)

      {:uncons, e} ->
        emit_uncons(env, e, ind)

      _ ->
        {:error, refuse(env, :unsupported)}
    end
  end

  # The step is an ordinary generated run. The closure calls it and
  # returns its error. Each cap is bound to a fresh local before the
  # closure is built, so the closure holds the value at construction
  # and a later write of the binder does not change it. A Nat seed is
  # checked by the step.
  defp emit_stream(env, seed, caps, step_name, expect, ind) do
    case Map.get(env.fun_by, step_name) do
      %{ret: {:pair, _, _}} = step ->
        cap_tms = Enum.map(caps, fn {_name, tm} -> tm end)
        {cap_ps, seed_ps} = Enum.split(step.params, length(cap_tms))
        cap_lays = Enum.map(cap_ps, &IR.param_lay/1)

        seed_lay =
          case seed_ps do
            [p] -> IR.param_lay(p)
            _ -> nil
          end

        with {:ok, env, spart} <- emit_term(env, seed, seed_lay, ind),
             {:ok, env, cparts} <- emit_args(env, cap_tms, cap_lays, ind) do
          if spart.result == :halt or halted?(cparts) do
            {:ok, env, halt_part([spart | cparts])}
          else
            build_stream(env, step, step_name, spart, cparts, seed_lay, expect, ind)
          end
        end

      _ ->
        {:error, refuse(env, :unsupported)}
    end
  end

  defp build_stream(env, step, step_name, spart, cparts, seed_lay, expect, ind) do
    elem =
      case expect do
        {:stream, e} ->
          e

        _ ->
          case step.ret do
            {:pair, e, _} -> e
            _ -> :opaque
          end
      end

    env =
      env
      |> mark(:stream)
      |> mark_lay(elem)
      |> mark_lay(seed_lay)

    {tmp, env} = fresh(env, "s")
    {seed_src, env, seed_lines} = as_name(env, spart, ind)
    {env, cap_lines, cparts} = snapshot_caps(env, cparts, ind)
    go = Map.fetch!(env.fun_go, step_name)
    sty = go_type(env, {:stream, elem})
    pty = stream_pair_type(env, elem)
    {param, inner, env} = stream_closure(env, go, cparts, seed_lay, pty, ind + 2)

    lines =
      seed_lines ++
        cap_lines ++
        [
          {ind, "#{tmp} := #{sty}{"},
          {ind + 1, "seed: #{seed_src},"},
          {ind + 1, "step: func(#{param} any) (#{pty}, error) {"}
        ] ++ inner ++ [{ind + 1, "},"}, {ind, "}"}]

    {:ok, env, %{lines: lines, result: tmp, lay: {:stream, elem}}}
  end

  # A `{:var, _}` cap would otherwise close over the binder by
  # reference, unlike the C environment snapshot and the Rust
  # let-before-move. Every cap is copied into a claimed local here,
  # before the closure text mentions it.
  defp snapshot_caps(env, cparts, ind) do
    Enum.reduce(cparts, {env, [], []}, fn part, {env, lines, snaps} ->
      {name, env} = fresh(env, "c")
      snap = %{part | lines: [], result: name}
      {env, lines ++ part.lines ++ [{ind, "#{name} := #{part.result}"}], snaps ++ [snap]}
    end)
  end

  defp stream_closure(env, go, cparts, seed_lay, pty, ind) do
    {pair, env} = fresh(env, "stepPair")
    {errn, env} = fresh(env, "stepErr")
    {z, env} = fresh(env, "zero")
    {param, seed_arg, prep, env} = seed_bind(env, go, seed_lay, pty, z, ind)
    args = Enum.map_join(Enum.map(cparts, & &1.result) ++ seed_arg, ", ", & &1)

    lines =
      prep ++
        [
          {ind, "#{pair}, #{errn} := #{go}(#{args})"},
          {ind, "if #{errn} != nil {"},
          {ind + 1, "var #{z} #{pty}"},
          {ind + 1, "return #{z}, #{errn}"},
          {ind, "}"},
          {ind, "return #{pty}{Fst: #{pair}.Fst, Snd: #{pair}.Snd}, nil"}
        ]

    {param, lines, env}
  end

  defp seed_bind(env, _go, nil, _pty, _z, _ind), do: {"_", [], [], env}

  defp seed_bind(env, go, lay, pty, z, ind) do
    {param, env} = fresh(env, "seed")
    gty = go_type(env, lay)

    if gty == "any" do
      {param, [param], [], env}
    else
      {got, env} = fresh(env, "got")
      {okn, env} = fresh(env, "ok")
      reason = if(lay == :nat or contains_nat?(env, lay), do: "nat", else: "stream")

      prep = [
        {ind, "#{got}, #{okn} := #{param}.(#{gty})"},
        {ind, "if !#{okn} {"},
        {ind + 1, "var #{z} #{pty}"},
        {ind + 1,
         "return #{z}, &#{env.runtime.err}{Def: #{quote_go(go)}, Reason: #{quote_go(reason)}}"},
        {ind, "}"}
      ]

      {param, [got], prep, env}
    end
  end

  defp stream_pair_type(env, elem),
    do: "#{env.runtime.pair}[#{go_type(env, elem)}, any]"

  defp emit_uncons(env, e, ind) do
    with {:ok, env, p} <- emit_term(env, e, nil, ind) do
      case p do
        %{result: :halt} ->
          {:ok, env, p}

        %{lay: {:stream, elem}} ->
          {src, env, lines} = as_name(env, p, ind)
          lay = {:pair, elem, {:stream, elem}}

          env =
            env
            |> mark(:stream)
            |> mark_lay(elem)

          {tmp, env} = fresh(env, "u")
          pty = go_type(env, lay)

          more = [
            {ind, "var #{tmp} #{pty}"},
            {ind, "#{tmp}, err = #{src}.Uncons()"},
            {ind, "if err != nil {"},
            {ind + 1, "return #{env.zero}, err"},
            {ind, "}"}
          ]

          {:ok, %{env | needs_err: true}, %{lines: lines ++ more, result: tmp, lay: lay}}

        _ ->
          {:error, refuse(env, :unsupported)}
      end
    end
  end

  defp emit_var(env, name) do
    cond do
      MapSet.member?(env.erased, name) ->
        {:error, refuse(env, :erased)}

      local = Map.get(env.locals, name) ->
        pure(env, local.go, local.lay)

      true ->
        {:error, refuse(env, :unsupported)}
    end
  end

  defp emit_call(env, name, args, _expect, ind) do
    fun = Map.get(env.fun_by, name)

    if fun == nil do
      {:error, refuse(env, :unsupported)}
    else
      lays = Enum.map(fun.params, &IR.param_lay/1)

      with {:ok, env, parts} <- emit_args(env, args, lays, ind) do
        if halted?(parts) do
          {:ok, env, halt_part(parts)}
        else
          {tmp, env} = fresh(env, "v")
          ret = fun.ret
          lines = Enum.flat_map(parts, & &1.lines)
          args_s = Enum.map_join(parts, ", ", & &1.result)
          go = Map.fetch!(env.fun_go, name)

          more = [
            {ind, "var #{tmp} #{go_type(env, ret)}"},
            {ind, "#{tmp}, err = #{go}(#{args_s})"},
            {ind, "if err != nil {"},
            {ind + 1, "return #{env.zero}, err"},
            {ind, "}"}
          ]

          {:ok, %{env | needs_err: true}, %{lines: lines ++ more, result: tmp, lay: ret}}
        end
      end
    end
  end

  defp emit_atom(env, name) do
    case Map.get(env.atom_fun, name) do
      nil -> {:error, refuse(env, :unsupported)}
      %{fun: fname} -> pure(env, "#{fname}()", {:data, "Atom"})
    end
  end

  defp emit_con(env, dname, cname, args, expect, ind) do
    info = Map.get(env.ctor, {dname, cname})

    if info == nil do
      {:error, refuse(env, :unsupported)}
    else
      subst = con_subst(env, dname, info, args, expect)
      field_lays = Enum.map(info.fields, fn f -> subst_layout(env, f.ast, subst) end)

      with {:ok, env, parts} <- emit_args(env, args, field_lays, ind) do
        if halted?(parts) do
          {:ok, env, halt_part(parts)}
        else
          lines = Enum.flat_map(parts, & &1.lines)
          targs = type_arg_text(env, dname, subst)
          call = "#{info.fun}#{targs}(#{Enum.map_join(parts, ", ", & &1.result)})"
          lay = data_lay(dname, env, subst)
          {:ok, env, %{lines: lines, result: call, lay: lay}}
        end
      end
    end
  end

  defp con_subst(env, dname, info, args, expect) do
    params = Map.get(env.tparams, dname, [])

    inferred =
      Enum.zip(info.fields, Enum.map(args, &lay_tm(env, &1)))
      |> Enum.reduce(%{}, fn {field, lay}, subst ->
        unify(subst, field.ast, lay, Enum.map(params, & &1.src))
      end)

    expected = expect_subst(env, dname, expect)
    # The expected instantiation wins, including `:opaque`, so a
    # constructor passed where `Maybe[any]` is required is `Just[any]`.
    Map.merge(inferred, expected, fn _k, _inf, exp -> exp end)
  end

  defp expect_subst(env, dname, {:data, dname, args}) do
    params = Map.get(env.tparams, dname, [])
    Enum.zip(params, args) |> Map.new(fn {%{src: src}, lay} -> {src, lay} end)
  end

  defp expect_subst(_env, _dname, _), do: %{}

  defp type_arg_text(env, dname, subst) do
    params = Map.get(env.tparams, dname, [])

    if params == [] do
      ""
    else
      inst =
        Enum.map_join(params, ", ", fn %{src: src} ->
          go_type(env, Map.get(subst, src, :opaque))
        end)

      "[#{inst}]"
    end
  end

  defp data_lay(dname, env, subst) do
    params = Map.get(env.tparams, dname, [])

    if params == [] do
      {:data, dname}
    else
      {:data, dname, Enum.map(params, fn %{src: src} -> Map.get(subst, src, :opaque) end)}
    end
  end

  defp emit_pair(env, a, b, expect, ind) do
    {ea, eb} =
      case expect do
        {:pair, x, y} -> {x, y}
        _ -> {nil, nil}
      end

    with {:ok, env, pa} <- emit_term(env, a, ea, ind),
         {:ok, env, pb} <- emit_term(env, b, eb, ind) do
      if pa.result == :halt do
        {:ok, env, pa}
      else
        if pb.result == :halt do
          {:ok, env, %{pb | lines: pa.lines ++ pb.lines}}
        else
          lay = {:pair, pa.lay, pb.lay}
          env = mark(env, :pair)

          expr =
            "#{env.runtime.pair}[#{go_type(env, pa.lay)}, #{go_type(env, pb.lay)}]{Fst: #{pa.result}, Snd: #{pb.result}}"

          {:ok, env, %{lines: pa.lines ++ pb.lines, result: expr, lay: lay}}
        end
      end
    end
  end

  defp emit_let(env, name, lay, val, body, expect, ind) do
    with {:ok, env, p} <- emit_term(env, val, lay, ind) do
      if p.result == :halt do
        {:ok, env, p}
      else
        if free?(name, body) do
          {go, env} = fresh_named(env, name)
          env = put_local(env, name, go, p.lay)
          bind = [{ind, "#{go} := #{p.result}"}]

          with {:ok, env, b} <- emit_term(env, body, expect, ind) do
            {:ok, env, %{b | lines: p.lines ++ bind ++ b.lines}}
          end
        else
          extra = if p.lines == [], do: [], else: p.lines ++ [{ind, "_ = #{p.result}"}]

          with {:ok, env, b} <- emit_term(env, body, expect, ind) do
            {:ok, env, %{b | lines: extra ++ b.lines}}
          end
        end
      end
    end
  end

  defp emit_letp(env, a, b, e, body, expect, ind) do
    with {:ok, env, p} <- emit_term(env, e, nil, ind) do
      if p.result == :halt do
        {:ok, env, p}
      else
        {la, lb} = pair_halves(p.lay)
        {src, env, lines} = as_name(env, p, ind)
        {env, binds} = bind_pair(env, a, b, src, la, lb, body, ind)

        with {:ok, env, rest} <- emit_term(env, body, expect, ind) do
          {:ok, env, %{rest | lines: lines ++ binds ++ rest.lines}}
        end
      end
    end
  end

  defp bind_pair(env, a, b, src, la, lb, body, ind) do
    {env, lines} = bind_one(env, a, "#{src}.Fst", la, body, ind)
    bind_one(env, b, "#{src}.Snd", lb, body, ind, lines)
  end

  defp bind_one(env, name, expr, lay, body, ind, lines \\ []) do
    if name != "_" and free?(name, body) do
      {go, env} = fresh_named(env, name)
      env = put_local(env, name, go, lay)
      {env, lines ++ [{ind, "#{go} := #{expr}"}]}
    else
      {env, lines}
    end
  end

  defp emit_match(env, scrut, kind, arms, expect, ind) do
    with {:ok, env, p} <- emit_term(env, scrut, nil, ind) do
      if p.result == :halt do
        {:ok, env, p}
      else
        {name, env, lines} = as_name(env, p, ind)
        out_lay = expect || arm_lay(env, arms) || p.lay
        emit_match_kind(env, name, p.lay, lines, kind, arms, out_lay, ind)
      end
    end
  end

  defp emit_match_kind(env, name, _slay, lines, :nat, arms, out_lay, ind) do
    zarm = find_arm(arms, "zero")
    sarm = find_arm(arms, "suc")

    if zarm == nil or sarm == nil do
      {:error, refuse(env, :unsupported)}
    else
      {out, env} = fresh(env, "out")
      saved = env.locals

      with {:ok, zenv, zlines, zhalt} <- emit_arm_body(env, zarm, out, out_lay, ind + 1),
           {:ok, senv, slines, shalt} <-
             emit_suc_arm(%{zenv | locals: saved}, name, sarm, out, out_lay, ind + 1) do
        env = mark(%{senv | locals: saved}, :nat)

        guard = [
          {ind, "if #{name} == nil || #{name}.Sign() < 0 {"},
          {ind + 1,
           "return #{env.zero}, &#{env.runtime.err}{Def: #{quote_go(env.go_fun)}, Reason: \"nat\"}"},
          {ind, "}"}
        ]

        decl = [{ind, "var #{out} #{go_type(env, out_lay)}"}]

        opened =
          [{ind, "if #{name}.Sign() == 0 {"}] ++
            zlines ++ [{ind, "} else {"}] ++ slines ++ [{ind, "}"}]

        result = if zhalt and shalt, do: :halt, else: out
        body = if result == :halt, do: opened, else: decl ++ opened
        {:ok, env, %{lines: lines ++ guard ++ body, result: result, lay: out_lay}}
      end
    end
  end

  defp emit_match_kind(env, name, _slay, lines, :wbool, arms, out_lay, ind) do
    tarm = find_arm(arms, "wtrue")
    farm = find_arm(arms, "wfalse")

    if tarm == nil or farm == nil do
      {:error, refuse(env, :unsupported)}
    else
      emit_if_arms(env, name, lines, tarm, farm, out_lay, ind, fn n -> n end)
    end
  end

  defp emit_match_kind(env, name, _slay, lines, {:opt, pay}, arms, out_lay, ind) do
    some = find_arm(arms, "wsome")
    none = find_arm(arms, "wnone")

    if some == nil or none == nil do
      {:error, refuse(env, :unsupported)}
    else
      {out, env} = fresh(env, "out")
      saved = env.locals
      {tenv, prelude} = bind_opt_val(env, name, some, pay, ind + 1)

      with {:ok, tenv, tlines, thalt} <-
             emit_arm_store(tenv, arm_body(some), out, out_lay, ind + 1),
           {:ok, fenv, flines, fhalt} <-
             emit_arm_store(%{tenv | locals: saved}, arm_body(none), out, out_lay, ind + 1) do
        env = mark(%{fenv | locals: saved}, :opt)
        decl = [{ind, "var #{out} #{go_type(env, out_lay)}"}]

        opened =
          [{ind, "if #{name}.Ok {"}] ++
            prelude ++ tlines ++ [{ind, "} else {"}] ++ flines ++ [{ind, "}"}]

        result = if thalt and fhalt, do: :halt, else: out
        body = if result == :halt, do: opened, else: decl ++ opened
        {:ok, env, %{lines: lines ++ body, result: result, lay: out_lay}}
      end
    end
  end

  defp emit_match_kind(env, name, slay, lines, {:data, dname}, arms, out_lay, ind) do
    data = Map.get(env.data, dname)

    cond do
      data == nil ->
        {:error, refuse(env, :unsupported)}

      slay == :opaque ->
        {:error, refuse(env, :opaque)}

      true ->
        scrut_lay =
          case slay do
            {:data, ^dname, _} -> slay
            {:data, ^dname} -> slay
            _ -> Map.get(env.locals, name, %{lay: {:data, dname}}).lay
          end

        emit_data_match(env, name, lines, data, arms, out_lay, scrut_lay, ind)
    end
  end

  defp emit_match_kind(env, name, _slay, lines, :atom, arms, out_lay, ind) do
    {out, env} = fresh(env, "out")
    saved = env.locals

    try do
      {env, cases, all_halt} =
        Enum.reduce(arms, {env, [], true}, fn {:arm, atom, _, body}, {env, acc, halt_all} ->
          case Map.get(env.atom_fun, atom) do
            nil ->
              throw({:go_arm, refuse(env, :unsupported)})

            %{struct: sname} ->
              arm_env = %{env | locals: saved}

              case emit_arm_store(arm_env, body, out, out_lay, ind + 1) do
                {:ok, arm_env, alines, ahalt} ->
                  block = [{ind, "case #{sname}:"}] ++ alines
                  {merge_arm(env, arm_env), acc ++ block, halt_all and ahalt}

                {:error, msg} ->
                  throw({:go_arm, msg})
              end
          end
        end)

      default = [
        {ind, "default:"},
        {ind + 1,
         "return #{env.zero}, &#{env.runtime.err}{Def: #{quote_go(env.go_fun)}, Reason: \"tag\"}"}
      ]

      switch = [{ind, "switch #{name}.(type) {"}] ++ cases ++ default ++ [{ind, "}"}]
      decl = [{ind, "var #{out} #{go_type(env, out_lay)}"}]
      result = if all_halt, do: :halt, else: out
      body = if result == :halt, do: switch, else: decl ++ switch
      {:ok, %{env | locals: saved}, %{lines: lines ++ body, result: result, lay: out_lay}}
    catch
      {:go_arm, msg} -> {:error, msg}
    end
  end

  defp emit_match_kind(env, _name, :opaque, _lines, _kind, _arms, _out, _ind) do
    {:error, refuse(env, :opaque)}
  end

  defp emit_match_kind(env, _name, _slay, _lines, _kind, _arms, _out, _ind) do
    {:error, refuse(env, :unsupported)}
  end

  defp emit_suc_arm(env, scrut, {:arm, "suc", binders, body}, out, out_lay, ind) do
    binder = List.first(binders)

    {env, binds} =
      if is_binary(binder) and binder != "_" and free?(binder, body) do
        {go, env} = fresh_named(env, binder)
        env = put_local(env, binder, go, :nat)
        {env, [{ind, "#{go} := new(big.Int).Sub(#{scrut}, big.NewInt(1))"}]}
      else
        {env, []}
      end

    case emit_arm_store(env, body, out, out_lay, ind) do
      {:ok, env, lines, halt?} -> {:ok, env, binds ++ lines, halt?}
      {:error, msg} -> {:error, msg}
    end
  end

  defp bind_opt_val(env, name, {:arm, _, binders, body}, pay, ind) do
    binder = List.first(binders)

    if is_binary(binder) and binder != "_" and free?(binder, body) do
      {go, env} = fresh_named(env, binder)
      env = put_local(env, binder, go, pay)
      {env, [{ind, "#{go} := #{name}.Val"}]}
    else
      {env, []}
    end
  end

  defp emit_data_match(env, name, lines, data, arms, out_lay, scrut_lay, ind) do
    {out, env} = fresh(env, "out")
    # The type-switch name is in scope in every case. Claim it so an arm
    # temp is not the same identifier (Go would redeclare it).
    {svar, env} = fresh(env, "tag")
    saved = env.locals
    subst = scrut_subst(data, scrut_lay)

    try do
      {env, cases, all_halt} =
        Enum.reduce(arms, {env, [], true}, fn {:arm, cname, binders, body},
                                              {env, acc, halt_all} ->
          case Map.get(env.ctor, {data.name, cname}) do
            nil ->
              throw({:go_arm, refuse(env, :unsupported)})

            info ->
              arm_env = %{env | locals: saved}

              {arm_env, binds, uses} =
                bind_arm_fields(arm_env, svar, binders, info.fields, subst, body, ind + 1)

              case emit_arm_store(arm_env, body, out, out_lay, ind + 1) do
                {:ok, arm_env, alines, ahalt} ->
                  head = {ind, "case #{info.struct}#{type_arg_text(arm_env, data.name, subst)}:"}
                  use = if uses, do: [], else: [{ind + 1, "_ = #{svar}"}]
                  block = [head] ++ use ++ binds ++ alines
                  {merge_arm(env, arm_env), acc ++ block, halt_all and ahalt}

                {:error, msg} ->
                  throw({:go_arm, msg})
              end
          end
        end)

      default = [
        {ind, "default:"},
        {ind + 1,
         "return #{env.zero}, &#{env.runtime.err}{Def: #{quote_go(env.go_fun)}, Reason: \"tag\"}"}
      ]

      switch = [{ind, "switch #{svar} := #{name}.(type) {"}] ++ cases ++ default ++ [{ind, "}"}]
      decl = [{ind, "var #{out} #{go_type(env, out_lay)}"}]
      result = if all_halt, do: :halt, else: out
      body = if result == :halt, do: switch, else: decl ++ switch
      {:ok, %{env | locals: saved}, %{lines: lines ++ body, result: result, lay: out_lay}}
    catch
      {:go_arm, msg} -> {:error, msg}
    end
  end

  # Every parameter, including a value index. `Enum.zip` drops a trailing
  # index past the argument list. Go type arguments later keep only the
  # parameters whose type is `Type`.
  defp scrut_subst(data, {:data, name, args}) when name == data.name do
    data
    |> Map.get(:params, [])
    |> Enum.zip(args)
    |> Enum.flat_map(fn
      {{_q, x, _a}, lay} when is_binary(x) -> [{x, lay}]
      _ -> []
    end)
    |> Map.new()
  end

  defp scrut_subst(_data, _lay), do: %{}

  defp bind_arm_fields(env, svar, binders, fields, subst, body, ind) do
    Enum.zip(binders, fields)
    |> Enum.reduce({env, [], false}, fn {src, field}, {env, lines, uses} ->
      lay = subst_layout(env, field.ast, subst)

      if src != "_" and free?(src, body) do
        {go, env} = fresh_named(env, src)
        env = put_local(env, src, go, lay)
        {env, lines ++ [{ind, "#{go} := #{svar}.#{field.go}"}], true}
      else
        {env, lines, uses}
      end
    end)
  end

  defp emit_if_arms(env, name, lines, tarm, farm, out_lay, ind, cond_fn) do
    {out, env} = fresh(env, "out")
    saved = env.locals

    with {:ok, tenv, tlines, thalt} <- emit_arm_store(env, arm_body(tarm), out, out_lay, ind + 1),
         {:ok, fenv, flines, fhalt} <-
           emit_arm_store(%{tenv | locals: saved}, arm_body(farm), out, out_lay, ind + 1) do
      env = %{fenv | locals: saved}
      decl = [{ind, "var #{out} #{go_type(env, out_lay)}"}]

      opened =
        [{ind, "if #{cond_fn.(name)} {"}] ++
          tlines ++ [{ind, "} else {"}] ++ flines ++ [{ind, "}"}]

      result = if thalt and fhalt, do: :halt, else: out
      body = if result == :halt, do: opened, else: decl ++ opened
      {:ok, env, %{lines: lines ++ body, result: result, lay: out_lay}}
    end
  end

  defp emit_arm_body(env, {:arm, _, _, body}, out, out_lay, ind) do
    emit_arm_store(env, body, out, out_lay, ind)
  end

  defp arm_body({:arm, _, _, body}), do: body

  defp emit_arm_store(env, body, out, out_lay, ind) do
    case emit_term(env, body, out_lay, ind) do
      {:error, msg} ->
        {:error, msg}

      {:ok, env, %{result: :halt, lines: lines}} ->
        {:ok, env, lines, true}

      {:ok, env, part} ->
        if assignable?(part.lay, out_lay) do
          {:ok, env, part.lines ++ [{ind, "#{out} = #{part.result}"}], false}
        else
          line =
            {ind,
             "return #{env.zero}, &#{env.runtime.err}{Def: #{quote_go(env.go_fun)}, Reason: \"tag\"}"}

          {:ok, env, part.lines ++ [line], true}
        end
    end
  end

  defp find_arm(arms, name) do
    Enum.find(arms, fn
      {:arm, n, _, _} -> n == name
      _ -> false
    end)
  end

  # Locals stay in the arm. Needs, helpers, and `err` come back, and the
  # next arm sees the names this arm claimed.
  defp merge_arm(base, arm) do
    %{
      base
      | needs: arm.needs,
        helper_used: arm.helper_used,
        needs_err: base.needs_err or arm.needs_err,
        local_used: arm.local_used
    }
  end

  defp emit_wrd(env, k, op, args, expect, ind) do
    with {:ok, env, parts} <- emit_args(env, args, wrd_expects(op), ind) do
      if halted?(parts) do
        {:ok, env, halt_part(parts)}
      else
        lines = Enum.flat_map(parts, & &1.lines)
        exprs = Enum.map(parts, & &1.result)

        case wrd_expr(env, k, op, args, exprs, expect) do
          {:error, msg} -> {:error, msg}
          {env, expr, lay} -> {:ok, env, %{lines: lines, result: expr, lay: lay}}
        end
      end
    end
  end

  defp wrd_expects(:shl), do: [nil, :nat]
  defp wrd_expects(:shr), do: [nil, :nat]
  defp wrd_expects({:of, _}), do: [:nat]
  defp wrd_expects(:ton), do: [nil]
  defp wrd_expects(_), do: []

  defp wrd_expr(env, k, {:lit, _, n}, _args, _exprs, _expect),
    do: {mark_word(env, k), lit_go(k, n), word_lay(k)}

  defp wrd_expr(env, k, {:of, _}, args, exprs, _expect) do
    case nat_value(hd(args)) do
      {:ok, n} ->
        {mark_word(env, k), lit_go(k, Muro.Word.of(k, n)), word_lay(k)}

      :open ->
        {env, helper} = take_helper(env, of_key(k))
        {env, "#{helper}(#{hd(exprs)})", word_lay(k)}
    end
  end

  defp wrd_expr(env, k, :ton, _args, exprs, _expect) do
    {env, helper} = take_helper(env, ton_key(k))
    {mark(env, :nat), "#{helper}(#{hd(exprs)})", :nat}
  end

  defp wrd_expr(env, k, :add, _args, [a, b], _),
    do: {mark_word(env, k), wrap_add(k, a, b), word_lay(k)}

  defp wrd_expr(env, k, :sub, _args, [a, b], _),
    do: {mark_word(env, k), wrap_sub(k, a, b), word_lay(k)}

  defp wrd_expr(env, k, :mul, _args, [a, b], _),
    do: {mark_word(env, k), wrap_mul(k, a, b), word_lay(k)}

  defp wrd_expr(env, :wbool, :and, _args, [a, b], _), do: {env, "(#{a} && #{b})", :wbool}
  defp wrd_expr(env, :wbool, :or, _args, [a, b], _), do: {env, "(#{a} || #{b})", :wbool}
  defp wrd_expr(env, :wbool, :xor, _args, [a, b], _), do: {env, "(#{a} != #{b})", :wbool}
  defp wrd_expr(env, :wbool, :not, _args, [a], _), do: {env, "!(#{a})", :wbool}

  defp wrd_expr(env, k, :and, _args, [a, b], _),
    do: {mark_word(env, k), "(#{a} & #{b})", word_lay(k)}

  defp wrd_expr(env, k, :or, _args, [a, b], _),
    do: {mark_word(env, k), "(#{a} | #{b})", word_lay(k)}

  defp wrd_expr(env, k, :xor, _args, [a, b], _),
    do: {mark_word(env, k), "(#{a} ^ #{b})", word_lay(k)}

  defp wrd_expr(env, k, :not, _args, [a], _), do: {mark_word(env, k), "^(#{a})", word_lay(k)}
  defp wrd_expr(env, _k, :eq, _args, [a, b], _), do: {env, "(#{a} == #{b})", :wbool}
  defp wrd_expr(env, _k, :lt, _args, [a, b], _), do: {env, "(#{a} < #{b})", :wbool}
  defp wrd_expr(env, _k, :le, _args, [a, b], _), do: {env, "(#{a} <= #{b})", :wbool}
  defp wrd_expr(env, _k, true, _args, [], _), do: {env, "true", :wbool}
  defp wrd_expr(env, _k, false, _args, [], _), do: {env, "false", :wbool}

  defp wrd_expr(env, k, op, _args, exprs, _expect) when op in [:cadd, :csub, :cmul, :div, :rem] do
    {env, helper} = take_helper(env, :"#{op}_#{k}")
    env = mark(env, :opt)
    {env, "#{helper}(#{Enum.join(exprs, ", ")})", {:opt, word_lay(k)}}
  end

  defp wrd_expr(env, k, op, [_, amt], [x, nexpr], _expect) when op in [:shl, :shr] do
    width = bits(k)

    case nat_value(amt) do
      {:ok, n} when n >= 0 and n < width ->
        {mark_word(env, k), shift_const(k, op, x, n), word_lay(k)}

      {:ok, n} when n >= width and k == :i64 and op == :shr ->
        # A one-line func is not gofmt-clean. The helper already returns
        # the sign-filled value and does not shift.
        {env, nexpr} = nat_lit(env, n)
        {env, helper} = take_helper(env, :shr_i64)
        {mark_word(env, k), "#{helper}(#{x}, #{nexpr})", word_lay(k)}

      {:ok, n} when n >= width ->
        {mark_word(env, k), shift_saturated(k, op, x), word_lay(k)}

      _ ->
        {env, helper} = take_helper(env, :"#{op}_#{k}")
        {mark_word(env, k), "#{helper}(#{x}, #{nexpr})", word_lay(k)}
    end
  end

  defp wrd_expr(env, k, {:cast, k}, _args, [x], _),
    do: {mark_word(env, k), "#{word_go(k)}(#{x})", word_lay(k)}

  defp wrd_expr(env, k, :some, _args, [x], expect) do
    pay =
      case k do
        kind when kind in [:u8, :u32, :u64, :i64] -> word_lay(kind)
        :string -> :string
        {:data, name} -> {:data, name}
        _ -> opt_pay(expect)
      end

    env = mark(env, :opt)
    {env, "#{env.runtime.opt}[#{go_type(env, pay)}]{Ok: true, Val: #{x}}", {:opt, pay}}
  end

  defp wrd_expr(env, _k, :none, _args, [], expect) do
    pay = opt_pay(expect)
    env = mark(env, :opt)
    {env, "#{env.runtime.opt}[#{go_type(env, pay)}]{}", {:opt, pay}}
  end

  defp wrd_expr(env, _k, _op, _args, _exprs, _expect), do: {:error, refuse(env, :unsupported)}

  defp opt_pay({:opt, p}), do: p
  defp opt_pay(_), do: :opaque

  defp wrap_add(:i64, a, b), do: "int64(uint64(#{a}) + uint64(#{b}))"
  defp wrap_add(_k, a, b), do: "(#{a} + #{b})"
  defp wrap_sub(:i64, a, b), do: "int64(uint64(#{a}) - uint64(#{b}))"
  defp wrap_sub(_k, a, b), do: "(#{a} - #{b})"
  defp wrap_mul(:i64, a, b), do: "int64(uint64(#{a}) * uint64(#{b}))"
  defp wrap_mul(_k, a, b), do: "(#{a} * #{b})"

  defp shift_const(:i64, :shl, x, n), do: "int64(uint64(#{x}) << #{n})"
  defp shift_const(_k, :shl, x, n), do: "(#{x} << #{n})"
  defp shift_const(_k, :shr, x, n), do: "(#{x} >> #{n})"

  defp shift_saturated(_k, _op, _x), do: "0"

  defp emit_bcat(env, a, b, ind) do
    emit_bcall(env, :bcat, [a, b], [:slice, :slice], ind, :slice)
  end

  defp emit_bcall(env, key, args, lays, ind, ret) do
    with {:ok, env, parts} <- emit_args(env, args, lays, ind) do
      if halted?(parts) do
        {:ok, env, halt_part(parts)}
      else
        {env, helper} = take_helper(env, key)
        lines = Enum.flat_map(parts, & &1.lines)
        expr = "#{helper}(#{Enum.map_join(parts, ", ", & &1.result)})"
        env = if match?({:opt, _}, ret), do: mark(env, :opt), else: env
        {:ok, env, %{lines: lines, result: expr, lay: ret}}
      end
    end
  end

  defp emit_bunc(env, s, expect, ind) do
    maybe = Map.get(env.data, "Maybe")
    just = maybe && Map.get(env.ctor, {"Maybe", "just"})
    nothing = maybe && Map.get(env.ctor, {"Maybe", "nothing"})

    if just == nil or nothing == nil do
      {:error, refuse(env, :unsupported)}
    else
      pay =
        case expect do
          {:data, "Maybe", [p]} -> p
          _ -> {:pair, :u8, :slice}
        end

      with {:ok, env, p} <- emit_term(env, s, :slice, ind) do
        if p.result == :halt do
          {:ok, env, p}
        else
          {buf, env, lines} = as_name(env, p, ind)
          {out, env} = fresh(env, "out")
          inst = go_type(env, pay)

          some =
            "#{just.fun}[#{inst}](#{env.runtime.pair}[uint8, []byte]{Fst: #{buf}[0], Snd: #{buf}[1:]})"

          none = "#{nothing.fun}[#{inst}]()"
          lay = {:data, "Maybe", [pay]}

          more = [
            {ind, "var #{out} #{go_type(env, lay)}"},
            {ind, "if len(#{buf}) == 0 {"},
            {ind + 1, "#{out} = #{none}"},
            {ind, "} else {"},
            {ind + 1, "#{out} = #{some}"},
            {ind, "}"}
          ]

          {:ok, env, %{lines: lines ++ more, result: out, lay: lay}}
        end
      end
    end
  end

  defp emit_bfold(env, step, caps, z, s, _expect, ind) do
    fun = Map.get(env.fun_by, step)

    if fun == nil do
      {:error, refuse(env, :unsupported)}
    else
      cap_ts = Enum.map(caps, fn {_n, t} -> t end)

      with {:ok, env, cap_parts} <- emit_args(env, cap_ts, [], ind),
           {:ok, env, zp} <- emit_term(env, z, fun.ret, ind),
           {:ok, env, sp} <- emit_term(env, s, :slice, ind) do
        cond do
          halted?(cap_parts) ->
            {:ok, env, halt_part(cap_parts)}

          zp.result == :halt ->
            {:ok, env, zp}

          sp.result == :halt ->
            {:ok, env, sp}

          true ->
            {acc, env, zlines} = as_name(env, zp, ind)
            # The cursor moves. A capture of the same slice must keep the
            # original header, so the loop copies it before the first byte.
            {src, env, slines} = as_name(env, sp, ind)
            {buf, env} = fresh(env, "buf")
            slines = slines ++ [{ind, "#{buf} := #{src}"}]
            {bname, env} = fresh(env, "b")
            {rname, env} = fresh(env, "rest")
            {nxt, env} = fresh(env, "v")
            go = Map.fetch!(env.fun_go, step)
            cap_s = Enum.map_join(cap_parts, ", ", & &1.result)
            prefix = if cap_s == "", do: "", else: cap_s <> ", "
            lines = Enum.flat_map(cap_parts, & &1.lines) ++ zlines ++ slines

            more = [
              {ind, "for len(#{buf}) > 0 {"},
              {ind + 1, "#{bname} := #{buf}[0]"},
              {ind + 1, "#{rname} := #{buf}[1:]"},
              {ind + 1, "var #{nxt} #{go_type(env, fun.ret)}"},
              {ind + 1, "#{nxt}, err = #{go}(#{prefix}#{bname}, #{rname}, #{acc})"},
              {ind + 1, "if err != nil {"},
              {ind + 2, "return #{env.zero}, err"},
              {ind + 1, "}"},
              {ind + 1, "#{acc} = #{nxt}"},
              {ind + 1, "#{buf} = #{rname}"},
              {ind, "}"}
            ]

            {:ok, %{env | needs_err: true}, %{lines: lines ++ more, result: acc, lay: fun.ret}}
        end
      end
    end
  end

  defp emit_op2(env, a, b, ea, eb, ind, f, lay) do
    with {:ok, env, pa} <- emit_term(env, a, ea, ind),
         {:ok, env, pb} <- emit_term(env, b, eb, ind) do
      cond do
        pa.result == :halt ->
          {:ok, env, pa}

        pb.result == :halt ->
          {:ok, env, %{pb | lines: pa.lines ++ pb.lines}}

        true ->
          {:ok, env, %{lines: pa.lines ++ pb.lines, result: f.(pa.result, pb.result), lay: lay}}
      end
    end
  end

  defp emit_args(env, [], _lays, _ind), do: {:ok, env, []}

  defp emit_args(env, args, [], ind) do
    emit_args(env, args, List.duplicate(nil, length(args)), ind)
  end

  defp emit_args(env, [a | as], [lay | lays], ind) do
    with {:ok, env, p} <- emit_term(env, a, lay, ind),
         {:ok, env, rest} <- emit_args(env, as, lays, ind) do
      {:ok, env, [p | rest]}
    end
  end

  defp halted?(parts), do: Enum.any?(parts, &(&1.result == :halt))

  defp halt_part(parts) do
    lines = Enum.flat_map(parts, & &1.lines)
    %{lines: lines, result: :halt, lay: :opaque}
  end

  defp pure(env, expr, lay), do: {:ok, env, %{lines: [], result: expr, lay: lay}}

  defp cont(env, part, expr, lay) do
    if part.result == :halt do
      {:ok, env, part}
    else
      {:ok, env, %{lines: part.lines, result: expr, lay: lay}}
    end
  end

  defp as_name(env, %{result: result, lines: lines, lay: lay}, ind) do
    if ident?(result) do
      {result, env, lines}
    else
      {name, env} = fresh(env, "v")
      {name, env, lines ++ [{ind, "#{name} := #{result}"}]}
    end
    |> then(fn {name, env, lines} -> {name, remember_lay(env, name, lay), lines} end)
  end

  defp remember_lay(env, name, lay) do
    %{env | locals: Map.put(env.locals, name, %{go: name, lay: lay})}
  end

  defp ident?(s) when is_binary(s), do: s =~ ~r/^[A-Za-z_][A-Za-z0-9_]*$/
  defp ident?(_), do: false

  defp fresh(env, base) do
    {name, used} = Name.claim(base, env.local_used)
    {name, %{env | local_used: used}}
  end

  defp fresh_named(env, src) do
    base =
      cond do
        src in [nil, "_", ""] ->
          "blank"

        src =~ ~r/^[A-Za-z_][A-Za-z0-9_]*$/ and src not in Go.surface_idents() and src != "err" ->
          src

        true ->
          Go.camel(src)
      end

    fresh(env, base)
  end

  defp put_local(env, src, go, lay) do
    %{env | locals: Map.put(env.locals, src, %{go: go, lay: lay})}
  end

  defp halt(ind, lines),
    do: %{lines: Enum.map(lines, fn text -> {ind, text} end), result: :halt, lay: :opaque}

  defp abort_lines(env, _ind) do
    ["return #{env.zero}, &#{env.runtime.err}{Def: #{quote_go(env.go_fun)}, Reason: \"empty\"}"]
  end

  defp take_helper(env, key) do
    name = Map.fetch!(env.helpers, key)
    env = %{env | helper_used: MapSet.put(env.helper_used, key)}
    env = if key in [:bget], do: mark(env, :opt), else: env
    {env, name}
  end

  defp mark(env, :nat), do: %{env | needs: MapSet.put(env.needs, :nat)}
  defp mark(env, :unit), do: %{env | needs: MapSet.put(env.needs, :unit)}
  defp mark(env, :pair), do: %{env | needs: MapSet.put(env.needs, :pair)}
  defp mark(env, :opt), do: %{env | needs: MapSet.put(env.needs, :opt)}
  defp mark(env, :stream), do: %{env | needs: stream_needs(env.needs)}
  defp mark(env, :utf8), do: %{env | needs: MapSet.put(env.needs, :utf8)}

  defp mark_lay(env, nil), do: env
  defp mark_lay(env, lay), do: %{env | needs: walk_needs(lay, env.needs)}

  defp mark_word(env, _k), do: env

  defp refuse(env, kind), do: "go: #{kind_label(kind)} in #{env.src}"

  defp nat_lit(env, n) when n >= 0 and n <= 9_223_372_036_854_775_807 do
    {mark(env, :nat), "big.NewInt(#{n})"}
  end

  defp nat_lit(env, n) when n >= 0 do
    {env, helper} = take_helper(mark(env, :nat), :nat_lit)
    {env, "#{helper}(#{quote_go(Integer.to_string(n))})"}
  end

  defp nat_value(:ze), do: {:ok, 0}
  defp nat_value({:nat, n}) when is_integer(n) and n >= 0, do: {:ok, n}

  defp nat_value({:su, t}) do
    case nat_value(t) do
      {:ok, n} -> {:ok, n + 1}
      :open -> :open
    end
  end

  defp nat_value(_), do: :open

  defp lit_go(:i64, n) do
    signed = if n >= 9_223_372_036_854_775_808, do: n - 18_446_744_073_709_551_616, else: n

    cond do
      signed == -9_223_372_036_854_775_808 -> "int64(-1) << 63"
      signed < 0 -> "int64(#{signed})"
      true -> "int64(#{signed})"
    end
  end

  defp lit_go(k, n), do: "#{word_go(k)}(#{n})"

  defp word_go(:u8), do: "uint8"
  defp word_go(:u32), do: "uint32"
  defp word_go(:u64), do: "uint64"
  defp word_go(:i64), do: "int64"
  defp word_go(:wbool), do: "bool"

  defp word_lay(:wbool), do: :wbool
  defp word_lay(k) when k in [:u8, :u32, :u64, :i64], do: k
  defp word_lay(_), do: :opaque

  defp bits(:u8), do: 8
  defp bits(:u32), do: 32
  defp bits(:u64), do: 64
  defp bits(:i64), do: 64

  defp of_key(:u8), do: :of_u8
  defp of_key(:u32), do: :of_u32
  defp of_key(:u64), do: :of_u64
  defp of_key(:i64), do: :of_i64
  defp ton_key(:u8), do: :ton_u8
  defp ton_key(:u32), do: :ton_u32
  defp ton_key(:u64), do: :ton_u64
  defp ton_key(:i64), do: :ton_i64

  defp go_type(env, :nat), do: env.runtime.nat
  defp go_type(env, :unit), do: env.runtime.unit
  defp go_type(_env, :opaque), do: "any"
  defp go_type(_env, :string), do: "string"
  defp go_type(_env, :slice), do: "[]byte"
  defp go_type(_env, :u8), do: "uint8"
  defp go_type(_env, :u32), do: "uint32"
  defp go_type(_env, :u64), do: "uint64"
  defp go_type(_env, :i64), do: "int64"
  defp go_type(_env, :f32), do: "float32"
  defp go_type(_env, :wbool), do: "bool"
  defp go_type(_env, {:tparam, go}), do: go

  defp go_type(env, {:pair, a, b}),
    do: "#{env.runtime.pair}[#{go_type(env, a)}, #{go_type(env, b)}]"

  defp go_type(env, {:opt, p}), do: "#{env.runtime.opt}[#{go_type(env, p)}]"

  defp go_type(env, {:stream, lay}),
    do: "#{env.runtime.stream}[#{go_type(env, lay)}]"

  defp go_type(env, {:data, "Atom"}), do: env.atom_type || "Atom"
  defp go_type(env, {:data, "Atom", _}), do: env.atom_type || "Atom"
  defp go_type(env, {:data, name}), do: go_type(env, {:data, name, []})

  defp go_type(env, {:data, name, args}) do
    base = Map.fetch!(env.type_go, name)
    n = length(Map.get(env.tparams, name, []))

    if n == 0 do
      base
    else
      inst =
        args
        |> Enum.take(n)
        |> pad_opaque(n)
        |> Enum.map_join(", ", &go_type(env, &1))

      "#{base}[#{inst}]"
    end
  end

  defp go_type(_env, _lay), do: "any"

  defp pad_opaque(args, n) when length(args) >= n, do: args
  defp pad_opaque(args, n), do: args ++ List.duplicate(:opaque, n - length(args))

  defp zero_expr(_env, :nat), do: "nil"
  defp zero_expr(env, :unit), do: "#{env.runtime.unit}{}"
  defp zero_expr(_env, :string), do: "\"\""
  defp zero_expr(_env, :slice), do: "nil"
  defp zero_expr(_env, :u8), do: "uint8(0)"
  defp zero_expr(_env, :u32), do: "uint32(0)"
  defp zero_expr(_env, :u64), do: "uint64(0)"
  defp zero_expr(_env, :i64), do: "int64(0)"
  defp zero_expr(_env, :f32), do: "float32(0)"
  defp zero_expr(_env, :wbool), do: "false"
  defp zero_expr(env, {:opt, p}), do: "#{env.runtime.opt}[#{go_type(env, p)}]{}"

  defp zero_expr(env, {:pair, a, b}),
    do: "#{env.runtime.pair}[#{go_type(env, a)}, #{go_type(env, b)}]{}"

  defp zero_expr(env, {:stream, lay}),
    do: "#{env.runtime.stream}[#{go_type(env, lay)}]{}"

  defp zero_expr(_env, _), do: "nil"

  defp assignable?(_from, nil), do: true
  defp assignable?(from, to) when from == to, do: true
  defp assignable?(_from, :opaque), do: true
  defp assignable?(:opaque, _to), do: false

  defp assignable?({:data, n, a}, {:data, n, b}) do
    go_args_same?(a, b)
  end

  defp assignable?({:data, n}, {:data, n}), do: true
  defp assignable?({:data, n}, {:data, n, _}), do: true
  defp assignable?({:data, n, _}, {:data, n}), do: true
  defp assignable?({:opt, a}, {:opt, b}), do: assignable?(a, b)
  defp assignable?({:pair, a, b}, {:pair, c, d}), do: assignable?(a, c) and assignable?(b, d)
  defp assignable?({:stream, a}, {:stream, b}), do: assignable?(a, b)
  defp assignable?(_, _), do: false

  defp go_args_same?(a, b) do
    Enum.zip(a, b) |> Enum.all?(fn {x, y} -> x == y or x == :opaque or y == :opaque end)
  end

  defp arm_lay(env, arms) do
    Enum.find_value(arms, fn {:arm, _, _, body} ->
      lay = lay_tm(env, body)
      if lay == :opaque, do: nil, else: lay
    end)
  end

  defp lay_tm(_env, :ze), do: :nat
  defp lay_tm(_env, {:nat, _}), do: :nat
  defp lay_tm(_env, {:su, _}), do: :nat
  defp lay_tm(_env, :tt), do: :unit
  defp lay_tm(env, {:var, n}), do: (Map.get(env.locals, n) || %{lay: :opaque}).lay
  defp lay_tm(env, {:call, name, _}), do: (Map.get(env.fun_by, name) || %{ret: :opaque}).ret
  defp lay_tm(_env, {:con, d, _, _}), do: {:data, d}
  defp lay_tm(env, {:pair, a, b}), do: {:pair, lay_tm(env, a), lay_tm(env, b)}

  defp lay_tm(env, {:stream, _seed, caps, step}) when is_list(caps) and is_binary(step) do
    case Map.get(env.fun_by, step) do
      %{ret: {:pair, elem, _}} -> {:stream, elem}
      _ -> {:stream, :opaque}
    end
  end

  defp lay_tm(env, {:uncons, e}) do
    case lay_tm(env, e) do
      {:stream, elem} -> {:pair, elem, {:stream, elem}}
      _ -> {:pair, :opaque, :opaque}
    end
  end

  defp lay_tm(env, {:let, n, lay, _, _, body}), do: lay_tm(put_local(env, n, n, lay), body)

  defp lay_tm(env, {:letp, a, b, e, body}) do
    {la, lb} = pair_halves(lay_tm(env, e))
    lay_tm(put_local(put_local(env, a, a, la), b, b, lb), body)
  end

  defp lay_tm(env, {:match, _, _, arms}), do: arm_lay(env, arms) || :opaque
  defp lay_tm(_env, {:wrd, k, op, _}), do: wrd_lay(k, op)
  defp lay_tm(_env, {:str, _}), do: :string
  defp lay_tm(_env, {:scat, _, _}), do: :string
  defp lay_tm(_env, {:slen, _}), do: :nat
  defp lay_tm(_env, {:seq, _, _}), do: :wbool
  defp lay_tm(_env, {:byt, _}), do: :slice
  defp lay_tm(_env, {:bcat, _, _}), do: :slice
  defp lay_tm(_env, {:blen, _}), do: :u64
  defp lay_tm(_env, {:beq, _, _}), do: :wbool
  defp lay_tm(_env, {:bsub, _, _, _}), do: :slice
  defp lay_tm(_env, {:bget, _, _}), do: {:opt, :u8}
  defp lay_tm(_env, {:btil, _, _}), do: :slice
  defp lay_tm(_env, {:baft, _, _}), do: :slice
  defp lay_tm(_env, {:sbytes, _}), do: :slice
  defp lay_tm(_env, {:bunc, _}), do: {:data, "Maybe", [{:pair, :u8, :slice}]}

  defp lay_tm(env, {:bfold, step, _, _, _}),
    do: (Map.get(env.fun_by, step) || %{ret: :opaque}).ret

  defp lay_tm(_env, _), do: :opaque

  defp wrd_lay(k, op) when op in [:cadd, :csub, :cmul, :div, :rem], do: {:opt, word_lay(k)}
  defp wrd_lay(_k, op) when op in [:eq, :lt, :le, true, false], do: :wbool
  defp wrd_lay(_k, :ton), do: :nat
  defp wrd_lay(k, :some), do: {:opt, word_lay(k)}
  defp wrd_lay(_k, :none), do: {:opt, :opaque}
  defp wrd_lay(k, _), do: word_lay(k)

  defp pair_halves({:pair, a, b}), do: {a, b}
  defp pair_halves(_), do: {:opaque, :opaque}

  defp quote_go(s), do: Session.string_lit(s)

  defp go_string(bin) do
    if String.valid?(bin), do: Session.string_lit(bin), else: "string(#{go_bytes(bin)})"
  end

  defp go_bytes(bin) do
    bytes = for <<b <- bin>>, do: Integer.to_string(b)
    "[]byte{#{Enum.join(bytes, ", ")}}"
  end

  defp free?(name, {:var, name}), do: true
  defp free?(_name, {:var, _}), do: false

  defp free?(name, {:let, n, _, _, val, body}),
    do: free?(name, val) or (n != name and free?(name, body))

  defp free?(name, {:letp, a, b, e, body}),
    do: free?(name, e) or (name != a and name != b and free?(name, body))

  defp free?(name, {:lam, n, _, _, body}), do: n != name and free?(name, body)

  defp free?(name, {:match, s, _, arms}) do
    free?(name, s) or
      Enum.any?(arms, fn {:arm, _, ns, t} -> name not in ns and free?(name, t) end)
  end

  defp free?(name, {:gfold2, plan}) do
    MapSet.member?(Muro.Emit.Gfold2.used_param_names(plan), name)
  end

  defp free?(name, t) when is_tuple(t), do: free?(name, Tuple.to_list(t))
  defp free?(name, t) when is_list(t), do: Enum.any?(t, &free?(name, &1))
  defp free?(_name, _t), do: false

  defp telescope(t), do: telescope(t, [])
  defp telescope({:pi, q, a, x, b}, acc), do: telescope(b, [{q, a, x} | acc])
  defp telescope(_t, acc), do: Enum.reverse(acc)

  defp type_params(d) do
    Enum.flat_map(Map.get(d, :params, []), fn
      {_q, x, a} when is_binary(x) -> if type_type?(a), do: [x], else: []
      _ -> []
    end)
  end

  defp type_type?(:typ), do: true
  defp type_type?({:ann, t, _}), do: type_type?(t)
  defp type_type?(_), do: false

  defp subst_layout(_env, :nat, _), do: :nat
  defp subst_layout(_env, :unit, _), do: :unit
  defp subst_layout(_env, :string, _), do: :string
  defp subst_layout(_env, :bytes, _), do: :slice
  defp subst_layout(_env, :slice, _), do: :slice
  defp subst_layout(_env, :i64, _), do: :i64
  defp subst_layout(_env, :f32ty, _), do: :f32
  defp subst_layout(_env, :atom, _), do: {:data, "Atom"}
  defp subst_layout(_env, :typ, _), do: :opaque
  defp subst_layout(_env, {:word, {:ty, k}, []}, _) when k in [:u8, :u32, :u64], do: k
  defp subst_layout(_env, {:word, :bool, []}, _), do: :wbool
  defp subst_layout(_env, {:word, {:optk, k}, []}, _), do: {:opt, k}
  defp subst_layout(env, {:word, :opt, [a]}, subst), do: {:opt, subst_layout(env, a, subst)}
  defp subst_layout(env, {:ann, t, _}, subst), do: subst_layout(env, t, subst)

  defp subst_layout(env, {:prod, a, b}, subst),
    do: {:pair, subst_layout(env, a, subst), subst_layout(env, b, subst)}

  defp subst_layout(env, {:stream, a}, subst),
    do: {:stream, subst_layout(env, a, subst)}

  defp subst_layout(env, {:nu, x, {:prod, a, {:var, x}}}, subst),
    do: {:stream, subst_layout(env, a, subst)}

  defp subst_layout(env, {:var, n}, subst) do
    case Map.get(subst, n) do
      nil ->
        if is_map(env.data) and Map.has_key?(env.data, n), do: {:data, n}, else: :opaque

      lay ->
        lay
    end
  end

  defp subst_layout(env, {:def, n}, subst), do: subst_layout(env, {:var, n}, subst)

  defp subst_layout(env, {:app, _, _} = t, subst) do
    {head, args} = spine(t, [])

    case subst_layout(env, head, subst) do
      {:data, name} -> {:data, name, Enum.map(args, &subst_layout(env, &1, subst))}
      other -> other
    end
  end

  defp subst_layout(_env, {:tparam, go}, _subst), do: {:tparam, go}
  defp subst_layout(_env, _, _), do: :opaque

  defp spine({:app, f, a}, acc), do: spine(f, [a | acc])
  defp spine(head, acc), do: {head, acc}

  defp unify(subst, {:var, n}, lay, tparams) do
    if n in tparams, do: put_pref(subst, n, lay), else: subst
  end

  defp unify(subst, {:ann, t, _}, lay, tparams), do: unify(subst, t, lay, tparams)

  defp unify(subst, {:prod, a, b}, {:pair, la, lb}, tparams) do
    subst |> unify(a, la, tparams) |> unify(b, lb, tparams)
  end

  defp unify(subst, {:app, _, _} = t, {:data, _name, args}, tparams) do
    {_head, spine_args} = spine(t, [])

    Enum.zip(spine_args, args)
    |> Enum.reduce(subst, fn {ast, lay}, subst -> unify(subst, ast, lay, tparams) end)
  end

  defp unify(subst, _ast, _lay, _tparams), do: subst

  defp put_pref(subst, n, lay) do
    case Map.get(subst, n) do
      nil -> Map.put(subst, n, lay)
      :opaque -> Map.put(subst, n, lay)
      _ -> subst
    end
  end

  defp runtime_src(env) do
    [
      if(MapSet.member?(env.needs, :nat), do: nat_src(env), else: ""),
      if(MapSet.member?(env.needs, :unit), do: unit_src(env), else: ""),
      if(MapSet.member?(env.needs, :pair), do: pair_src(env), else: ""),
      if(MapSet.member?(env.needs, :opt), do: opt_src(env), else: ""),
      if(MapSet.member?(env.needs, :stream), do: stream_src(env), else: ""),
      err_src(env)
    ]
    |> Enum.reject(&(&1 == ""))
    |> Enum.join("\n")
  end

  defp nat_src(env) do
    """
    // #{env.runtime.nat} is a non-negative arbitrary-precision integer.
    type #{env.runtime.nat} = *big.Int
    """
  end

  defp unit_src(env) do
    """
    // #{env.runtime.unit} is the one inhabitant of Unit.
    type #{env.runtime.unit} struct{}
    """
  end

  defp pair_src(env) do
    """
    // #{env.runtime.pair} is a pair. Fst and Snd are the two halves.
    type #{env.runtime.pair}[A any, B any] struct {
    \tFst A
    \tSnd B
    }
    """
  end

  defp opt_src(env) do
    """
    // #{env.runtime.opt} is an option. The zero value is none.
    type #{env.runtime.opt}[T any] struct {
    \tOk  bool
    \tVal T
    }
    """
  end

  defp stream_src(env) do
    s = env.runtime.stream
    p = env.runtime.pair
    e = env.runtime.err

    """
    // #{s} is a lazy stream. The seed is a value. Uncons applies the step once.
    type #{s}[T any] struct {
    \tseed any
    \tstep func(any) (#{p}[T, any], error)
    }

    // Uncons unfolds one element. A stream with no step is an error.
    func (s #{s}[T]) Uncons() (#{p}[T, #{s}[T]], error) {
    \tif s.step == nil {
    \t\treturn #{p}[T, #{s}[T]]{}, &#{e}{Def: "uncons", Reason: "stream"}
    \t}
    \tp, err := s.step(s.seed)
    \tif err != nil {
    \t\treturn #{p}[T, #{s}[T]]{}, err
    \t}
    \treturn #{p}[T, #{s}[T]]{Fst: p.Fst, Snd: #{s}[T]{seed: p.Snd, step: s.step}}, nil
    }
    """
  end

  defp err_src(env) do
    e = env.runtime.err
    s = env.runtime.sentinel

    """
    // #{s} is the sentinel for a refused run.
    var #{s} = errors.New("muro: run")

    // #{e} is a refused run. Unwrap returns #{s}.
    type #{e} struct {
    \tDef    string
    \tReason string
    }

    // Error describes the refused run.
    func (e *#{e}) Error() string {
    \tif e == nil {
    \t\treturn "muro: run"
    \t}
    \treturn "muro: run " + e.Def + " " + e.Reason
    }

    // Unwrap returns #{s}.
    func (e *#{e}) Unwrap() error {
    \tif e == nil {
    \t\treturn nil
    \t}
    \treturn #{s}
    }
    """
  end

  defp data_src(env) do
    env.data
    |> Map.values()
    |> Enum.sort_by(& &1.name)
    |> Enum.map_join("\n", &data_one(env, &1))
  end

  defp data_one(env, d) do
    tgo = Map.fetch!(env.type_go, d.name)
    params = Map.get(env.tparams, d.name, [])
    spec = type_spec(params)
    use = type_use(params)
    kind = rep_word(Map.get(env.reps, d.name))
    marker = "is" <> tgo

    ctors =
      Enum.map_join(d.ctors, "\n", fn c ->
        info = Map.fetch!(env.ctor, {d.name, c.name})
        ctor_src(env, info, tgo, spec, use, marker)
      end)

    """
    // #{tgo} is data #{d.name}, a sealed interface (#{kind}).
    type #{tgo}#{spec} interface {
    \t#{marker}()
    }

    #{ctors}
    """
  end

  defp type_spec([]), do: ""

  defp type_spec(params) do
    inner = Enum.map_join(params, ", ", fn %{go: go} -> "#{go} any" end)
    "[" <> inner <> "]"
  end

  defp type_use([]), do: ""

  defp type_use(params) do
    "[" <> Enum.map_join(params, ", ", & &1.go) <> "]"
  end

  defp rep_word({:enum, _}), do: "enumeration"
  defp rep_word({:value, _}), do: "unboxed value"
  defp rep_word({:boxed, _}), do: "boxed value"
  defp rep_word(_), do: "boxed value"

  defp ctor_src(env, info, tgo, spec, use, marker) do
    fields = align_fields(Enum.map(info.fields, fn f -> {f.go, go_type(env, f.lay)} end))

    struct_body =
      if fields == [] do
        "struct{}"
      else
        "struct {\n" <> Enum.join(fields, "\n") <> "\n}"
      end

    params =
      Enum.map_join(Enum.with_index(info.fields), ", ", fn {f, i} ->
        "p#{i} #{go_type(env, f.lay)}"
      end)

    lits =
      Enum.map_join(Enum.with_index(info.fields), ", ", fn {f, i} ->
        "#{f.go}: p#{i}"
      end)

    lit = if lits == "", do: "{}", else: "{#{lits}}"

    """
    // #{info.struct} is the #{info.ctor} constructor of #{tgo}.
    type #{info.struct}#{spec} #{struct_body}

    func (#{info.struct}#{use}) #{marker}() {}

    // #{info.fun} builds the #{info.ctor} constructor of #{tgo}.
    func #{info.fun}#{spec}(#{params}) #{tgo}#{use} {
    \treturn #{info.struct}#{use}#{lit}
    }
    """
  end

  defp align_fields([]), do: []

  defp align_fields(pairs) do
    width = pairs |> Enum.map(fn {n, _} -> String.length(n) end) |> Enum.max()

    Enum.map(pairs, fn {n, t} ->
      pad = width - String.length(n) + 1
      "\t#{n}#{String.duplicate(" ", pad)}#{t}"
    end)
  end

  defp atom_src(%{atoms: []}), do: ""

  defp atom_src(env) do
    tgo = env.atom_type
    marker = "is" <> tgo

    rows =
      Enum.map_join(env.atoms, "\n", fn name ->
        %{struct: sname, fun: fname} = Map.fetch!(env.atom_fun, name)

        """
        // #{sname} is the atom #{name}.
        type #{sname} struct{}

        func (#{sname}) #{marker}() {}

        // #{fname} builds the atom #{name}.
        func #{fname}() #{tgo} {
        \treturn #{sname}{}
        }
        """
      end)

    """
    // #{tgo} is the atom sort, a sealed interface.
    type #{tgo} interface {
    \t#{marker}()
    }

    #{rows}
    """
  end

  defp helpers_src(env) do
    @helper_keys
    |> Enum.filter(&MapSet.member?(env.helper_used, &1))
    |> Enum.map_join("\n", &helper_src(env, &1))
  end

  defp f32_runtime_go(fh) do
    """
    func #{fh.canon}(a float32) float32 {
    \tif (math.Float32bits(a) & 0x7FFFFFFF) > 0x7F800000 {
    \t\treturn math.Float32frombits(0x7FC00000)
    \t}
    \treturn a
    }

    func #{fh.neg}(a float32) float32 {
    \treturn math.Float32frombits(math.Float32bits(a) ^ 0x80000000)
    }

    func #{fh.add}(a, b float32) float32 {
    \treturn #{fh.canon}(a + b)
    }

    func #{fh.sub}(a, b float32) float32 {
    \treturn #{fh.canon}(a - b)
    }

    func #{fh.mul}(a, b float32) float32 {
    \treturn #{fh.canon}(a * b)
    }

    func #{fh.div}(a, b float32) float32 {
    \treturn #{fh.canon}(a / b)
    }

    func #{fh.min}(a, b float32) float32 {
    \tab := math.Float32bits(a)
    \tbb := math.Float32bits(b)
    \tan := (ab & 0x7FFFFFFF) > 0x7F800000
    \tbn := (bb & 0x7FFFFFFF) > 0x7F800000
    \tif an && bn {
    \t\treturn math.Float32frombits(0x7FC00000)
    \t}
    \tif an {
    \t\treturn b
    \t}
    \tif bn {
    \t\treturn a
    \t}
    \tif a < b {
    \t\treturn a
    \t}
    \tif b < a {
    \t\treturn b
    \t}
    \tif (ab >> 31) == 1 {
    \t\treturn a
    \t}
    \treturn b
    }

    func #{fh.max}(a, b float32) float32 {
    \tab := math.Float32bits(a)
    \tbb := math.Float32bits(b)
    \tan := (ab & 0x7FFFFFFF) > 0x7F800000
    \tbn := (bb & 0x7FFFFFFF) > 0x7F800000
    \tif an && bn {
    \t\treturn math.Float32frombits(0x7FC00000)
    \t}
    \tif an {
    \t\treturn b
    \t}
    \tif bn {
    \t\treturn a
    \t}
    \tif a > b {
    \t\treturn a
    \t}
    \tif b > a {
    \t\treturn b
    \t}
    \tif (ab >> 31) == 0 {
    \t\treturn a
    \t}
    \treturn b
    }

    func #{fh.rsqrt}(a float32) float32 {
    \tbits := math.Float32bits(a)
    \tmag := bits & 0x7FFFFFFF
    \tif mag > 0x7F800000 {
    \t\treturn math.Float32frombits(0x7FC00000)
    \t}
    \tif mag == 0 {
    \t\tif (bits >> 31) == 1 {
    \t\t\treturn math.Float32frombits(0xFF800000)
    \t\t}
    \t\treturn math.Float32frombits(0x7F800000)
    \t}
    \tif (bits >> 31) == 1 {
    \t\treturn math.Float32frombits(0x7FC00000)
    \t}
    \tif mag == 0x7F800000 {
    \t\treturn math.Float32frombits(0)
    \t}
    \treturn #{fh.canon}(float32(1.0 / math.Sqrt(float64(a))))
    }
    """
  end

  defp emit_gfold2_go(env, fun, go, guards, plan) do
    param_vars =
      env.param_gos
      |> Enum.with_index()
      |> Map.new(fn {gname, idx} -> {idx, gname} end)

    xs_g = Map.fetch!(param_vars, plan.xs_idx)
    ys_g = Map.fetch!(param_vars, plan.ys_idx)
    same_vec? = plan.xs_idx == plan.ys_idx

    elem = Map.get(plan, :elem, :f32)
    go_elem = if elem == :f32, do: "float32", else: "uint32"
    vec_ty = go_type(env, {:data, "Vec", [elem, :opaque]})
    vnil_info = Map.fetch!(env.ctor, {"Vec", "vnil"})
    vcons_info = Map.fetch!(env.ctor, {"Vec", "vcons"})
    vnil_struct = struct_type(env, vnil_info, [elem])
    vcons_struct = struct_type(env, vcons_info, [elem])
    [f0, f1, f2] = vcons_info.fields

    {xs_arr, env} = fresh(env, "muroXS")
    {cx_v, env} = fresh(env, "muroC")
    {nx_v, env} = fresh(env, "muroNode")

    {ys_arr, cy_v, ny_v, env} =
      if same_vec? do
        {xs_arr, nil, nil, env}
      else
        {ys_a, env} = fresh(env, "muroYS")
        {cy, env} = fresh(env, "muroC")
        {ny, env} = fresh(env, "muroNode")
        {ys_a, cy, ny, env}
      end

    {n_v, env} = fresh(env, "muroN")
    {out_v, env} = fresh(env, "muroOut")
    {i_v, env} = fresh(env, "muroI")
    {j_v, env} = fresh(env, "muroJ")
    {k_v, env} = fresh(env, "muroK")
    {res_v, env} = fresh(env, "muroRes")

    step_used = Muro.Emit.Gfold2.used_ids(plan.step)
    {xi_v, env} = fresh(env, "muroGF#{plan.xi_id}")
    {yi_v, env} = fresh(env, "muroGF#{plan.yi_id}")
    {xj_v, env} = fresh(env, "muroGF#{plan.xj_id}")
    {yj_v, env} = fresh(env, "muroGF#{plan.yj_id}")
    {acc_v, env} = fresh(env, "muroGF#{plan.acc_id}")

    gf_vars =
      param_vars
      |> Map.put(plan.xi_id, xi_v)
      |> Map.put(plan.yi_id, yi_v)
      |> Map.put(plan.xj_id, xj_v)
      |> Map.put(plan.yj_id, yj_v)
      |> Map.put(plan.acc_id, acc_v)

    {zero_stmts, zero_expr, env, tmp0} = go_gf_emit(plan.zero, gf_vars, env, 0, 2)
    {step_stmts, step_expr, env, _tmp1} = go_gf_emit(plan.step, gf_vars, env, tmp0, 3)

    extract_xs = [
      {1, "var #{xs_arr} []#{go_elem}"},
      {1, "for #{cx_v} := #{xs_g}; ; {"},
      {2, "switch #{nx_v} := #{cx_v}.(type) {"},
      {2, "case #{vcons_struct}:"},
      {3, "#{xs_arr} = append(#{xs_arr}, #{nx_v}.#{f1.go})"},
      {3, "#{cx_v} = #{nx_v}.#{f2.go}"},
      {2, "default:"},
      {3, "#{cx_v} = nil"},
      {2, "}"},
      {2, "if #{cx_v} == nil {"},
      {3, "break"},
      {2, "}"},
      {1, "}"}
    ]

    extract_ys =
      if same_vec? do
        []
      else
        [
          {1, "var #{ys_arr} []#{go_elem}"},
          {1, "for #{cy_v} := #{ys_g}; ; {"},
          {2, "switch #{ny_v} := #{cy_v}.(type) {"},
          {2, "case #{vcons_struct}:"},
          {3, "#{ys_arr} = append(#{ys_arr}, #{ny_v}.#{f1.go})"},
          {3, "#{cy_v} = #{ny_v}.#{f2.go}"},
          {2, "default:"},
          {3, "#{cy_v} = nil"},
          {2, "}"},
          {2, "if #{cy_v} == nil {"},
          {3, "break"},
          {2, "}"},
          {1, "}"}
        ]
      end

    len_lines =
      if same_vec? do
        [{1, "#{n_v} := len(#{xs_arr})"}]
      else
        [
          {1, "#{n_v} := len(#{xs_arr})"},
          {1, "if len(#{ys_arr}) < #{n_v} {"},
          {2, "#{n_v} = len(#{ys_arr})"},
          {1, "}"}
        ]
      end

    xi_line =
      if MapSet.member?(step_used, plan.xi_id),
        do: [{2, "#{xi_v} := #{xs_arr}[#{i_v}]"}],
        else: []

    yi_line =
      if MapSet.member?(step_used, plan.yi_id),
        do: [{2, "#{yi_v} := #{ys_arr}[#{i_v}]"}],
        else: []

    xj_line =
      if MapSet.member?(step_used, plan.xj_id),
        do: [{3, "#{xj_v} := #{xs_arr}[#{j_v}]"}],
        else: []

    yj_line =
      if MapSet.member?(step_used, plan.yj_id),
        do: [{3, "#{yj_v} := #{ys_arr}[#{j_v}]"}],
        else: []

    loop_lines =
      [
        {1, "#{out_v} := make([]#{go_elem}, #{n_v})"},
        {1, "for #{i_v} := 0; #{i_v} < #{n_v}; #{i_v}++ {"}
      ] ++
        xi_line ++
        yi_line ++
        zero_stmts ++
        [
          {2, "#{acc_v} := #{zero_expr}"},
          {2, "for #{j_v} := 0; #{j_v} < #{n_v}; #{j_v}++ {"}
        ] ++
        xj_line ++
        yj_line ++
        step_stmts ++
        [
          {3, "#{acc_v} = #{step_expr}"},
          {2, "}"},
          {2, "#{out_v}[#{i_v}] = #{acc_v}"},
          {1, "}"},
          {1, "var #{res_v} #{vec_ty} = #{vnil_struct}{}"},
          {1, "for #{k_v} := 0; #{k_v} < #{n_v}; #{k_v}++ {"},
          {2,
           "#{res_v} = #{vcons_struct}{#{f0.go}: big.NewInt(int64(#{k_v})), #{f1.go}: #{out_v}[#{n_v}-1-#{k_v}], #{f2.go}: #{res_v}}"},
          {1, "}"},
          {1, "return #{res_v}, nil"}
        ]

    lines = guards ++ extract_xs ++ extract_ys ++ len_lines ++ loop_lines
    env = mark(env, :nat)
    {:ok, %{env | src: nil}, fun_text(fun, go, env, lines)}
  end

  defp go_gf_ty(:f32), do: "float32"
  defp go_gf_ty(:wbool), do: "bool"
  defp go_gf_ty(:u8), do: "uint8"
  defp go_gf_ty(:u32), do: "uint32"
  defp go_gf_ty(:u64), do: "uint64"
  defp go_gf_ty(:i64), do: "int64"

  defp go_gf_emit({:var, id, _ty}, vars, env, tmp, _ind),
    do: {[], Map.fetch!(vars, id), env, tmp}

  defp go_gf_emit({:flit, bits}, _vars, env, tmp, _ind) do
    hex = bits |> Integer.to_string(16) |> String.pad_leading(8, "0")
    {[], "math.Float32frombits(0x#{hex})", env, tmp}
  end

  defp go_gf_emit({:fop1, op, a}, vars, env, tmp, ind) do
    {sa, ea, env, tmp} = go_gf_emit(a, vars, env, tmp, ind)
    fn_name = if op == :fneg, do: env.f32_helpers.neg, else: env.f32_helpers.rsqrt
    {sa, "#{fn_name}(#{ea})", env, tmp}
  end

  defp go_gf_emit({:fop2, op, a, b}, vars, env, tmp, ind) do
    {sa, ea, env, tmp} = go_gf_emit(a, vars, env, tmp, ind)
    {sb, eb, env, tmp} = go_gf_emit(b, vars, env, tmp, ind)
    fh = env.f32_helpers

    fn_name =
      case op do
        :fadd -> fh.add
        :fsub -> fh.sub
        :fmul -> fh.mul
        :fdiv -> fh.div
        :fmin -> fh.min
        :fmax -> fh.max
      end

    {sa ++ sb, "#{fn_name}(#{ea}, #{eb})", env, tmp}
  end

  defp go_gf_emit({:fcmp, op, a, b}, vars, env, tmp, ind) do
    {sa, ea, env, tmp} = go_gf_emit(a, vars, env, tmp, ind)
    {sb, eb, env, tmp} = go_gf_emit(b, vars, env, tmp, ind)
    sym = if op == :flt, do: "<", else: "<="
    {sa ++ sb, "((#{ea}) #{sym} (#{eb}))", env, tmp}
  end

  defp go_gf_emit({:wbool, true}, _vars, env, tmp, _ind), do: {[], "true", env, tmp}
  defp go_gf_emit({:wbool, false}, _vars, env, tmp, _ind), do: {[], "false", env, tmp}

  defp go_gf_emit({:wlit, :i64, n}, _vars, env, tmp, _ind) do
    if n >= 9_223_372_036_854_775_808,
      do: {[], "int64(#{n - 18_446_744_073_709_551_616})", env, tmp},
      else: {[], "int64(#{n})", env, tmp}
  end

  defp go_gf_emit({:wlit, k, n}, _vars, env, tmp, _ind),
    do: {[], "#{go_gf_ty(k)}(#{n})", env, tmp}

  defp go_gf_emit({:wop1, _k, :not, a}, vars, env, tmp, ind) do
    {sa, ea, env, tmp} = go_gf_emit(a, vars, env, tmp, ind)
    {sa, "(^(#{ea}))", env, tmp}
  end

  defp go_gf_emit({:wop2, k, op, a, b}, vars, env, tmp, ind) do
    {sa, ea, env, tmp} = go_gf_emit(a, vars, env, tmp, ind)
    {sb, eb, env, tmp} = go_gf_emit(b, vars, env, tmp, ind)
    sym = %{add: "+", sub: "-", mul: "*", and: "&", or: "|", xor: "^"}[op]

    if op in [:add, :sub, :mul] do
      {na, ea, env, tmp} = go_gf_nonconst(ea, env, tmp, ind)
      {nb, eb, env, tmp} = go_gf_nonconst(eb, env, tmp, ind)

      expr =
        if k == :i64 do
          "int64(uint64(#{ea}) #{sym} uint64(#{eb}))"
        else
          "((#{ea}) #{sym} (#{eb}))"
        end

      {sa ++ sb ++ na ++ nb, expr, env, tmp}
    else
      {sa ++ sb, "((#{ea}) #{sym} (#{eb}))", env, tmp}
    end
  end

  defp go_gf_emit({:wcmp, _k, op, a, b}, vars, env, tmp, ind) do
    {sa, ea, env, tmp} = go_gf_emit(a, vars, env, tmp, ind)
    {sb, eb, env, tmp} = go_gf_emit(b, vars, env, tmp, ind)
    sym = %{eq: "==", lt: "<", le: "<="}[op]
    {sa ++ sb, "((#{ea}) #{sym} (#{eb}))", env, tmp}
  end

  defp go_gf_emit({:wshift, k, op, a, amt}, vars, env, tmp, ind) do
    w = Muro.Emit.Gfold2.word_width(k)

    if amt >= w and not (op == :shr and k == :i64) do
      {[], "#{go_gf_ty(k)}(0)", env, tmp}
    else
      {sa, ea, env, tmp} = go_gf_emit(a, vars, env, tmp, ind)

      cond do
        amt == 0 ->
          {sa, "(#{ea})", env, tmp}

        amt < w and op == :shl ->
          {na, ea, env, tmp} = go_gf_nonconst(ea, env, tmp, ind)

          expr =
            if k == :i64,
              do: "int64(uint64(#{ea}) << #{amt})",
              else: "((#{ea}) << #{amt})"

          {sa ++ na, expr, env, tmp}

        amt < w and op == :shr ->
          {sa, "((#{ea}) >> #{amt})", env, tmp}

        true ->
          {sa, "((#{ea}) >> 63)", env, tmp}
      end
    end
  end

  defp go_gf_emit({:let, id, _ty, rhs, body}, vars, env, tmp, ind) do
    if MapSet.member?(Muro.Emit.Gfold2.used_ids(body), id) do
      {sr, er, env, tmp} = go_gf_emit(rhs, vars, env, tmp, ind)
      {v, env} = fresh(env, "muroGF#{id}")
      {sb, eb, env, tmp} = go_gf_emit(body, Map.put(vars, id, v), env, tmp, ind)
      {sr ++ [{ind, "#{v} := #{er}"}] ++ sb, eb, env, tmp}
    else
      go_gf_emit(body, vars, env, tmp, ind)
    end
  end

  defp go_gf_emit({:if, c, t, f, ty}, vars, env, tmp, ind) do
    {sc, ec, env, tmp} = go_gf_emit(c, vars, env, tmp, ind)
    {st_l, et, env, tmp} = go_gf_emit(t, vars, env, tmp, ind + 1)
    {sf_l, ef, env, tmp} = go_gf_emit(f, vars, env, tmp, ind + 1)
    {out, env} = fresh(env, "muroGFT#{tmp}")

    if_lines =
      [{ind, "var #{out} #{go_gf_ty(ty)}"}, {ind, "if #{ec} {"}] ++
        st_l ++
        [{ind + 1, "#{out} = #{et}"}, {ind, "} else {"}] ++
        sf_l ++
        [{ind + 1, "#{out} = #{ef}"}, {ind, "}"}]

    {sc ++ if_lines, out, env, tmp + 1}
  end

  defp go_gf_nonconst(expr, env, tmp, ind) do
    if ident?(expr) do
      {[], expr, env, tmp}
    else
      {v, env} = fresh(env, "muroGFT#{tmp}")
      {[{ind, "#{v} := #{expr}"}], v, env, tmp + 1}
    end
  end

  defp helper_src(env, key), do: helper_body(env, key, Map.fetch!(env.helpers, key))

  defp helper_body(_env, :nat_lit, name) do
    """
    func #{name}(dec string) *big.Int {
    \tn, ok := new(big.Int).SetString(dec, 10)
    \tif !ok || n.Sign() < 0 {
    \t\treturn big.NewInt(0)
    \t}
    \treturn n
    }
    """
  end

  defp helper_body(_env, :bsub, name) do
    """
    func #{name}(s []byte, off, n uint64) []byte {
    \tif s == nil {
    \t\treturn nil
    \t}
    \tl := uint64(len(s))
    \tif off > l || n > l-off {
    \t\treturn nil
    \t}
    \treturn s[int(off) : int(off)+int(n)]
    }
    """
  end

  defp helper_body(env, :bget, name) do
    o = env.runtime.opt

    """
    func #{name}(s []byte, i uint64) #{o}[uint8] {
    \tif s == nil || i >= uint64(len(s)) {
    \t\treturn #{o}[uint8]{}
    \t}
    \treturn #{o}[uint8]{Ok: true, Val: s[int(i)]}
    }
    """
  end

  defp helper_body(_env, :btil, name) do
    """
    func #{name}(s []byte, b byte) []byte {
    \tfor i, c := range s {
    \t\tif c == b {
    \t\t\treturn s[:i]
    \t\t}
    \t}
    \treturn s
    }
    """
  end

  defp helper_body(_env, :baft, name) do
    """
    func #{name}(s []byte, b byte) []byte {
    \tfor i, c := range s {
    \t\tif c == b {
    \t\t\treturn s[i+1:]
    \t\t}
    \t}
    \treturn nil
    }
    """
  end

  defp helper_body(_env, :bcat, name) do
    """
    func #{name}(a, b []byte) []byte {
    \tn := len(a) + len(b)
    \tif len(a) > 0 && n < len(b) {
    \t\treturn nil
    \t}
    \tout := make([]byte, 0, n)
    \tout = append(out, a...)
    \tout = append(out, b...)
    \treturn out
    }
    """
  end

  defp helper_body(env, key, name) do
    cond do
      key in [:of_u8, :of_u32, :of_u64, :of_i64] ->
        of_src(name, key)

      key in [:ton_u8, :ton_u32, :ton_u64, :ton_i64] ->
        ton_src(name, key)

      key in [:shl_u8, :shl_u32, :shl_u64, :shl_i64, :shr_u8, :shr_u32, :shr_u64, :shr_i64] ->
        shift_src(name, key)

      key in [
        :cadd_u8,
        :cadd_u32,
        :cadd_u64,
        :cadd_i64,
        :csub_u8,
        :csub_u32,
        :csub_u64,
        :csub_i64,
        :cmul_u8,
        :cmul_u32,
        :cmul_u64,
        :cmul_i64,
        :div_u8,
        :div_u32,
        :div_u64,
        :div_i64,
        :rem_u8,
        :rem_u32,
        :rem_u64,
        :rem_i64
      ] ->
        arith_src(env, name, key)

      true ->
        ""
    end
  end

  defp of_src(name, key) do
    k = word_key(key)
    bits = bits(k)
    ty = word_go(k)
    conv = if k == :i64, do: "int64(r.Uint64())", else: "#{ty}(r.Uint64())"

    """
    func #{name}(n *big.Int) #{ty} {
    \tif n == nil || n.Sign() < 0 {
    \t\treturn 0
    \t}
    \tm := new(big.Int).Lsh(big.NewInt(1), #{bits})
    \tr := new(big.Int).Mod(new(big.Int).Set(n), m)
    \treturn #{conv}
    }
    """
  end

  defp ton_src(name, key) do
    k = word_key(key)
    ty = word_go(k)
    arg = if k == :i64, do: "uint64(x)", else: "uint64(x)"

    """
    func #{name}(x #{ty}) *big.Int {
    \treturn new(big.Int).SetUint64(#{arg})
    }
    """
  end

  defp shift_src(name, key) do
    [op, k] = split_key(key)
    ty = word_go(k)
    width = bits(k)

    body =
      cond do
        op == :shr and k == :i64 ->
          """
          \tif n == nil || n.Sign() < 0 || n.Cmp(big.NewInt(#{width})) >= 0 {
          \t\tif x < 0 {
          \t\t\treturn -1
          \t\t}
          \t\treturn 0
          \t}
          \treturn x >> n.Uint64()
          """

        op == :shl and k == :i64 ->
          """
          \tif n == nil || n.Sign() < 0 || n.Cmp(big.NewInt(#{width})) >= 0 {
          \t\treturn 0
          \t}
          \treturn int64(uint64(x) << n.Uint64())
          """

        op == :shl ->
          """
          \tif n == nil || n.Sign() < 0 || n.Cmp(big.NewInt(#{width})) >= 0 {
          \t\treturn 0
          \t}
          \treturn x << n.Uint64()
          """

        true ->
          """
          \tif n == nil || n.Sign() < 0 || n.Cmp(big.NewInt(#{width})) >= 0 {
          \t\treturn 0
          \t}
          \treturn x >> n.Uint64()
          """
      end

    """
    func #{name}(x #{ty}, n *big.Int) #{ty} {
    #{body}}
    """
  end

  defp arith_src(env, name, key) do
    [op, ks] = split_key(key)
    k = ks
    ty = word_go(k)
    o = env.runtime.opt
    ret = "#{o}[#{ty}]"
    none = "#{o}[#{ty}]{}"
    some = fn v -> "#{o}[#{ty}]{Ok: true, Val: #{v}}" end

    body =
      case {op, k} do
        {:cadd, :i64} ->
          """
          \tr := int64(uint64(x) + uint64(y))
          \tif (x^y) >= 0 && (x^r) < 0 {
          \t\treturn #{none}
          \t}
          \treturn #{some.("r")}
          """

        {:csub, :i64} ->
          """
          \tr := int64(uint64(x) - uint64(y))
          \tif (x^y) < 0 && (x^r) < 0 {
          \t\treturn #{none}
          \t}
          \treturn #{some.("r")}
          """

        {:cmul, :i64} ->
          """
          \tp := new(big.Int).Mul(big.NewInt(x), big.NewInt(y))
          \tmin := new(big.Int).Neg(new(big.Int).Lsh(big.NewInt(1), 63))
          \tmax := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 63), big.NewInt(1))
          \tif p.Cmp(min) < 0 || p.Cmp(max) > 0 {
          \t\treturn #{none}
          \t}
          \tif p.Sign() < 0 {
          \t\tq := new(big.Int).Neg(p)
          \t\tif q.BitLen() == 64 {
          \t\t\treturn #{some.("int64(-1) << 63")}
          \t\t}
          \t\treturn #{some.("-int64(q.Uint64())")}
          \t}
          \treturn #{some.("int64(p.Uint64())")}
          """

        {:div, :i64} ->
          """
          \tif y == 0 || (x == int64(-1)<<63 && y == -1) {
          \t\treturn #{none}
          \t}
          \treturn #{some.("x / y")}
          """

        {:rem, :i64} ->
          """
          \tif y == 0 || (x == int64(-1)<<63 && y == -1) {
          \t\treturn #{none}
          \t}
          \treturn #{some.("x % y")}
          """

        {:cadd, _} ->
          """
          \ts := x + y
          \tif s < x {
          \t\treturn #{none}
          \t}
          \treturn #{some.("s")}
          """

        {:csub, _} ->
          """
          \tif y > x {
          \t\treturn #{none}
          \t}
          \treturn #{some.("x - y")}
          """

        {:cmul, :u8} ->
          """
          \tif uint16(x)*uint16(y) > 255 {
          \t\treturn #{none}
          \t}
          \treturn #{some.("x * y")}
          """

        {:cmul, :u32} ->
          """
          \tif uint64(x)*uint64(y) > 4294967295 {
          \t\treturn #{none}
          \t}
          \treturn #{some.("x * y")}
          """

        {:cmul, :u64} ->
          """
          \tif x != 0 && y > ^uint64(0)/x {
          \t\treturn #{none}
          \t}
          \treturn #{some.("x * y")}
          """

        {:div, _} ->
          """
          \tif y == 0 {
          \t\treturn #{none}
          \t}
          \treturn #{some.("x / y")}
          """

        {:rem, _} ->
          """
          \tif y == 0 {
          \t\treturn #{none}
          \t}
          \treturn #{some.("x % y")}
          """
      end

    """
    func #{name}(x, y #{ty}) #{ret} {
    #{body}}
    """
  end

  defp split_key(key) do
    [op, k] = key |> Atom.to_string() |> String.split("_", parts: 2)
    [String.to_atom(op), String.to_atom(k)]
  end

  defp word_key(key) do
    key |> Atom.to_string() |> String.split("_") |> List.last() |> String.to_atom()
  end
end
