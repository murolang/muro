defmodule Muro.Emit.Haskell do
  @moduledoc false

  # Haskell image of the `data` types and closed `run` functions of a book.
  #
  # The image is `Muro.IR.elaborate/2` with `closures: true`. One module,
  # `Safe`, `NoImplicitPrelude`, strict fields and strict bindings.
  # A stream field is lazy (`~`), and so is a pair or option field, so a
  # guarded stream is an ordinary lazy value. Muro's checker already
  # guarantees affinity. GHC's `LinearTypes` means exactly once, which is
  # stronger than muro's affine grade (at most once), so this module does
  # not enable that extension.
  #
  # Forcing matches `Muro.IR.Eval`. Every non-codata value is evaluated
  # when Eval would evaluate it. A stream stays lazy only when the layout
  # is positively a stream. An unknown or opaque layout is forced too:
  # at least to weak head normal form, and deeply when the Haskell type
  # can take a `Muro__Force` instance without a constraint on a type
  # parameter. A signature carries no `Muro__Force` constraint: `nothing`
  # does not determine the parameter, and a bang already enters the
  # value. `Muro__Force` is the one deep force. Pair and option fields
  # stay lazy so a stream can sit in them, and the class instance walks
  # those fields. A string is forced down its spine, because a bang
  # stops at the first cons.
  #
  # `NoGeneralizedNewtypeDeriving` is required: GHC2021 enables that
  # extension, and `Safe` rejects it.

  alias Muro.Emit.NatPrim
  alias Muro.IR

  @half 9_223_372_036_854_775_808
  @u64 18_446_744_073_709_551_616
  @i64_min -9_223_372_036_854_775_808
  @i64_max 9_223_372_036_854_775_807

  @refuse_kinds [:session, :choreography, :family, :temporal, :conform, :meet]

  @keywords MapSet.new(~w(
    case class data default deriving do else foreign if import in infix infixl infixr
    instance let module newtype of then type where as hiding qualified forall mdo rec
    proc family role pattern stock anyclass via group by using static ccall stdcall
    capi prim javascript interruptible unsafe safe export
  ))

  @qualifiers ~w(MuroP MuroNat MuroWord MuroInt MuroBits)

  @doc false
  def render(book, path, opts \\ [])

  def render(book, path, opts) when is_list(book) and is_binary(path) and is_list(opts) do
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    with :ok <- Muro.Fail.refuse_emit(book),
         :ok <- refuse_kinds(book),
         {:ok, image} <- compile(book, path) do
      {:ok, source(image, path)}
    end
  end

  def render(_book, path, _opts) when is_binary(path), do: {:error, "#{path} has no run to emit"}

  defp refuse_kinds(book) do
    case Enum.find(book, &(Map.get(&1, :kind) in @refuse_kinds)) do
      nil -> :ok
      decl -> {:error, located(decl, "haskell: #{decl.kind} #{decl.name} is not emitted")}
    end
  end

  defp compile(book, path) do
    data_defs = Enum.filter(book, &(Map.get(&1, :kind) == :data))
    has_run = Enum.any?(book, &(Map.get(&1, :mode) == :run))

    cond do
      not has_run and data_defs == [] ->
        {:error, "#{path} has no run to emit"}

      true ->
        funs = if has_run, do: IR.elaborate(book, closures: true), else: {:ok, []}

        case funs do
          {:ok, funs} -> build(book, data_defs, Enum.map(funs, &IR.normalize_fun/1), path)
          {:error, reason} -> {:error, elab_error(reason)}
        end
    end
  end

  defp elab_error({:named, reason, name}) when is_binary(reason),
    do: "haskell: #{label(reason)} in #{name}"

  defp elab_error(reason) when is_binary(reason), do: "haskell: #{label(reason)}"
  defp elab_error(_), do: "haskell: unsupported"

  defp label("c:" <> rest), do: rest
  defp label(other), do: other

  defp build(book, data_defs, funs, path) do
    data = Map.new(data_defs, &{&1.name, &1})
    atoms = Muro.Ast.atoms(book)

    with :ok <- check_atoms(atoms, data) do
      used = reserved()
      {type_hs, used} = claim_types(data_defs, atoms, used)
      {ctors, used} = claim_ctors(data_defs, atoms, type_hs, used)
      {fun_hs, used} = claim_funs(funs, used)
      tparams = claim_tparams(data_defs, atoms)

      env = %{
        book: book,
        path: path,
        data: data,
        order: Enum.map(data_defs, & &1.name),
        atoms: atoms,
        type_hs: type_hs,
        ctors: ctors,
        tparams: tparams,
        funs: funs,
        fun_by: Map.new(funs, &{fun_key(&1), &1}),
        fun_hs: fun_hs,
        used: used,
        globals: used,
        locals: %{},
        erased: MapSet.new(),
        fun: nil,
        tmp: 0,
        cur_tparams: %{}
      }

      with {:ok, fields} <- data_fields(env),
           env = Map.put(env, :fields, fields),
           env = Map.put(env, :no_derive, no_derive(env)) do
        data_src = data_source(env)

        case runs_source(env) do
          {:ok, fun_src, exported} ->
            {:ok, %{data: data_src, funs: fun_src, exported: exported, env: env}}

          {:error, _} = err ->
            err
        end
      end
    end
  end

  defp check_atoms([], _data), do: :ok

  defp check_atoms(_atoms, data) do
    if Map.has_key?(data, "Atom"), do: {:error, "haskell: unsupported in Atom"}, else: :ok
  end

  defp generated?(fun), do: Map.get(fun, :generated, false) == true
  defp fun_key(fun), do: if(generated?(fun), do: {:gen, fun.name}, else: fun.name)

  # -- names -----------------------------------------------------------------

  defp reserved do
    MapSet.new(
      @qualifiers ++
        ["muro__force", "Muro__Force", "Muro__Empty"] ++
        helper_names() ++ MapSet.to_list(@keywords)
    )
  end

  defp claim_types(data_defs, atoms, used) do
    names = Enum.map(data_defs, & &1.name) ++ if(atoms == [], do: [], else: ["Atom"])

    Enum.reduce(names, {%{}, used}, fn name, {map, used} ->
      {hs, used} = claim(type_base(name), used)
      {Map.put(map, name, hs), used}
    end)
  end

  defp claim_ctors(data_defs, atoms, type_hs, used) do
    rows =
      Enum.flat_map(data_defs, fn d ->
        Enum.map(d.ctors, &{d.name, &1.name})
      end)

    rows = rows ++ Enum.map(atoms, &{"Atom", &1})

    Enum.reduce(rows, {%{}, used}, fn {dname, cname}, {map, used} ->
      base = Map.fetch!(type_hs, dname) <> "_" <> ctor_body(cname)
      {hs, used} = claim(base, used)
      {Map.put(map, {dname, cname}, hs), used}
    end)
  end

  defp claim_funs(funs, used) do
    {src, gen} = Enum.split_with(funs, &(not generated?(&1)))

    {map, used} =
      Enum.reduce(src, {%{}, used}, fn fun, {map, used} ->
        {hs, used} = claim(value_base(fun.name), used)
        {Map.put(map, fun.name, hs), used}
      end)

    Enum.reduce(gen, {map, used}, fn fun, {map, used} ->
      {hs, used} = claim(value_base("muro_" <> fun.name), used)
      {Map.put(map, {:gen, fun.name}, hs), used}
    end)
  end

  defp claim_tparams(data_defs, atoms) do
    rows = data_defs ++ if(atoms == [], do: [], else: [atom_decl()])

    Map.new(rows, fn d ->
      {names, _} =
        Enum.map_reduce(type_params(d), MapSet.new(), fn name, used ->
          {hs, used} = claim(tvar_base(name), used)
          {{name, hs}, used}
        end)

      {d.name, Map.new(names)}
    end)
  end

  defp atom_decl, do: %{name: "Atom", params: []}

  defp claim(base, used) do
    if MapSet.member?(used, base),
      do: claim_n(base, used, 2),
      else: {base, MapSet.put(used, base)}
  end

  defp claim_n(base, used, n) do
    cand = base <> "_" <> Integer.to_string(n)

    if MapSet.member?(used, cand),
      do: claim_n(base, used, n + 1),
      else: {cand, MapSet.put(used, cand)}
  end

  defp type_base(name) do
    enc = Muro.Emit.Name.encode(name)

    cond do
      enc =~ ~r/^[A-Z]/ -> enc
      enc =~ ~r/^[a-z]/ -> upfirst(enc) <> "'"
      true -> "N" <> enc
    end
  end

  defp ctor_body(name), do: type_base(name)

  defp value_base(name) do
    enc = Muro.Emit.Name.encode(name)

    cond do
      enc == "" -> "v_c"
      MapSet.member?(@keywords, enc) -> enc <> "_k"
      enc =~ ~r/^[a-z]/ -> enc
      enc =~ ~r/^[A-Z]/ -> downfirst(enc) <> "_c"
      true -> "v" <> enc <> "_c"
    end
  end

  defp tvar_base(name) do
    enc = Muro.Emit.Name.encode(name)

    cond do
      enc == "" -> "a"
      MapSet.member?(@keywords, enc) -> enc <> "_k"
      enc =~ ~r/^[a-z]/ -> enc
      enc =~ ~r/^[A-Z]/ -> downfirst(enc) <> "_c"
      true -> "a" <> enc
    end
  end

  defp upfirst(s) do
    {a, b} = String.split_at(s, 1)
    String.upcase(a) <> b
  end

  defp downfirst(s) do
    {a, b} = String.split_at(s, 1)
    String.downcase(a) <> b
  end

  defp module_name(path) do
    path
    |> Path.basename(".muro")
    |> String.split(~r/[^0-9A-Za-z]+/, trim: true)
    |> Enum.map_join(fn part ->
      {first, rest} = String.split_at(part, 1)
      String.upcase(first) <> rest
    end)
    |> case do
      "" -> "Book"
      <<c, _::binary>> = base when c in ?0..?9 -> "Muro" <> base
      base -> base
    end
  end

  # -- data ------------------------------------------------------------------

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

  defp type_type?(:typ), do: true
  defp type_type?({:ann, t, _}), do: type_type?(t)
  defp type_type?(_), do: false

  defp telescope(t), do: telescope(t, [])
  defp telescope({:pi, q, a, x, b}, acc), do: telescope(b, [{q, a, x} | acc])
  defp telescope(_t, acc), do: Enum.reverse(acc)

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
            kind -> {:halt, {:error, located(d, "haskell: #{kind} in #{dname}")}}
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
  defp ast_lay(_env, :empty, _), do: :empty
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

  defp ast_lay(env, {:stream, a}, tp), do: {:stream, ast_lay(env, a, tp)}

  defp ast_lay(env, {:nu, x, {:prod, a, {:var, x}}}, tp), do: {:stream, ast_lay(env, a, tp)}

  defp ast_lay(env, {:var, n}, tp) do
    cond do
      MapSet.member?(tp, n) -> {:tparam, n}
      Map.has_key?(env.data, n) -> {:data, n, []}
      true -> :opaque
    end
  end

  defp ast_lay(env, {:def, n}, tp), do: ast_lay(env, {:var, n}, tp)

  # The full application spine, including value indices. `hs_ty/2` keeps
  # the `Type` parameters. Compacting here and indexing with the full
  # telescope drops a `Type` parameter that sits after a value parameter:
  # `Foo (n : Nat) (A : Type)` would be printed `Foo` instead of `Foo a`.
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

  defp lay_problem(t) when is_list(t), do: Enum.find_value(t, &lay_problem/1)
  defp lay_problem(:opaque), do: "opaque"
  defp lay_problem(:erased), do: "erased"
  defp lay_problem(:empty), do: nil
  defp lay_problem({:fn, a, b}), do: lay_problem(a) || lay_problem(b)
  defp lay_problem({:pair, a, b}), do: lay_problem(a) || lay_problem(b)
  defp lay_problem({:stream, a}), do: lay_problem(a)
  defp lay_problem({:opt, a}), do: lay_problem(a)
  # An opaque data argument is an index the IR could not give a layout,
  # or a type parameter it erased. The index is not a Haskell parameter.
  # A type parameter is recovered from the source type for signatures.
  defp lay_problem({:data, _, args}) when is_list(args) do
    Enum.find_value(args, fn
      :opaque -> nil
      a -> lay_problem(a)
    end)
  end

  defp lay_problem({:data, _}), do: nil
  defp lay_problem({:tparam, _}), do: nil

  defp lay_problem(t) when t in [:nat, :unit, :u8, :u32, :u64, :i64, :wbool, :string, :slice],
    do: nil

  defp lay_problem(t) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.find_value(&lay_problem/1)

  defp lay_problem(_), do: "opaque"

  defp no_derive(env) do
    names = env.order

    direct =
      names
      |> Enum.filter(fn n ->
        d = Map.fetch!(env.data, n)

        Enum.any?(d.ctors, fn c ->
          bad_derive?(Map.fetch!(env.fields, {n, c.name}))
        end)
      end)
      |> MapSet.new()

    grow_derive(env, names, direct)
  end

  defp grow_derive(env, names, set) do
    more =
      Enum.reduce(names, set, fn n, acc ->
        d = Map.fetch!(env.data, n)

        hit =
          Enum.any?(d.ctors, fn c ->
            Enum.any?(Map.fetch!(env.fields, {n, c.name}), &mentions_bad?(&1, acc))
          end)

        if hit, do: MapSet.put(acc, n), else: acc
      end)

    if MapSet.equal?(more, set), do: set, else: grow_derive(env, names, more)
  end

  defp bad_derive?({:fn, _, _}), do: true
  defp bad_derive?({:stream, _}), do: true
  defp bad_derive?(t) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.any?(&bad_derive?/1)
  defp bad_derive?(t) when is_list(t), do: Enum.any?(t, &bad_derive?/1)
  defp bad_derive?(_), do: false

  defp mentions_bad?({:data, n, args}, set),
    do: MapSet.member?(set, n) or Enum.any?(args, &mentions_bad?(&1, set))

  defp mentions_bad?({:data, n}, set), do: MapSet.member?(set, n)

  defp mentions_bad?(t, set) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.any?(&mentions_bad?(&1, set))

  defp mentions_bad?(t, set) when is_list(t), do: Enum.any?(t, &mentions_bad?(&1, set))
  defp mentions_bad?(_, _), do: false

  defp data_source(env) do
    atom =
      if env.atoms == [] do
        ""
      else
        env = %{env | cur_tparams: Map.get(env.tparams, "Atom", %{})}
        type_block(env, "Atom", env.atoms)
      end

    blocks =
      Enum.map(env.order, fn name ->
        d = Map.fetch!(env.data, name)
        env = %{env | cur_tparams: Map.fetch!(env.tparams, name)}
        ctors = Enum.map(d.ctors, & &1.name)
        type_block(env, name, ctors)
      end)

    Enum.join(Enum.reject([atom | blocks], &(&1 == "")), "\n")
  end

  defp type_block(env, name, ctor_names) do
    tname = Map.fetch!(env.type_hs, name)
    pmap = if is_map(Map.get(env.tparams, name)), do: Map.fetch!(env.tparams, name), else: %{}
    d = Map.get(env.data, name) || %{params: [], ctors: []}
    ordered = type_params(d)

    ptxt =
      ordered
      |> Enum.map_join(" ", &Map.fetch!(pmap, &1))
      |> case do
        "" -> ""
        s -> " " <> s
      end

    env = %{env | cur_tparams: pmap}

    ctors =
      ctor_names
      |> Enum.with_index()
      |> Enum.map_join("\n", fn {cname, i} ->
        lays = Map.get(env.fields, {name, cname}, [])
        c = Map.fetch!(env.ctors, {name, cname})
        fields = Enum.map_join(lays, " ", &field_ty(env, &1))
        fields = if fields == "", do: "", else: " " <> fields
        sep = if i == 0, do: "=", else: "|"
        "  #{sep} #{c}#{fields}"
      end)

    ctors = if ctors == "", do: "", else: "\n" <> ctors

    deriving =
      if MapSet.member?(env.no_derive, name) do
        ""
      else
        "\n  deriving (MuroP.Eq, MuroP.Show)"
      end

    "data #{tname}#{ptxt}#{ctors}#{deriving}\n" <> force_instance(env, name, ctor_names, ptxt)
  end

  defp field_ty(env, lay) do
    bang = if stream_lay?(lay), do: "~", else: "!"
    bang <> paren_ty(env, lay)
  end

  # One `Muro__Force` instance per declared type. A stream field is not
  # forced. A type parameter is constrained only when a forced field
  # mentions it outside a stream or a function.
  defp force_instance(env, name, ctor_names, ptxt) do
    tname = Map.fetch!(env.type_hs, name)
    pmap = env.cur_tparams

    lays =
      Enum.flat_map(ctor_names, fn cname ->
        Map.get(env.fields, {name, cname}, [])
      end)

    needed =
      lays
      |> Enum.reject(&codata_lay?/1)
      |> Enum.reduce(MapSet.new(), &force_vars/2)
      |> Enum.filter(&Map.has_key?(pmap, &1))
      |> Enum.map(&Map.fetch!(pmap, &1))

    ctx = constraint_text(needed)
    head_ty = if ptxt == "", do: tname, else: "(" <> tname <> ptxt <> ")"
    head = "instance #{ctx}Muro__Force #{head_ty} where\n"

    body =
      cond do
        ctor_names == [] ->
          # A bang on a type with no constructors is an inaccessible
          # pattern. `seq` still enters the value.
          "  muro__force v = MuroP.seq v v"

        Enum.any?(lays, &(not codata_lay?(&1))) ->
          Enum.map_join(ctor_names, "\n", fn cname ->
            force_equation(env, name, cname)
          end)

        true ->
          "  muro__force !v = v"
      end

    head <> body <> "\n"
  end

  defp force_equation(env, name, cname) do
    c = Map.fetch!(env.ctors, {name, cname})
    lays = Map.get(env.fields, {name, cname}, [])

    if lays == [] do
      "  muro__force #{c} = #{c}"
    else
      vars = Enum.map(0..(length(lays) - 1), &"x#{&1}")

      outs =
        lays
        |> Enum.zip(vars)
        |> Enum.map_join(" ", fn {lay, var} ->
          if codata_lay?(lay), do: var, else: "(muro__force #{var})"
        end)

      "  muro__force (#{c} #{Enum.join(vars, " ")}) = #{c} #{outs}"
    end
  end

  defp constraint_text([]), do: ""
  defp constraint_text([one]), do: "Muro__Force #{one} => "

  defp constraint_text(many),
    do: "(" <> Enum.map_join(many, ", ", &"Muro__Force #{&1}") <> ") => "

  # -- types -----------------------------------------------------------------

  defp hs_ty(_env, :nat), do: "MuroNat.Natural"
  defp hs_ty(_env, :unit), do: "()"
  defp hs_ty(_env, :u8), do: "MuroWord.Word8"
  defp hs_ty(_env, :u32), do: "MuroWord.Word32"
  defp hs_ty(_env, :u64), do: "MuroWord.Word64"
  defp hs_ty(_env, :i64), do: "MuroInt.Int64"
  defp hs_ty(_env, :wbool), do: "MuroP.Bool"
  defp hs_ty(_env, :string), do: "MuroP.String"
  defp hs_ty(_env, :slice), do: "Muro__Bytes"
  defp hs_ty(_env, :empty), do: "Muro__Empty"
  defp hs_ty(env, {:opt, p}), do: "Muro__Opt " <> paren_ty(env, p)
  defp hs_ty(env, {:pair, a, b}), do: "Muro__Pair " <> paren_ty(env, a) <> " " <> paren_ty(env, b)
  defp hs_ty(env, {:stream, a}), do: "Muro__Stream " <> paren_ty(env, a)
  defp hs_ty(env, {:fn, a, b}), do: paren_ty(env, a) <> " -> " <> hs_ty(env, b)
  defp hs_ty(env, {:tparam, x}), do: Map.fetch!(env.cur_tparams, x)
  defp hs_ty(env, {:data, name}), do: hs_ty(env, {:data, name, []})

  defp hs_ty(env, {:data, name, args}) do
    head = Map.get(env.type_hs, name) || refuse("unsupported")
    d = Map.get(env.data, name)
    keep = if d, do: type_positions(d), else: []

    targs =
      keep
      |> Enum.map(fn i -> Enum.at(args, i) end)
      |> Enum.reject(&is_nil/1)
      |> Enum.map(&paren_ty(env, &1))

    Enum.join([head | targs], " ")
  end

  defp hs_ty(_env, other), do: refuse("opaque #{inspect(other)}")

  defp paren_ty(env, lay) do
    s = hs_ty(env, lay)
    if paren_type?(s), do: "(" <> s <> ")", else: s
  end

  defp paren_type?(s), do: String.contains?(s, " ") or String.contains?(s, "->")

  defp stream_lay?({:stream, _}), do: true
  defp stream_lay?(_), do: false

  # Positive codata only. Absence of a layout is not a stream.
  defp codata_lay?({:stream, _}), do: true
  defp codata_lay?(_), do: false

  # Type parameters that a deep force of `lay` has to constrain.
  # A stream is not forced. A function is forced to a value, not entered.
  defp force_vars({:stream, _}, acc), do: acc
  defp force_vars({:fn, _, _}, acc), do: acc
  defp force_vars({:tparam, x}, acc), do: MapSet.put(acc, x)

  defp force_vars(t, acc) when is_tuple(t),
    do: Enum.reduce(Tuple.to_list(t), acc, &force_vars/2)

  defp force_vars(t, acc) when is_list(t), do: Enum.reduce(t, acc, &force_vars/2)
  defp force_vars(_, acc), do: acc

  defp typeable_lay?(_env, :opaque), do: false
  defp typeable_lay?(_env, :abort), do: false
  defp typeable_lay?(_env, :erased), do: false
  defp typeable_lay?(_env, nil), do: false
  defp typeable_lay?(_env, {:tparam, _}), do: true
  defp typeable_lay?(env, {:stream, a}), do: typeable_lay?(env, a)
  defp typeable_lay?(env, {:fn, a, b}), do: typeable_lay?(env, a) and typeable_lay?(env, b)
  defp typeable_lay?(env, {:pair, a, b}), do: typeable_lay?(env, a) and typeable_lay?(env, b)
  defp typeable_lay?(env, {:opt, a}), do: typeable_lay?(env, a)
  defp typeable_lay?(_env, {:data, _}), do: true

  # Value indices are opaque and are not Haskell parameters. A `Type`
  # parameter that is itself opaque has no instance to pick.
  defp typeable_lay?(env, {:data, name, args}) when is_list(args) do
    keep =
      case Map.get(env.data, name) do
        nil -> []
        d -> type_positions(d)
      end

    Enum.all?(keep, fn i ->
      case Enum.at(args, i) do
        nil -> false
        lay -> typeable_lay?(env, lay)
      end
    end)
  end

  defp typeable_lay?(_env, t)
       when t in [:nat, :unit, :u8, :u32, :u64, :i64, :wbool, :string, :slice, :empty],
       do: true

  defp typeable_lay?(_env, _), do: false

  # `muro__force` when the instance can be chosen with no extra
  # constraint. A type parameter is a bang: the class would demand
  # `Muro__Force a`, and `isJust nothing` would then be ambiguous.
  # A bang still enters `muro__abort` and any other opaque value.
  defp force_pure(env, lay, name) do
    if codata_lay?(lay) or not class_lay?(env, lay), do: name, else: "muro__force #{name}"
  end

  defp class_lay?(env, lay) do
    typeable_lay?(env, lay) and not constraining_tparam?(lay)
  end

  # A parameter under a stream is not forced. A parameter under a
  # function is not a constraint: `Muro__Force (a -> b)` has an empty
  # context. Anywhere else, `muro__force` would need `Muro__Force a`.
  defp constraining_tparam?({:tparam, _}), do: true
  defp constraining_tparam?({:stream, _}), do: false
  defp constraining_tparam?({:fn, _, _}), do: false

  defp constraining_tparam?(t) when is_tuple(t),
    do: Enum.any?(Tuple.to_list(t), &constraining_tparam?/1)

  defp constraining_tparam?(t) when is_list(t),
    do: Enum.any?(t, &constraining_tparam?/1)

  defp constraining_tparam?(_), do: false

  # -- runs ------------------------------------------------------------------

  defp runs_source(env) do
    Enum.reduce_while(env.funs, {:ok, [], []}, fn fun, {:ok, srcs, exp} ->
      case fun_src(env, fun) do
        {:ok, src, export?} ->
          exp = if export?, do: exp ++ [Map.fetch!(env.fun_hs, fun_key(fun))], else: exp
          {:cont, {:ok, srcs ++ [src], exp}}

        {:error, _} = err ->
          {:halt, err}
      end
    end)
    |> case do
      {:ok, srcs, exp} -> {:ok, Enum.join(srcs, "\n"), exp}
      err -> err
    end
  end

  defp fun_src(env, fun) do
    globals = env.globals
    {param_lays, ret, tpnames} = fun_type(env, fun)
    # Pattern temps are numbered for the whole function, including lambdas.
    # `map_size` reused a name when an unused parameter did not grow `locals`
    # before the next one (`!muro__p1 !muro__p1`).
    reset_pats()

    {pats, locals, wraps} =
      Enum.reduce(Enum.with_index(fun.params), {[], %{}, []}, fn {p, i}, {pats, locals, wraps} ->
        name = IR.param_name(p)
        lay = Enum.at(param_lays, i, IR.param_lay(p))
        used? = uses?(fun.body, name)

        {pat, _hs, locals, wrap} =
          bind_param(locals, globals, name, lay, used?, fun.body)

        {pats ++ [pat], locals, wraps ++ wrap}
      end)

    {tpmap, _} = claim_tvarmap(tpnames)
    env = %{env | locals: locals, erased: MapSet.new(), fun: fun.name, cur_tparams: tpmap, tmp: 0}

    try do
      # One counter for the whole function. Nested `let !` binders must not
      # reuse a name that is already in scope (`-Wname-shadowing`).
      reset_tmps()

      body =
        case nat_body(env, fun, locals) do
          {:ok, src} -> src
          :error -> lower(env, fun.body, ret)
        end

      body =
        Enum.reduce(Enum.reverse(wraps), body, fn {tmp, hs, lay}, acc ->
          open_named(env, lay, hs, tmp, acc)
        end)

      body = close_ret(ret, body)
      lname = Map.fetch!(env.fun_hs, fun_key(fun))
      # No `Muro__Force` context. The class is applied only where
      # `class_lay?/2` is true, so the signature stays unambiguous.
      sig = hs_ty(env, arrow_ty(param_lays, ret))
      eq = if pats == [], do: lname, else: lname <> " " <> Enum.join(pats, " ")
      export? = not generated?(fun) and Map.get(fun, :export, true) != false
      {:ok, "#{lname} :: #{sig}\n#{eq} = #{body}\n", export?}
    catch
      {:haskell_refuse, kind} -> {:error, fun_error(env, fun, kind)}
    end
  end

  # The closure IR erases a type parameter, so `List A` arrives as
  # `{:data, "List", [:opaque]}` and a parameter of type `A` arrives as
  # `:opaque`. The source type still names `A`. Signatures and the
  # layouts of this function's own parameters use that type. A generated
  # step has no source type; its IR layouts are already instantiated.
  defp fun_type(env, fun) do
    case decl_type(env, fun) do
      {:ok, lays, ret, names} -> {lays, ret, names}
      :error -> {Enum.map(fun.params, &IR.param_lay/1), fun.ret, ir_tparams(fun)}
    end
  end

  defp decl_type(env, fun) do
    if generated?(fun) do
      :error
    else
      case Enum.find(env.book, fn d ->
             Map.get(d, :name) == fun.name and Map.get(d, :mode) == :run
           end) do
        nil ->
          :error

        %{type: ty} ->
          {lays, ret, names} = split_arrow(env, ty, MapSet.new(), [])
          {:ok, lays, ret, names}

        _ ->
          :error
      end
    end
  end

  defp split_arrow(env, {:pi, q, a, x, b}, tp, names) do
    if q == :erased or IR.erased_qty?(q) do
      tp = if type_type?(a) and is_binary(x), do: MapSet.put(tp, x), else: tp
      names = if type_type?(a) and is_binary(x) and x not in names, do: names ++ [x], else: names
      split_arrow(env, b, tp, names)
    else
      {params, ret, names} = split_arrow(env, b, tp, names)
      {[src_lay(env, a, tp) | params], ret, names}
    end
  end

  defp split_arrow(env, {:ann, t, _}, tp, names), do: split_arrow(env, t, tp, names)

  defp split_arrow(env, ty, tp, names), do: {[], src_lay(env, ty, tp), names}

  defp src_lay(env, {:pi, q, a, x, b}, tp) do
    if q == :erased or IR.erased_qty?(q) do
      tp = if type_type?(a) and is_binary(x), do: MapSet.put(tp, x), else: tp
      src_lay(env, b, tp)
    else
      {:fn, src_lay(env, a, tp), src_lay(env, b, tp)}
    end
  end

  defp src_lay(env, t, tp), do: ast_lay(env, t, tp)

  defp arrow_ty(lays, ret) do
    Enum.reduce(Enum.reverse(lays), ret, fn lay, acc -> {:fn, lay, acc} end)
  end

  defp ir_tparams(fun) do
    lays = [fun.ret | Enum.map(fun.params, &IR.param_lay/1)]
    Enum.reduce(lays, [], &collect_tparams/2)
  end

  defp collect_tparams({:tparam, x}, acc), do: if(x in acc, do: acc, else: acc ++ [x])

  defp collect_tparams(t, acc) when is_tuple(t),
    do: Enum.reduce(Tuple.to_list(t), acc, &collect_tparams/2)

  defp collect_tparams(t, acc) when is_list(t), do: Enum.reduce(t, acc, &collect_tparams/2)
  defp collect_tparams(_, acc), do: acc

  defp claim_tvarmap(names) do
    Enum.map_reduce(names, MapSet.new(), fn name, used ->
      {hs, used} = claim(tvar_base(name), used)
      {{name, hs}, used}
    end)
    |> then(fn {pairs, used} -> {Map.new(pairs), used} end)
  end

  # A bang forces weak head normal form on entry, including a stream
  # constructor. A non-codata binding is then `muro__force`d so pair
  # fields, option payloads, and string spines match Eval. An unused
  # argument is still forced: Eval evaluates every argument.
  defp bind_param(locals, globals, name, lay, used?, _body) do
    cond do
      codata_lay?(lay) and not used? ->
        {"!_", "_", locals, []}

      codata_lay?(lay) ->
        {hs, locals} = claim_local(locals, globals, name, lay)
        {"!" <> hs, hs, locals, []}

      not used? ->
        tmp = fresh_pat()
        locals = Map.put(locals, tmp, %{hs: tmp, lay: lay})
        {"!" <> tmp, "_", locals, [{tmp, "_", lay}]}

      true ->
        {hs, locals} = claim_local(locals, globals, name, lay)
        tmp = fresh_pat()
        {"!" <> tmp, hs, locals, [{tmp, hs, lay}]}
    end
  end

  defp reset_pats, do: Process.put(:muro_hs_pat, 1)

  defp fresh_pat do
    n = Process.get(:muro_hs_pat, 1)
    Process.put(:muro_hs_pat, n + 1)
    "muro__p#{n}"
  end

  defp claim_local(locals, globals, name, lay) do
    used = MapSet.union(globals, MapSet.new(Enum.map(locals, fn {_k, %{hs: hs}} -> hs end)))
    {hs, _} = claim(value_base(name), used)
    {hs, Map.put(locals, name, %{hs: hs, lay: lay})}
  end

  defp open_named(env, lay, "_", tmp, body) do
    "(let !_ = #{force_pure(env, lay, tmp)} in #{body})"
  end

  defp open_named(env, lay, hs, tmp, body) do
    "(let !#{hs} = #{force_pure(env, lay, tmp)} in #{body})"
  end

  defp close_ret(:string, body), do: "(muro__force #{wrap(body)})"
  defp close_ret(_, body), do: body

  defp nat_body(env, fun, locals) do
    if generated?(fun) do
      :error
    else
      case NatPrim.op_of(fun.name, env.book) do
        {:ok, op} -> {:ok, nat_prim(env, op, fun, locals)}
        :error -> :error
      end
    end
  end

  defp nat_prim(env, op, fun, locals) do
    names = Enum.map(fun.params, &local_hs(locals, IR.param_name(&1)))

    case {op, names} do
      {:pred, [x]} ->
        "(case #{x} of 0 -> 0; _ -> (#{x} MuroP.- 1))"

      {:plus, [x, y]} ->
        "(#{x} MuroP.+ #{y})"

      {:max, [x, y]} ->
        "(if #{x} MuroP.>= #{y} then #{x} else #{y})"

      {:min, [x, y]} ->
        "(if #{x} MuroP.<= #{y} then #{x} else #{y})"

      {:minus, [x, y]} ->
        "(if #{x} MuroP.>= #{y} then (#{x} MuroP.- #{y}) else 0)"

      {:compare, [x, y]} ->
        lt = Map.get(env.ctors, {"Ordering", "lt"}) || refuse("unsupported")
        eq = Map.get(env.ctors, {"Ordering", "eq"}) || refuse("unsupported")
        gt = Map.get(env.ctors, {"Ordering", "gt"}) || refuse("unsupported")

        "(case () of _ | #{x} MuroP.< #{y} -> #{lt}; _ | #{x} MuroP.== #{y} -> #{eq}; _ -> #{gt})"

      _ ->
        refuse("unsupported")
    end
  end

  defp local_hs(locals, name) do
    case Map.fetch(locals, name) do
      {:ok, %{hs: hs}} -> hs
      :error -> refuse("unsupported")
    end
  end

  defp fun_error(env, fun, kind) do
    decl =
      Enum.find(env.book, fn d ->
        Map.get(d, :name) == fun.name and Map.get(d, :mode) == :run
      end)

    located(decl || %{file: env.path}, "haskell: #{kind} in #{fun.name}")
  end

  defp located(decl, msg) do
    file = Map.get(decl, :file)
    loc = Map.get(decl, :loc)

    prefix =
      case {file, loc} do
        {f, {line, col}} when is_binary(f) and is_integer(line) and is_integer(col) ->
          "#{f}:#{line}:#{col}: "

        {_, {line, col}} when is_integer(line) and is_integer(col) ->
          "#{line}:#{col}: "

        {f, _} when is_binary(f) ->
          "#{f}: "

        _ ->
          ""
      end

    prefix <> msg
  end

  defp refuse(kind), do: throw({:haskell_refuse, kind})

  # -- terms -----------------------------------------------------------------

  defp lower(env, tm, expect) do
    case tm do
      :ze ->
        "0"

      {:nat, n} when is_integer(n) and n >= 0 ->
        Integer.to_string(n)

      {:su, u} ->
        case nat_lit(u) do
          {:ok, n} -> Integer.to_string(n + 1)
          :error -> parens(lower(env, u, :nat)) <> " MuroP.+ 1"
        end

      :tt ->
        "()"

      :abort ->
        "muro__abort"

      {:var, name} ->
        cond do
          MapSet.member?(env.erased, name) -> refuse("erased")
          Map.has_key?(env.locals, name) -> env.locals[name].hs
          true -> refuse("unsupported")
        end

      {:call, name, args} ->
        case Map.fetch(env.fun_hs, name) do
          {:ok, lname} -> app(env, lname, args)
          :error -> refuse("unsupported")
        end

      {:con, "Atom", name, []} ->
        Map.get(env.ctors, {"Atom", name}) || refuse("unsupported")

      {:con, dname, cname, args} ->
        case Map.fetch(env.ctors, {dname, cname}) do
          {:ok, c} -> app_lays(env, c, args, field_lays(env, dname, cname, args))
          :error -> refuse("unsupported")
        end

      {:pair, a, b} ->
        pair_expr(env, a, b)

      {:let, name, :erased, _g, _v, body} ->
        lower(%{env | erased: MapSet.put(env.erased, name)}, body, expect)

      {:let, name, lay, _g, val, body} ->
        # `matchEmpty` is a let whose scrutinee layout is `Empty`. The
        # closure image records that layout as `:opaque`, and the body
        # is `:abort`. The value is not an unknown term.
        if body != :abort, do: lay_ok!(lay), else: :ok
        bind_let(env, name, lay, val, body, expect)

      {:letp, a, b, e, body} ->
        lower_letp(env, a, b, e, body, expect)

      {:match, scrut, kind, arms} ->
        lower_match(env, scrut, kind, arms, expect)

      {:match, scrut, arms} when is_list(arms) ->
        lower_match(env, scrut, infer_kind(env, scrut, arms), arms, expect)

      {:wrd, k, op, args} ->
        lower_wrd(env, k, op, args, expect)

      {:str, bin} when is_binary(bin) ->
        if String.valid?(bin), do: string_lit(bin), else: refuse("unsupported")

      {:scat, a, b} ->
        "(muro__force (" <>
          arg(env, a, :string) <> " MuroP.++ " <> arg(env, b, :string) <> "))"

      {:slen, a} ->
        "(MuroP.fromIntegral (MuroP.length " <> arg(env, a, :string) <> ") :: MuroNat.Natural)"

      {:seq, a, b} ->
        "(" <> arg(env, a, :string) <> " MuroP.== " <> arg(env, b, :string) <> ")"

      {:sbytes, a} ->
        "muro__utf8 " <> arg(env, a, :string)

      {:byt, bin} when is_binary(bin) ->
        bytes_lit(bin)

      {:bcat, a, b} ->
        "muro__bcat " <> arg(env, a, :slice) <> " " <> arg(env, b, :slice)

      {:blen, a} ->
        "muro__blen " <> arg(env, a, :slice)

      {:beq, a, b} ->
        "(" <> arg(env, a, :slice) <> " MuroP.== " <> arg(env, b, :slice) <> ")"

      {:bsub, s, off, len} ->
        "muro__bsub " <>
          arg(env, s, :slice) <> " " <> arg(env, off, :u64) <> " " <> arg(env, len, :u64)

      {:bget, s, i} ->
        "muro__bget " <> arg(env, s, :slice) <> " " <> arg(env, i, :u64)

      {:btil, s, b} ->
        "muro__btil " <> arg(env, s, :slice) <> " " <> arg(env, b, :u8)

      {:baft, s, b} ->
        "muro__baft " <> arg(env, s, :slice) <> " " <> arg(env, b, :u8)

      {:bunc, s} ->
        lower_bunc(env, s)

      {:bfold, step, caps, z, s} ->
        lower_bfold(env, step, caps, z, s)

      {:stream, seed, caps, step} ->
        lower_stream(env, seed, caps, step)

      {:uncons, s} ->
        lower_uncons(env, s)

      {:lam, x, lay, _g, body} ->
        lay_ok!(lay)
        lower_lam(env, x, lay, body, expect)

      {:appv, f, a} ->
        arg(env, f, nil) <> " " <> arg(env, a, nil)

      {:loop, _, _, _, _, _, _, _, _} ->
        refuse("unsupported")

      {:inout, _, _} ->
        refuse("host")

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

  # A call bangs its parameters, so the force can sit in the argument.
  # A constructor cannot: a lazy field (`~`) does not enter its argument,
  # and Eval has already forced that argument.
  defp app(env, head, args), do: place_args(env, head, args, [], :inside)

  defp app_lays(env, head, args, lays), do: place_args(env, head, args, lays, :outside)

  defp place_args(_env, head, [], _lays, _place), do: head

  defp place_args(env, head, args, lays, place) do
    parts =
      Enum.map(Enum.with_index(args), fn {tm, i} ->
        lay = Enum.at(lays, i)
        known = lay || lay_of(env, tm)
        {known, lower(env, tm, lay)}
      end)

    case place do
      :outside ->
        hoist(env, parts, fn names -> head <> " " <> Enum.join(names, " ") end)

      :inside ->
        bits = Enum.map(parts, fn {lay, expr} -> bind_inside(env, lay, expr) end)
        head <> " " <> Enum.join(bits, " ")
    end
  end

  defp arg(env, tm, expect) do
    s = lower(env, tm, expect)
    wrap(s)
  end

  defp wrap(s) do
    if atomic?(s), do: s, else: "(" <> s <> ")"
  end

  defp parens(s), do: "(" <> s <> ")"

  defp atomic?(s) do
    s =~ ~r/^[A-Za-z_][A-Za-z0-9_']*$/ or
      s =~ ~r/^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)+$/ or
      s =~ ~r/^[0-9]+$/ or s == "()" or
      (String.starts_with?(s, "\"") and not String.contains?(s, "\n"))
  end

  defp pair_expr(env, a, b) do
    la = lay_of(env, a)
    lb = lay_of(env, b)
    ea = lower(env, a, la)
    eb = lower(env, b, lb)
    # Fields of `Muro__Pair` are lazy, so a bang inside an argument would
    # wait until the field is read. Eval forces both halves as the pair
    # is built. The bindings are outside the constructor.
    hoist(env, [{la, ea}, {lb, eb}], fn [x, y] -> "Muro__Pair #{x} #{y}" end)
  end

  # `let !` around an expression that will be stored in a lazy field or
  # returned. The bang runs when the whole expression is demanded.
  defp hoist(env, parts, build) do
    {names, prefix} =
      Enum.reduce(parts, {[], ""}, fn {lay, expr}, {names, prefix} ->
        {name, pre} = hoist_one(env, lay, expr)
        {names ++ [name], prefix <> pre}
      end)

    "(" <> prefix <> build.(names) <> ")"
  end

  defp hoist_one(env, lay, expr) do
    src = tmp_name(fresh_tmp())
    forced = force_pure(env, lay, src)

    if forced == src do
      {src, "let !#{src} = #{wrap(expr)} in "}
    else
      out = tmp_name(fresh_tmp())
      {out, "let !#{src} = #{wrap(expr)} in let !#{out} = #{forced} in "}
    end
  end

  # Force inside a strict parameter. The callee's bang enters it.
  defp bind_inside(env, lay, expr) do
    src = tmp_name(fresh_tmp())
    forced = force_pure(env, lay, src)
    text = "(let !#{src} = #{wrap(expr)} in #{forced})"
    if atomic?(text), do: text, else: parens(text)
  end

  defp reset_tmps, do: Process.put(:muro_hs_tmp, 0)

  defp fresh_tmp do
    n = Process.get(:muro_hs_tmp, 0)
    Process.put(:muro_hs_tmp, n + 1)
    n
  end

  defp tmp_name(n), do: "muro__t#{n}"

  defp bind_let(env, name, lay, val, body, expect) do
    used? = uses?(body, name)
    v = lower(env, val, lay)
    tmp = tmp_name(fresh_tmp())
    forced = force_pure(env, lay, tmp)

    if not used? do
      "(let !#{tmp} = #{wrap(v)} in let !_ = #{forced} in #{lower(env, body, expect)})"
    else
      {hs, locals} = claim_local(env.locals, env.globals, name, lay)

      env2 = %{
        env
        | locals: locals,
          erased: MapSet.delete(env.erased, name)
      }

      inner = lower(env2, body, expect)
      "(let !#{tmp} = #{wrap(v)} in let !#{hs} = #{forced} in #{inner})"
    end
  end

  defp lower_letp(env, a, b, e, body, expect) do
    {la, lb} =
      case lay_of(env, e) do
        {:pair, x, y} -> {x, y}
        _ -> {:opaque, :opaque}
      end

    ev = arg(env, e, {:pair, la, lb})
    ua = uses?(body, a)
    ub = uses?(body, b)
    {ha, locals} = if ua, do: claim_local(env.locals, env.globals, a, la), else: {"_", env.locals}
    {hb, locals} = if ub, do: claim_local(locals, env.globals, b, lb), else: {"_", locals}

    env2 = %{
      env
      | locals: locals,
        erased: env.erased |> MapSet.delete(a) |> MapSet.delete(b)
    }

    {pa, inner_a} = opened_pat(env2, la, ha, "a")
    {pb, inner_b} = opened_pat(env2, lb, hb, "b")
    inner = lower(env2, body, expect)
    "(let !(Muro__Pair #{pa} #{pb}) = #{ev} in #{inner_a}#{inner_b}#{inner})"
  end

  defp wild("_"), do: "_"
  defp wild(name), do: name

  # Pattern piece and a prefix that forces the component under the pair
  # `let`. A stream component stays a lazy variable. Every other component
  # is banged and, when its type is known, passed to `muro__force`.
  defp opened_pat(env, lay, name, _tag) do
    cond do
      codata_lay?(lay) ->
        {wild(name), ""}

      true ->
        tmp = tmp_name(fresh_tmp())
        bound = if name == "_", do: "_", else: name
        {"!" <> tmp, "let !#{bound} = #{force_pure(env, lay, tmp)} in "}
    end
  end

  defp lower_lam(env, x, lay, body, expect) do
    ret =
      case expect do
        {:fn, _, r} -> r
        _ -> nil
      end

    used? = uses?(body, x)
    {pat, hs, locals, wrap} = bind_param(env.locals, env.globals, x, lay, used?, body)

    env2 = %{env | locals: if(hs == "_", do: locals, else: locals)}
    # `bind_param` already stored a used name in `locals` when used.
    env2 = %{env2 | locals: locals, erased: MapSet.delete(env.erased, x)}
    inner = lower(env2, body, ret)

    inner =
      Enum.reduce(wrap, inner, fn {tmp, hsn, wlay}, acc ->
        open_named(env2, wlay, hsn, tmp, acc)
      end)

    "(\\ " <> pat <> " -> " <> inner <> ")"
  end

  defp lower_stream(env, seed, caps, step) do
    key = Map.get(env.fun_hs, {:gen, step}) || Map.get(env.fun_hs, step) || refuse("unsupported")
    fun = Map.get(env.fun_by, {:gen, step}) || Map.get(env.fun_by, step) || refuse("unsupported")
    elem = stream_elem(fun)
    lazy? = lazy_head?(elem)
    erased? = length(fun.params) != length(caps) + 1

    helper =
      cond do
        erased? and lazy? -> "muro__streamEL"
        erased? -> "muro__streamE"
        lazy? -> "muro__streamL"
        true -> "muro__stream"
      end

    cap_txt =
      Enum.map_join(caps, " ", fn {_n, t} -> arg(env, t, nil) end)

    f = if cap_txt == "", do: key, else: parens(key <> " " <> cap_txt)

    if erased? do
      helper <> " " <> wrap(f)
    else
      helper <> " " <> wrap(f) <> " " <> arg(env, seed, seed_lay(fun))
    end
  end

  defp stream_elem(fun) do
    case fun.ret do
      {:pair, elem, _} -> elem
      _ -> refuse("stream")
    end
  end

  defp seed_lay(fun) do
    case List.last(fun.params) do
      nil -> nil
      p -> IR.param_lay(p)
    end
  end

  defp lower_uncons(env, s) do
    elem =
      case lay_of(env, s) do
        {:stream, e} -> e
        _ -> :opaque
      end

    hpat = if codata_lay?(elem), do: "h", else: "!h"

    "(case " <>
      arg(env, s, {:stream, elem}) <> " of Muro__Stream " <> hpat <> " t -> Muro__Pair h t)"
  end

  defp lower_bunc(env, s) do
    tname = Map.get(env.type_hs, "Maybe") || refuse("unsupported")
    just = Map.get(env.ctors, {"Maybe", "just"}) || refuse("unsupported")
    nothing = Map.get(env.ctors, {"Maybe", "nothing"}) || refuse("unsupported")
    sv = arg(env, s, :slice)

    "(case #{sv} of { Muro__BytesNil -> #{nothing}; Muro__BytesCons b muro__rest -> #{just} (Muro__Pair b muro__rest) })"
    |> then(fn txt ->
      _ = tname
      txt
    end)
  end

  defp lower_bfold(env, step, caps, z, s) do
    key = Map.get(env.fun_hs, {:gen, step}) || Map.get(env.fun_hs, step) || refuse("unsupported")
    fun = Map.get(env.fun_by, {:gen, step}) || Map.get(env.fun_by, step) || refuse("unsupported")
    zlay = fun.ret

    cap_txt = Enum.map_join(caps, " ", fn {_n, t} -> arg(env, t, nil) end)
    f = if cap_txt == "", do: key, else: parens(key <> " " <> cap_txt)
    "muro__bfold " <> wrap(f) <> " " <> arg(env, z, zlay) <> " " <> arg(env, s, :slice)
  end

  defp lower_match(env, scrut, kind, arms, expect) do
    slay = kind_lay(env, kind, scrut)
    sv = lower(env, scrut, slay)

    {env, scr, opened} =
      if atomic?(sv) do
        {env, sv, "("}
      else
        src = tmp_name(fresh_tmp())
        forced = force_pure(env, slay, src)
        env = put_local(env, src, src, slay)

        if forced == src do
          {env, src, "(let !#{src} = #{wrap(sv)} in "}
        else
          out = tmp_name(fresh_tmp())

          {put_local(env, out, out, slay), out,
           "(let !#{src} = #{wrap(sv)} in let !#{out} = #{forced} in "}
        end
      end

    arms_txt =
      case kind do
        :nat ->
          zarm = find_arm(arms, "zero") || refuse("unsupported")
          sarm = find_arm(arms, "suc") || refuse("unsupported")
          z = plain_arm(env, zarm, expect)
          s = suc_arm(env, scr, sarm, expect)
          "0 -> #{z}; _ -> #{s}"

        :wbool ->
          t = find_arm(arms, "wtrue") || refuse("unsupported")
          f = find_arm(arms, "wfalse") || refuse("unsupported")

          "MuroP.True -> #{plain_arm(env, t, expect)}; MuroP.False -> #{plain_arm(env, f, expect)}"

        {:opt, pay} ->
          some = find_arm(arms, "wsome") || refuse("unsupported")
          none = find_arm(arms, "wnone") || refuse("unsupported")
          {spat, sbody} = ctor_arm(env, opt_binds(some, pay), some, expect)
          spat = if spat == "", do: "", else: " " <> spat
          "Muro__Some#{spat} -> #{sbody}; Muro__None -> #{plain_arm(env, none, expect)}"

        :atom ->
          Enum.map_join(arms, "; ", fn {:arm, a, _, _} = arm ->
            c = Map.get(env.ctors, {"Atom", a}) || refuse("unsupported")
            "#{c} -> #{plain_arm(env, arm, expect)}"
          end)

        :unit ->
          "() -> #{plain_arm(env, hd(arms), expect)}"

        {:data, dname} ->
          data_arms(env, dname, scrut, arms, expect)

        {:data, dname, _} ->
          data_arms(env, dname, scrut, arms, expect)

        _ ->
          refuse("unsupported")
      end

    # Explicit braces. A nested case is an argument, and the layout rule
    # would close the outer case at the inner arms' column.
    opened <> "case " <> scr <> " of { " <> arms_txt <> " }" <> ")"
  end

  defp kind_lay(_env, :nat, _s), do: :nat
  defp kind_lay(_env, :wbool, _s), do: :wbool
  defp kind_lay(_env, {:opt, p}, _s), do: {:opt, p}
  defp kind_lay(_env, :unit, _s), do: :unit
  defp kind_lay(_env, :atom, _s), do: {:data, "Atom"}
  defp kind_lay(_env, {:data, n}, s), do: lay_of_or(s, {:data, n})
  defp kind_lay(_env, {:data, n, args}, _s), do: {:data, n, args}
  defp kind_lay(env, _, s), do: lay_of(env, s)

  defp lay_of_or(_s, fallback), do: fallback

  defp put_local(env, src, hs, lay) do
    %{env | locals: Map.put(env.locals, src, %{hs: hs, lay: lay})}
  end

  defp plain_arm(env, {:arm, _, _, body}, expect), do: arm_expr(env, body, expect)

  defp suc_arm(env, scr, {:arm, _, [name], body}, expect) do
    if uses?(body, name) do
      {hs, locals} = claim_local(env.locals, env.globals, name, :nat)
      env = %{env | locals: locals}
      "(let !#{hs} = (#{scr} MuroP.- 1) in #{arm_expr(env, body, expect)})"
    else
      arm_expr(env, body, expect)
    end
  end

  defp suc_arm(env, _scr, arm, expect), do: plain_arm(env, arm, expect)

  defp opt_binds({:arm, _, binders, _}, pay) do
    case binders do
      [name] -> [{name, pay}]
      _ -> []
    end
  end

  defp data_arms(env, dname, scrut, arms, expect) do
    subst = type_subst(env, dname, lay_of(env, scrut))

    Enum.map_join(arms, "; ", fn {:arm, cname, binders, _} = arm ->
      c = Map.get(env.ctors, {dname, cname}) || refuse("unsupported")

      lays =
        env.fields
        |> Map.get({dname, cname}, [])
        |> Enum.map(&subst_lay(&1, subst))

      binds =
        lays
        |> Enum.zip(pad_binders(binders, length(lays)))
        |> Enum.map(fn {lay, b} -> {b, lay} end)

      {pat, body} = ctor_arm(env, binds, arm, expect)
      pat = if pat == "", do: "", else: " " <> pat
      "#{c}#{pat} -> #{body}"
    end)
  end

  defp pad_binders(binders, n) when length(binders) >= n, do: Enum.take(binders, n)
  defp pad_binders(binders, n), do: binders ++ List.duplicate("_", n - length(binders))

  # `{pattern, body}`. Binders are `{source name, layout}` in field order.
  # A non-codata binder is forced, used or not. Eval already evaluated
  # the constructor argument.
  defp ctor_arm(env, binds, {:arm, _, _, body}, expect) do
    {env, pats, pres} =
      Enum.reduce(binds, {env, [], []}, fn {src, lay}, {env, pats, pres} ->
        cond do
          codata_lay?(lay) and not uses?(body, src) ->
            {env, pats ++ ["_"], pres}

          codata_lay?(lay) ->
            {hs, locals} = claim_local(env.locals, env.globals, src, lay)
            {%{env | locals: locals}, pats ++ [hs], pres}

          true ->
            {hs, locals} =
              if uses?(body, src) do
                claim_local(env.locals, env.globals, src, lay)
              else
                {"_", env.locals}
              end

            env = if hs == "_", do: env, else: %{env | locals: locals}
            tmp = tmp_name(fresh_tmp())
            bound = if hs == "_", do: "_", else: hs
            prefix = "let !#{bound} = #{force_pure(env, lay, tmp)} in "
            {env, pats ++ ["!" <> tmp], pres ++ [prefix]}
        end
      end)

    text = Enum.join(pres) <> arm_expr(env, body, expect)
    {Enum.join(pats, " "), text}
  end

  # A branch the checker skipped (its index cannot match the scrutinee)
  # may be a placeholder of the wrong runtime type, often `0`. Erasing
  # the index makes that placeholder visible to Haskell, so it becomes
  # the polymorphic abort instead of an ill-typed term. A layout of
  # `:opaque` is not a conflict: the term is emitted and typechecked.
  defp arm_expr(env, body, expect) do
    if branch_conflict?(lay_of(env, body), expect) do
      "muro__abort"
    else
      lower(env, body, expect)
    end
  end

  defp branch_conflict?(_, nil), do: false
  defp branch_conflict?(:opaque, _), do: false
  defp branch_conflict?(_, :opaque), do: false
  defp branch_conflict?(a, a), do: false

  defp branch_conflict?(a, b) do
    (ground_lay?(a) and ground_lay?(b) and a != b) or
      (ground_lay?(a) and shaped_lay?(b)) or
      (shaped_lay?(a) and ground_lay?(b)) or
      data_clash?(a, b)
  end

  defp ground_lay?(t), do: t in [:nat, :unit, :u8, :u32, :u64, :i64, :wbool, :string, :slice]

  defp shaped_lay?({:tparam, _}), do: true
  defp shaped_lay?({:data, _}), do: true
  defp shaped_lay?({:data, _, _}), do: true
  defp shaped_lay?({:pair, _, _}), do: true
  defp shaped_lay?({:opt, _}), do: true
  defp shaped_lay?({:stream, _}), do: true
  defp shaped_lay?({:fn, _, _}), do: true
  defp shaped_lay?(_), do: false

  defp data_clash?({:data, n}, {:data, m}) when n != m, do: true
  defp data_clash?({:data, n, _}, {:data, m}) when n != m, do: true
  defp data_clash?({:data, n}, {:data, m, _}) when n != m, do: true
  defp data_clash?({:data, n, _}, {:data, m, _}) when n != m, do: true
  defp data_clash?({:tparam, _}, {:data, _}), do: true
  defp data_clash?({:tparam, _}, {:data, _, _}), do: true
  defp data_clash?({:data, _}, {:tparam, _}), do: true
  defp data_clash?({:data, _, _}, {:tparam, _}), do: true
  defp data_clash?(_, _), do: false

  defp find_arm(arms, name), do: Enum.find(arms, &match?({:arm, ^name, _, _}, &1))

  defp infer_kind(_env, _scrut, arms) do
    tags = Enum.map(arms, fn {:arm, t, _, _} -> t end)

    cond do
      "zero" in tags and "suc" in tags -> :nat
      "wtrue" in tags and "wfalse" in tags -> :wbool
      "wsome" in tags and "wnone" in tags -> {:opt, :opaque}
      tags == ["tt"] -> :unit
      true -> refuse("unsupported")
    end
  end

  # -- words -----------------------------------------------------------------

  defp lower_wrd(env, k, op, args, expect) do
    a = fn i, lay -> arg(env, Enum.at(args, i), lay) end

    case op do
      {:lit, lk, n} ->
        word_lit(lk, n)

      {:of, wk} ->
        case nat_lit(hd(args)) do
          {:ok, n} -> word_lit(wk, Muro.Word.of(wk, n))
          :error -> of_name(wk) <> " " <> a.(0, :nat)
        end

      :ton ->
        ton_name(k) <> " " <> a.(0, k)

      {:cast, ck} ->
        src = lay_of(env, hd(args))
        of_name(ck) <> " (" <> ton_of(src) <> " " <> a.(0, src) <> ")"

      true ->
        "MuroP.True"

      false ->
        "MuroP.False"

      :some ->
        some_expr(env, hd(args), expect)

      :none ->
        none_expr(env, expect)

      op when op in [:and, :or, :xor, :not] and k == :wbool ->
        bool_op(env, op, args)

      :add ->
        "(" <> a.(0, k) <> " MuroP.+ " <> a.(1, k) <> ")"

      :sub ->
        "(" <> a.(0, k) <> " MuroP.- " <> a.(1, k) <> ")"

      :mul ->
        "(" <> a.(0, k) <> " MuroP.* " <> a.(1, k) <> ")"

      :and ->
        "(" <> a.(0, k) <> " MuroBits..&. " <> a.(1, k) <> ")"

      :or ->
        "(" <> a.(0, k) <> " MuroBits..|. " <> a.(1, k) <> ")"

      :xor ->
        "(MuroBits.xor " <> a.(0, k) <> " " <> a.(1, k) <> ")"

      :not ->
        "(MuroBits.complement " <> a.(0, k) <> ")"

      :eq ->
        "(" <> a.(0, k) <> " MuroP.== " <> a.(1, k) <> ")"

      :lt ->
        "(" <> a.(0, k) <> " MuroP.< " <> a.(1, k) <> ")"

      :le ->
        "(" <> a.(0, k) <> " MuroP.<= " <> a.(1, k) <> ")"

      :shl ->
        shl_name(k) <> " " <> a.(0, k) <> " " <> a.(1, :nat)

      :shr ->
        shr_name(k) <> " " <> a.(0, k) <> " " <> a.(1, :nat)

      :cadd ->
        cname("cadd", k) <> " " <> a.(0, k) <> " " <> a.(1, k)

      :csub ->
        cname("csub", k) <> " " <> a.(0, k) <> " " <> a.(1, k)

      :cmul ->
        cname("cmul", k) <> " " <> a.(0, k) <> " " <> a.(1, k)

      :div ->
        cname("div", k) <> " " <> a.(0, k) <> " " <> a.(1, k)

      :rem ->
        cname("rem", k) <> " " <> a.(0, k) <> " " <> a.(1, k)

      _ ->
        refuse("unsupported")
    end
  end

  defp word_lit(:i64, n) when n >= @half do
    "(MuroP.fromInteger (#{n - @u64}) :: MuroInt.Int64)"
  end

  defp word_lit(:i64, n), do: "(#{n} :: MuroInt.Int64)"
  defp word_lit(:u8, n), do: "(#{n} :: MuroWord.Word8)"
  defp word_lit(:u32, n), do: "(#{n} :: MuroWord.Word32)"
  defp word_lit(:u64, n), do: "(#{n} :: MuroWord.Word64)"

  defp kind_tag(:u8), do: "U8"
  defp kind_tag(:u32), do: "U32"
  defp kind_tag(:u64), do: "U64"
  defp kind_tag(:i64), do: "I64"

  defp of_name(k), do: "muro__of" <> kind_tag(k)
  defp ton_name(k), do: "muro__ton" <> kind_tag(k)
  defp shl_name(k), do: "muro__shl" <> kind_tag(k)
  defp shr_name(k), do: "muro__shr" <> kind_tag(k)
  defp cname(op, k), do: "muro__" <> op <> kind_tag(k)

  defp ton_of(k) when k in [:u8, :u32, :u64, :i64], do: ton_name(k)
  defp ton_of(_), do: refuse("unsupported")

  defp some_expr(env, arg, expect) do
    lay =
      case expect do
        {:opt, p} -> p
        _ -> lay_of(env, arg)
      end

    bit = lower(env, arg, lay)
    # `Muro__Some` stores its payload lazily. Eval forces the payload
    # before the option exists.
    hoist(env, [{lay, bit}], fn [name] -> "Muro__Some " <> name end)
  end

  defp none_expr(env, {:opt, p}) when p != :opaque do
    "(Muro__None :: Muro__Opt " <> paren_ty(env, p) <> ")"
  end

  defp none_expr(_env, _), do: "Muro__None"

  defp bool_op(env, :not, [a]) do
    "(let !muro__b = #{arg(env, a, :wbool)} in MuroP.not muro__b)"
  end

  defp bool_op(env, :and, [a, b]) do
    "(let !muro__b0 = #{arg(env, a, :wbool)} in let !muro__b1 = #{arg(env, b, :wbool)} in if muro__b0 then muro__b1 else MuroP.False)"
  end

  defp bool_op(env, :or, [a, b]) do
    "(let !muro__b0 = #{arg(env, a, :wbool)} in let !muro__b1 = #{arg(env, b, :wbool)} in if muro__b0 then MuroP.True else muro__b1)"
  end

  defp bool_op(env, :xor, [a, b]) do
    "(let !muro__b0 = #{arg(env, a, :wbool)} in let !muro__b1 = #{arg(env, b, :wbool)} in if muro__b0 then MuroP.not muro__b1 else muro__b1)"
  end

  # -- layouts of terms ------------------------------------------------------

  defp lay_of(_env, :ze), do: :nat
  defp lay_of(_env, {:nat, n}) when is_integer(n) and n >= 0, do: :nat
  defp lay_of(_env, {:su, _}), do: :nat
  defp lay_of(_env, :tt), do: :unit
  defp lay_of(_env, :abort), do: :abort

  defp lay_of(env, {:var, name}) do
    case Map.fetch(env.locals, name) do
      {:ok, %{lay: lay}} -> lay
      :error -> :opaque
    end
  end

  defp lay_of(env, {:call, name, _}) do
    case Map.get(env.fun_by, name) do
      %{ret: ret} -> ret
      _ -> :opaque
    end
  end

  defp lay_of(env, {:con, dname, cname, args}) do
    fields = Map.get(env.fields, {dname, cname}, [])
    subst = unify_fields(env, fields, args, %{})
    {:data, dname, spine_of(env, dname, subst)}
  end

  defp lay_of(env, {:pair, a, b}), do: {:pair, lay_of(env, a), lay_of(env, b)}
  defp lay_of(env, {:lam, _, lay, _, body}), do: {:fn, lay, lay_of(env, body)}

  defp lay_of(env, {:appv, f, _}) do
    case lay_of(env, f) do
      {:fn, _, r} -> r
      _ -> :opaque
    end
  end

  defp lay_of(env, {:let, _, :erased, _, _, body}), do: lay_of(env, body)

  defp lay_of(env, {:let, name, lay, _, _, body}),
    do: lay_of(put_local(env, name, name, lay), body)

  defp lay_of(env, {:match, scrut, kind, arms}) when is_list(arms) do
    arms
    |> Enum.map(fn {:arm, _, binders, body} ->
      env2 = Enum.reduce(binders, env, &put_local(&2, &1, &1, :opaque))
      _ = {scrut, kind}
      lay_of(env2, body)
    end)
    |> join_lays()
  end

  defp lay_of(env, {:match, scrut, arms}) when is_list(arms),
    do: lay_of(env, {:match, scrut, :opaque, arms})

  defp lay_of(_env, {:wrd, k, op, _}), do: wrd_lay(k, op)
  defp lay_of(_env, {:str, _}), do: :string
  defp lay_of(_env, {:scat, _, _}), do: :string
  defp lay_of(_env, {:slen, _}), do: :nat
  defp lay_of(_env, {:seq, _, _}), do: :wbool
  defp lay_of(_env, {:sbytes, _}), do: :slice
  defp lay_of(_env, {:byt, _}), do: :slice
  defp lay_of(_env, {:bcat, _, _}), do: :slice
  defp lay_of(_env, {:blen, _}), do: :u64
  defp lay_of(_env, {:beq, _, _}), do: :wbool
  defp lay_of(_env, {:bsub, _, _, _}), do: :slice
  defp lay_of(_env, {:bget, _, _}), do: {:opt, :u8}
  defp lay_of(_env, {:btil, _, _}), do: :slice
  defp lay_of(_env, {:baft, _, _}), do: :slice
  defp lay_of(_env, {:bunc, _}), do: :opaque

  defp lay_of(env, {:stream, _, _, step}) do
    fun = Map.get(env.fun_by, {:gen, step}) || Map.get(env.fun_by, step)

    case fun do
      %{ret: {:pair, elem, _}} -> {:stream, elem}
      _ -> {:stream, :opaque}
    end
  end

  defp lay_of(env, {:uncons, s}) do
    case lay_of(env, s) do
      {:stream, e} -> {:pair, e, {:stream, e}}
      _ -> {:pair, :opaque, {:stream, :opaque}}
    end
  end

  defp lay_of(_env, _), do: :opaque

  defp join_lays(lays) do
    known = Enum.reject(lays, &(&1 in [:abort, :opaque, nil]))

    cond do
      known == [] and Enum.any?(lays, &(&1 == :abort)) -> :abort
      known == [] -> :opaque
      Enum.all?(known, &(&1 == hd(known))) -> hd(known)
      true -> :opaque
    end
  end

  defp join_lay(a, a), do: a
  defp join_lay(:opaque, b), do: b
  defp join_lay(a, :opaque), do: a
  defp join_lay(:abort, b), do: b
  defp join_lay(a, :abort), do: a
  defp join_lay(_, _), do: :opaque

  # Rebuild the full parameter-and-index spine of a constructor application
  # by unifying field layouts with the argument terms. A value parameter
  # and a value index stay opaque. A missed `Type` parameter stays opaque
  # and is still forced.
  defp spine_of(env, dname, subst) do
    case Map.get(env.data, dname) do
      nil ->
        []

      d ->
        params =
          Enum.map(Map.get(d, :params, []), fn {_q, x, a} ->
            if type_type?(a), do: Map.get(subst, x, :opaque), else: :opaque
          end)

        params ++ List.duplicate(:opaque, length(Map.get(d, :indices, [])))
    end
  end

  defp unify_fields(env, fields, args, acc) do
    fields
    |> Enum.zip(args)
    |> Enum.reduce(acc, fn {lay, term}, acc -> unify_term(env, lay, term, acc) end)
  end

  defp unify_term(env, {:tparam, x}, term, acc) do
    got = lay_of(env, term)
    Map.update(acc, x, got, &join_lay(&1, got))
  end

  defp unify_term(env, {:pair, a, b}, {:pair, c, d}, acc),
    do: unify_term(env, b, d, unify_term(env, a, c, acc))

  defp unify_term(env, {:opt, a}, {:wrd, _, :some, [t]}, acc),
    do: unify_term(env, a, t, acc)

  defp unify_term(env, {:data, n, params}, {:con, n2, cname, args}, acc) when n == n2 do
    fields = Map.get(env.fields, {n, cname}, [])
    acc = unify_fields(env, fields, args, acc)

    params
    |> Enum.zip(spine_of(env, n, acc))
    |> Enum.reduce(acc, fn
      {{:tparam, x}, lay}, acc -> Map.put_new(acc, x, lay)
      _, acc -> acc
    end)
  end

  defp unify_term(_env, _lay, _term, acc), do: acc

  defp wrd_lay(k, {:lit, _, _}), do: word_kind(k)
  defp wrd_lay(_k, {:of, wk}), do: word_kind(wk)
  defp wrd_lay(_k, :ton), do: :nat
  defp wrd_lay(_k, {:cast, ck}), do: word_kind(ck)
  defp wrd_lay(_k, true), do: :wbool
  defp wrd_lay(_k, false), do: :wbool
  defp wrd_lay(k, :some), do: {:opt, word_kind(k)}
  defp wrd_lay(_k, :none), do: {:opt, :opaque}
  defp wrd_lay(_k, op) when op in [:eq, :lt, :le, :and, :or, :xor, :not], do: :wbool
  defp wrd_lay(k, op) when op in [:cadd, :csub, :cmul, :div, :rem], do: {:opt, word_kind(k)}
  defp wrd_lay(k, _), do: word_kind(k)

  defp word_kind(k) when k in [:u8, :u32, :u64, :i64, :wbool], do: k
  defp word_kind(_), do: :opaque

  # A stream head stays lazy only when it is positively a stream.
  defp lazy_head?(elem), do: codata_lay?(elem)

  # -- use --------------------------------------------------------------------

  defp uses?(tm, name), do: uses?(tm, name, MapSet.new())
  defp uses?({:var, n}, name, bound), do: n == name and not MapSet.member?(bound, n)

  defp uses?({:lam, n, _, _, b}, name, bound), do: uses?(b, name, MapSet.put(bound, n))

  defp uses?({:let, n, :erased, _, _, b}, name, bound), do: uses?(b, name, MapSet.put(bound, n))

  defp uses?({:let, n, _, _, v, b}, name, bound) do
    uses?(v, name, bound) or uses?(b, name, MapSet.put(bound, n))
  end

  defp uses?({:letp, a, b, e, body}, name, bound) do
    uses?(e, name, bound) or uses?(body, name, bound |> MapSet.put(a) |> MapSet.put(b))
  end

  defp uses?({:arm, _, binders, body}, name, bound) do
    uses?(body, name, Enum.reduce(binders, bound, &MapSet.put(&2, &1)))
  end

  defp uses?(t, name, bound) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.any?(&uses?(&1, name, bound))
  end

  defp uses?(t, name, bound) when is_list(t), do: Enum.any?(t, &uses?(&1, name, bound))
  defp uses?(_, _, _), do: false

  # Field layouts of this constructor application. A type parameter is
  # replaced by the layout unified from the argument, so a `String` element
  # is forced as a string and an `abort` is entered by a bang.
  defp field_lays(env, dname, cname, args) do
    fields = Map.get(env.fields, {dname, cname}, [])
    subst = unify_fields(env, fields, args, %{})
    Enum.map(fields, &subst_lay(&1, subst))
  end

  defp subst_lay({:tparam, x}, subst), do: Map.get(subst, x, {:tparam, x})
  defp subst_lay({:pair, a, b}, subst), do: {:pair, subst_lay(a, subst), subst_lay(b, subst)}
  defp subst_lay({:stream, a}, subst), do: {:stream, subst_lay(a, subst)}
  defp subst_lay({:opt, a}, subst), do: {:opt, subst_lay(a, subst)}
  defp subst_lay({:fn, a, b}, subst), do: {:fn, subst_lay(a, subst), subst_lay(b, subst)}
  defp subst_lay({:data, n, args}, subst), do: {:data, n, Enum.map(args, &subst_lay(&1, subst))}
  defp subst_lay(other, _subst), do: other

  defp type_subst(env, dname, scrut_lay) do
    d = Map.get(env.data, dname)
    if d == nil, do: %{}, else: type_subst_of(d, scrut_lay)
  end

  defp type_subst_of(d, scrut_lay) do
    params = type_params(d)
    positions = type_positions(d)

    args =
      case scrut_lay do
        {:data, _, xs} when is_list(xs) -> xs
        _ -> []
      end

    params
    |> Enum.zip(positions)
    |> Map.new(fn {name, i} -> {name, Enum.at(args, i, :opaque)} end)
  end

  defp string_lit(bin) do
    body =
      bin
      |> String.codepoints()
      |> Enum.map_join(fn
        "\\" -> "\\\\"
        "\"" -> "\\\""
        "\n" -> "\\n"
        "\r" -> "\\r"
        "\t" -> "\\t"
        <<c::utf8>> = ch when c >= 0x20 and c != 0x7F -> ch
        <<c::utf8>> -> "\\x" <> String.pad_leading(Integer.to_string(c, 16), 2, "0") <> "\\&"
      end)

    "\"" <> body <> "\""
  end

  defp bytes_lit(""), do: "Muro__BytesNil"

  defp bytes_lit(bin) do
    octets =
      bin
      |> :binary.bin_to_list()
      |> Enum.map_join(", ", &"(#{&1} :: MuroWord.Word8)")

    "muro__pack [#{octets}]"
  end

  # -- file -------------------------------------------------------------------

  defp source(image, path) do
    env = image.env
    body = image.data <> "\n" <> image.funs
    helpers = helper_text(body)
    runtime = runtime_text(body <> helpers)
    chunk = runtime <> image.data <> "\n" <> helpers <> image.funs
    imports = import_text(chunk)
    exports = export_list(env, image.exported, image.funs)
    mod = module_name(path)
    version = muro_version()

    """
    -- Code generated by muro #{version}. DO NOT EDIT.
    --
    -- Forcing matches evaluation. A value that is not a stream is forced
    -- where the evaluator would force it, including when its layout is
    -- unknown. `Muro__Force` is that deep force. A stream stays lazy only
    -- when the layout is positively a stream. Pair and option fields are
    -- lazy so a stream can sit in them, and the class walks those fields.
    --
    -- Affinity stays with the muro checker. This module does not use
    -- LinearTypes: a GHC linear argument is used exactly once, and muro's
    -- affine grade means at most once.
    {-# LANGUAGE Safe, NoImplicitPrelude, BangPatterns, StrictData, NoGeneralizedNewtypeDeriving #-}
    module #{mod}#{exports} where
    #{imports}
    #{chunk}
    """
  end

  defp muro_version do
    case Application.spec(:muro, :vsn) do
      nil -> "0"
      v -> to_string(v)
    end
  end

  defp export_list(env, exported_funs, fun_src) do
    datas =
      Enum.flat_map(env.order, fn name ->
        t = Map.fetch!(env.type_hs, name)
        d = Map.fetch!(env.data, name)
        cs = Enum.map(d.ctors, &Map.fetch!(env.ctors, {name, &1.name}))
        [export_type(t, cs), type_block_mention(env, name)]
      end)

    {data_exports, data_text} =
      Enum.unzip(Enum.chunk_every(datas, 2) |> Enum.map(&List.to_tuple/1))

    atom =
      if env.atoms == [] do
        []
      else
        t = Map.fetch!(env.type_hs, "Atom")
        cs = Enum.map(env.atoms, &Map.fetch!(env.ctors, {"Atom", &1}))
        [export_type(t, cs)]
      end

    sigs = exported_sigs(fun_src, exported_funs)
    blob = Enum.join(data_text ++ atom ++ [sigs], "\n")

    runtime =
      ["Muro__Pair", "Muro__Opt", "Muro__Stream", "Muro__Bytes"]
      |> Enum.filter(&String.contains?(blob, &1))
      |> Enum.map(&export_runtime/1)

    empty =
      if String.contains?(fun_src, "Muro__Empty"),
        do: ["Muro__Empty(Muro__Empty)"],
        else: []

    rows = atom ++ data_exports ++ runtime ++ empty ++ exported_funs

    case rows do
      [] -> " ()"
      _ -> "\n  ( " <> Enum.join(rows, "\n  , ") <> "\n  )"
    end
  end

  defp type_block_mention(env, name) do
    d = Map.fetch!(env.data, name)
    pmap = Map.get(env.tparams, name, %{})
    env = %{env | cur_tparams: pmap}

    Enum.map_join(d.ctors, " ", fn c ->
      Enum.map_join(Map.get(env.fields, {name, c.name}, []), " ", &hs_ty(env, &1))
    end)
  end

  defp exported_sigs(fun_src, names) do
    wanted = MapSet.new(names)

    fun_src
    |> String.split("\n")
    |> Enum.filter(fn line ->
      case String.split(line, " :: ", parts: 2) do
        [name, _sig] -> MapSet.member?(wanted, name)
        _ -> false
      end
    end)
    |> Enum.join("\n")
  end

  defp export_type(t, []), do: t
  defp export_type(t, cs), do: t <> "(" <> Enum.join(cs, ", ") <> ")"

  defp export_runtime("Muro__Bytes"), do: "Muro__Bytes(Muro__BytesNil, Muro__BytesCons)"
  defp export_runtime("Muro__Pair"), do: "Muro__Pair(Muro__Pair)"
  defp export_runtime("Muro__Opt"), do: "Muro__Opt(Muro__Some, Muro__None)"
  defp export_runtime("Muro__Stream"), do: "Muro__Stream(Muro__Stream)"

  defp import_text(chunk) do
    rows =
      [
        {"MuroP.", "import qualified Prelude as MuroP"},
        {"MuroNat.", "import qualified Numeric.Natural as MuroNat"},
        {"MuroWord.", "import qualified Data.Word as MuroWord"},
        {"MuroInt.", "import qualified Data.Int as MuroInt"},
        {"MuroBits.", "import qualified Data.Bits as MuroBits"}
      ]
      |> Enum.filter(fn {mark, _} -> String.contains?(chunk, mark) end)
      |> Enum.map(fn {_, row} -> row end)

    rows =
      if String.contains?(chunk, "MuroP.Eq") or String.contains?(chunk, "MuroP.Show") do
        if "import qualified Prelude as MuroP" in rows,
          do: rows,
          else: ["import qualified Prelude as MuroP" | rows]
      else
        rows
      end

    Enum.join(rows, "\n") <> "\n"
  end

  defp runtime_text(chunk) do
    parts = []

    parts =
      if String.contains?(chunk, "muro__force") do
        parts ++ [force_class(chunk)]
      else
        parts
      end

    parts =
      if String.contains?(chunk, "Muro__Pair") do
        parts ++
          [
            """
            data Muro__Pair a b = Muro__Pair ~a ~b
              deriving (MuroP.Eq, MuroP.Show)
            #{pair_force(chunk)}
            """
          ]
      else
        parts
      end

    parts =
      if String.contains?(chunk, "Muro__Opt") do
        parts ++
          [
            """
            data Muro__Opt a = Muro__None | Muro__Some ~a
              deriving (MuroP.Eq, MuroP.Show)
            #{opt_force(chunk)}
            """
          ]
      else
        parts
      end

    parts =
      if String.contains?(chunk, "Muro__Stream") do
        parts ++
          [
            """
            data Muro__Stream a = Muro__Stream ~a ~(Muro__Stream a)
            #{stream_force(chunk)}
            """
          ]
      else
        parts
      end

    parts =
      if String.contains?(chunk, "Muro__Bytes") do
        parts ++
          [
            """
            data Muro__Bytes = Muro__BytesNil | Muro__BytesCons !MuroWord.Word8 !Muro__Bytes
              deriving (MuroP.Eq, MuroP.Show)
            #{bytes_force(chunk)}
            """
          ]
      else
        parts
      end

    Enum.join(parts, "\n")
  end

  # Ground instances and `Muro__Empty`. Container instances sit with the
  # data they walk, after this class.
  defp force_class(chunk) do
    empty =
      if String.contains?(chunk, "Muro__Empty") do
        """
        data Muro__Empty = Muro__Empty

        instance Muro__Force Muro__Empty where
          muro__force !v = v
        """
      else
        ""
      end

    """
    class Muro__Force a where
      muro__force :: a -> a

    instance Muro__Force MuroNat.Natural where
      muro__force !x = x

    instance Muro__Force () where
      muro__force !x = x

    instance Muro__Force MuroP.Bool where
      muro__force !x = x

    instance Muro__Force MuroP.String where
      muro__force !s = MuroP.seq (MuroP.length s) s

    instance Muro__Force MuroWord.Word8 where
      muro__force !x = x

    instance Muro__Force MuroWord.Word32 where
      muro__force !x = x

    instance Muro__Force MuroWord.Word64 where
      muro__force !x = x

    instance Muro__Force MuroInt.Int64 where
      muro__force !x = x

    instance Muro__Force (a -> b) where
      muro__force !f = f
    #{empty}
    """
  end

  defp pair_force(chunk) do
    if String.contains?(chunk, "muro__force") do
      """
      instance (Muro__Force a, Muro__Force b) => Muro__Force (Muro__Pair a b) where
        muro__force (Muro__Pair a b) = Muro__Pair (muro__force a) (muro__force b)
      """
    else
      ""
    end
  end

  defp opt_force(chunk) do
    if String.contains?(chunk, "muro__force") do
      """
      instance Muro__Force a => Muro__Force (Muro__Opt a) where
        muro__force Muro__None = Muro__None
        muro__force (Muro__Some a) = Muro__Some (muro__force a)
      """
    else
      ""
    end
  end

  defp stream_force(chunk) do
    if String.contains?(chunk, "muro__force") do
      """
      instance Muro__Force (Muro__Stream a) where
        muro__force !s = s
      """
    else
      ""
    end
  end

  defp bytes_force(chunk) do
    if String.contains?(chunk, "muro__force") do
      """
      instance Muro__Force Muro__Bytes where
        muro__force !xs = xs
      """
    else
      ""
    end
  end

  defp helper_text(chunk), do: helper_text(helper_chunks(), chunk, "")

  defp helper_text([], _chunk, acc), do: acc

  defp helper_text([{mark, src} | rest], chunk, acc) do
    # A helper is pulled in by the program or by a helper already chosen.
    acc =
      if String.contains?(chunk <> acc, mark) and not String.contains?(acc, mark <> " ::") do
        acc <> src <> "\n"
      else
        acc
      end

    helper_text(rest, chunk, acc)
  end

  defp helper_names do
    Enum.map(helper_chunks(), fn {mark, _} -> mark end)
  end

  defp helper_chunks do
    fixed() ++ word_chunks()
  end

  defp fixed do
    [
      {"muro__abort",
       """
       muro__abort :: a
       muro__abort = muro__abort
       """},
      {"muro__stream",
       """
       muro__stream :: (s -> Muro__Pair a s) -> s -> Muro__Stream a
       muro__stream step !seed = go seed
         where
           go !s = let Muro__Pair h s' = step s in MuroP.seq h (Muro__Stream h (go s'))
       """},
      {"muro__streamL",
       """
       muro__streamL :: (s -> Muro__Pair a s) -> s -> Muro__Stream a
       muro__streamL step !seed = go seed
         where
           go !s = let Muro__Pair h s' = step s in Muro__Stream h (go s')
       """},
      {"muro__streamE",
       """
       muro__streamE :: Muro__Pair a s -> Muro__Stream a
       muro__streamE p = go
         where
           go = let Muro__Pair h _ = p in MuroP.seq h (Muro__Stream h go)
       """},
      {"muro__streamEL",
       """
       muro__streamEL :: Muro__Pair a s -> Muro__Stream a
       muro__streamEL p = go
         where
           go = let Muro__Pair h _ = p in Muro__Stream h go
       """},
      {"muro__pack",
       """
       muro__pack :: [MuroWord.Word8] -> Muro__Bytes
       muro__pack [] = Muro__BytesNil
       muro__pack (b : bs) = Muro__BytesCons b (muro__pack bs)
       """},
      {"muro__bcat",
       """
       muro__bcat :: Muro__Bytes -> Muro__Bytes -> Muro__Bytes
       muro__bcat Muro__BytesNil !ys = ys
       muro__bcat (Muro__BytesCons b xs) !ys = Muro__BytesCons b (muro__bcat xs ys)
       """},
      {"muro__blen",
       """
       muro__blen :: Muro__Bytes -> MuroWord.Word64
       muro__blen xs = muro__blengo xs 0

       muro__blengo :: Muro__Bytes -> MuroWord.Word64 -> MuroWord.Word64
       muro__blengo Muro__BytesNil !n = n
       muro__blengo (Muro__BytesCons _ xs) !n = muro__blengo xs (n MuroP.+ 1)
       """},
      {"muro__bsub",
       """
       muro__bsub :: Muro__Bytes -> MuroWord.Word64 -> MuroWord.Word64 -> Muro__Bytes
       muro__bsub xs off len =
         case muro__bdrop xs off of
           Muro__None -> Muro__BytesNil
           Muro__Some ys ->
             case muro__btake ys len of
               Muro__None -> Muro__BytesNil
               Muro__Some zs -> zs

       muro__bdrop :: Muro__Bytes -> MuroWord.Word64 -> Muro__Opt Muro__Bytes
       muro__bdrop xs 0 = Muro__Some xs
       muro__bdrop Muro__BytesNil _ = Muro__None
       muro__bdrop (Muro__BytesCons _ xs) n = muro__bdrop xs (n MuroP.- 1)

       muro__btake :: Muro__Bytes -> MuroWord.Word64 -> Muro__Opt Muro__Bytes
       muro__btake _ 0 = Muro__Some Muro__BytesNil
       muro__btake Muro__BytesNil _ = Muro__None
       muro__btake (Muro__BytesCons b xs) n =
         case muro__btake xs (n MuroP.- 1) of
           Muro__None -> Muro__None
           Muro__Some ys -> Muro__Some (Muro__BytesCons b ys)
       """},
      {"muro__bget",
       """
       muro__bget :: Muro__Bytes -> MuroWord.Word64 -> Muro__Opt MuroWord.Word8
       muro__bget (Muro__BytesCons b _) 0 = Muro__Some b
       muro__bget (Muro__BytesCons _ xs) n = muro__bget xs (n MuroP.- 1)
       muro__bget Muro__BytesNil _ = Muro__None
       """},
      {"muro__btil",
       """
       muro__btil :: Muro__Bytes -> MuroWord.Word8 -> Muro__Bytes
       muro__btil Muro__BytesNil _ = Muro__BytesNil
       muro__btil (Muro__BytesCons b xs) c
         | b MuroP.== c = Muro__BytesNil
         | MuroP.otherwise = Muro__BytesCons b (muro__btil xs c)
       """},
      {"muro__baft",
       """
       muro__baft :: Muro__Bytes -> MuroWord.Word8 -> Muro__Bytes
       muro__baft Muro__BytesNil _ = Muro__BytesNil
       muro__baft (Muro__BytesCons b xs) c
         | b MuroP.== c = xs
         | MuroP.otherwise = muro__baft xs c
       """},
      {"muro__bfold",
       """
       muro__bfold :: (MuroWord.Word8 -> Muro__Bytes -> a -> a) -> a -> Muro__Bytes -> a
       muro__bfold _step !z Muro__BytesNil = z
       muro__bfold step !z (Muro__BytesCons b rest) = muro__bfold step (step b rest z) rest
       """},
      {"muro__utf8",
       """
       muro__utf8 :: MuroP.String -> Muro__Bytes
       muro__utf8 s = muro__utf8go (muro__force s)

       muro__utf8go :: MuroP.String -> Muro__Bytes
       muro__utf8go [] = Muro__BytesNil
       muro__utf8go (c : cs) =
         let !n = MuroP.fromEnum c
             !rest = muro__utf8go cs
         in muro__utf8cp n rest

       muro__utf8cp :: MuroP.Int -> Muro__Bytes -> Muro__Bytes
       muro__utf8cp n rest
         | n MuroP.< 128 = Muro__BytesCons (MuroP.fromIntegral n) rest
         | n MuroP.< 2048 =
             Muro__BytesCons (MuroP.fromIntegral (192 MuroP.+ MuroP.quot n 64))
               (Muro__BytesCons (MuroP.fromIntegral (128 MuroP.+ MuroP.rem n 64)) rest)
         | n MuroP.< 65536 =
             Muro__BytesCons (MuroP.fromIntegral (224 MuroP.+ MuroP.quot n 4096))
               (Muro__BytesCons (MuroP.fromIntegral (128 MuroP.+ MuroP.rem (MuroP.quot n 64) 64))
                 (Muro__BytesCons (MuroP.fromIntegral (128 MuroP.+ MuroP.rem n 64)) rest))
         | MuroP.otherwise =
             Muro__BytesCons (MuroP.fromIntegral (240 MuroP.+ MuroP.quot n 262144))
               (Muro__BytesCons (MuroP.fromIntegral (128 MuroP.+ MuroP.rem (MuroP.quot n 4096) 64))
                 (Muro__BytesCons (MuroP.fromIntegral (128 MuroP.+ MuroP.rem (MuroP.quot n 64) 64))
                   (Muro__BytesCons (MuroP.fromIntegral (128 MuroP.+ MuroP.rem n 64)) rest)))
       """}
    ]
  end

  @widths [
    {:u8, "U8", "MuroWord.Word8", 256, 8, false},
    {:u32, "U32", "MuroWord.Word32", 4_294_967_296, 32, false},
    {:u64, "U64", "MuroWord.Word64", @u64, 64, false},
    {:i64, "I64", "MuroInt.Int64", @u64, 64, true}
  ]

  defp word_chunks do
    Enum.flat_map(@widths, fn {_k, tag, ty, mod, bits, signed?} ->
      [
        {"muro__of#{tag}", of_src(tag, ty, mod, signed?)},
        {"muro__ton#{tag}", ton_src(tag, ty, signed?)},
        {"muro__shl#{tag}", shl_src(tag, ty, bits)},
        {"muro__shr#{tag}", shr_src(tag, ty, bits, signed?)},
        {"muro__cadd#{tag}", checked_src("cadd", tag, ty, mod, signed?, "+")},
        {"muro__csub#{tag}", checked_src("csub", tag, ty, mod, signed?, "-")},
        {"muro__cmul#{tag}", checked_src("cmul", tag, ty, mod, signed?, "*")},
        {"muro__div#{tag}", div_src(tag, ty, signed?)},
        {"muro__rem#{tag}", rem_src(tag, ty, signed?)}
      ]
    end)
  end

  defp of_src(tag, ty, _mod, true) do
    """
    muro__of#{tag} :: MuroNat.Natural -> #{ty}
    muro__of#{tag} !n = MuroP.fromInteger (MuroP.toInteger (n `MuroP.rem` #{@u64}))
    """
  end

  defp of_src(tag, ty, mod, false) do
    """
    muro__of#{tag} :: MuroNat.Natural -> #{ty}
    muro__of#{tag} !n = MuroP.fromIntegral (n `MuroP.rem` #{mod})
    """
  end

  defp ton_src(tag, ty, true) do
    """
    muro__ton#{tag} :: #{ty} -> MuroNat.Natural
    muro__ton#{tag} !x =
      if x MuroP.< 0
        then MuroP.fromInteger ((MuroP.toInteger x) MuroP.+ #{@u64})
        else MuroP.fromIntegral x
    """
  end

  defp ton_src(tag, ty, false) do
    """
    muro__ton#{tag} :: #{ty} -> MuroNat.Natural
    muro__ton#{tag} !x = MuroP.fromIntegral x
    """
  end

  defp shl_src(tag, ty, bits) do
    """
    muro__shl#{tag} :: #{ty} -> MuroNat.Natural -> #{ty}
    muro__shl#{tag} !x !n =
      if n MuroP.>= #{bits} then 0 else MuroBits.shiftL x (MuroP.fromIntegral n)
    """
  end

  defp shr_src(tag, ty, bits, true) do
    """
    muro__shr#{tag} :: #{ty} -> MuroNat.Natural -> #{ty}
    muro__shr#{tag} !x !n =
      if n MuroP.>= #{bits}
        then (if x MuroP.< 0 then -1 else 0)
        else MuroBits.shiftR x (MuroP.fromIntegral n)
    """
  end

  defp shr_src(tag, ty, bits, false) do
    """
    muro__shr#{tag} :: #{ty} -> MuroNat.Natural -> #{ty}
    muro__shr#{tag} !x !n =
      if n MuroP.>= #{bits} then 0 else MuroBits.shiftR x (MuroP.fromIntegral n)
    """
  end

  defp checked_src(op, tag, ty, mod, false, sym) do
    bound = if sym == "-", do: "y MuroP.<= x", else: "s MuroP.< #{mod}"

    body =
      if sym == "-" do
        "if #{bound} then Muro__Some (x MuroP.- y) else Muro__None"
      else
        """
        let !s = ((MuroP.fromIntegral x) MuroP.#{sym} (MuroP.fromIntegral y)) :: MuroNat.Natural
          in if #{bound} then Muro__Some (MuroP.fromIntegral s) else Muro__None
        """
      end

    """
    muro__#{op}#{tag} :: #{ty} -> #{ty} -> Muro__Opt #{ty}
    muro__#{op}#{tag} !x !y =
      #{body}
    """
  end

  defp checked_src(op, tag, ty, _mod, true, sym) do
    """
    muro__#{op}#{tag} :: #{ty} -> #{ty} -> Muro__Opt #{ty}
    muro__#{op}#{tag} !x !y =
      let !s = ((MuroP.toInteger x) MuroP.#{sym} (MuroP.toInteger y)) :: MuroP.Integer
      in if (s MuroP.>= #{@i64_min}) MuroP.&& (s MuroP.<= #{@i64_max})
           then Muro__Some (MuroP.fromInteger s)
           else Muro__None
    """
  end

  defp div_src(tag, ty, false) do
    """
    muro__div#{tag} :: #{ty} -> #{ty} -> Muro__Opt #{ty}
    muro__div#{tag} !x !y =
      if y MuroP.== 0 then Muro__None else Muro__Some (MuroP.quot x y)
    """
  end

  defp div_src(tag, ty, true) do
    """
    muro__div#{tag} :: #{ty} -> #{ty} -> Muro__Opt #{ty}
    muro__div#{tag} !x !y
      | y MuroP.== 0 = Muro__None
      | (x MuroP.== (MuroP.fromInteger (#{@i64_min}) :: #{ty})) MuroP.&& (y MuroP.== (-1)) = Muro__None
      | MuroP.otherwise = Muro__Some (MuroP.quot x y)
    """
  end

  defp rem_src(tag, ty, false) do
    """
    muro__rem#{tag} :: #{ty} -> #{ty} -> Muro__Opt #{ty}
    muro__rem#{tag} !x !y =
      if y MuroP.== 0 then Muro__None else Muro__Some (MuroP.rem x y)
    """
  end

  defp rem_src(tag, ty, true) do
    """
    muro__rem#{tag} :: #{ty} -> #{ty} -> Muro__Opt #{ty}
    muro__rem#{tag} !x !y
      | y MuroP.== 0 = Muro__None
      | (x MuroP.== (MuroP.fromInteger (#{@i64_min}) :: #{ty})) MuroP.&& (y MuroP.== (-1)) = Muro__None
      | MuroP.otherwise = Muro__Some (MuroP.rem x y)
    """
  end
end
