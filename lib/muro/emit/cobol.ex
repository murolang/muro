defmodule Muro.Emit.Cobol do
  @moduledoc """
  GnuCOBOL image of a book.

  One free-format file. Recursive runs are `IS RECURSIVE` subprograms with
  `LOCAL-STORAGE`; non-recursive runs use `WORKING-STORAGE`. `Nat`,
  `U8`, `U32`, `U64`, `I64`, and `WBool` are native binary fields.
  A slice or a string is a length plus a fixed `PIC X` buffer of
  #{4096} octets. A closed literal longer than that is refused at emit
  time. A concatenation past that stops the process with status 1.
  Spec and evidence are omitted. A session, a choreography, a keyed
  family, a temporal formula, a stream, a lambda, a fold, an F32
  operator, polymorphic data, indexed data, or recursive data is refused.

  `Nat` in this image is a checked 64-bit word. A closed numeral above
  2^64-1 is refused, and `suc` traps at 2^64-1.
  """

  alias Muro.Emit.CobolWords

  @cap 4096
  @u64 18_446_744_073_709_551_616
  @half 9_223_372_036_854_775_808
  @i64max 9_223_372_036_854_775_807
  @reserved_ids ["MURO-BITOP", "MURO-TRAP", "MURO-NAT-TRAP"]

  @doc false
  def slice_cap, do: @cap

  @doc false
  def mangle(name) when is_binary(name), do: hd(mangle_all([name]))

  @doc false
  def mangle_all(names) when is_list(names), do: assign(names, MapSet.new())

  @doc """
  Free-format GnuCOBOL for the runs in `book`.

  `path` is the book path. It selects the entry-file runs. Other runs
  are emitted only when an entry-file run reaches them.
  """
  def render(book, path, opts \\ []) when is_list(book) and is_binary(path) and is_list(opts) do
    case Muro.Emit.F32Refuse.prepare(book, :cobol) do
      {:error, msg} ->
        {:error, msg}

      {:ok, book, notes} ->
        case render_book(book, path) do
          {:ok, src} -> {:ok, source_header() <> Muro.Emit.F32Refuse.banner(:cobol, notes) <> src}
          other -> other
        end
    end
  end

  defp source_header do
    """
    >>SOURCE FORMAT FREE
    *> GnuCOBOL image. Nat and machine words are native binary. Slice capacity is #{@cap}.
    """
  end

  defp render_book(book, path) do
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    with :ok <- Muro.Fail.refuse_emit(book),
         :ok <- refuse_kinds(book) do
      book = keep_reachable(book, path)
      runs = Enum.filter(book, &(Map.get(&1, :mode) == :run))

      if runs == [] do
        {:error, "#{Path.basename(path)} has no run to emit"}
      else
        compile(book, runs)
      end
    end
  end

  defp refuse_kinds(book) do
    case Enum.find(book, &(Map.get(&1, :kind) in [:session, :choreography, :family, :temporal])) do
      nil -> :ok
      %{kind: kind, name: name} -> {:error, "cobol: #{kind_word(kind)} in #{name}"}
    end
  end

  defp kind_word(:session), do: "session"
  defp kind_word(:choreography), do: "choreography"
  defp kind_word(:family), do: "keyed family"
  defp kind_word(:temporal), do: "temporal formula"

  defp keep_reachable(book, path) do
    roots =
      for d <- book,
          Map.get(d, :mode) == :run,
          same_file?(Map.get(d, :file), path),
          do: d.name

    keep = close_mentions(book, MapSet.new(roots))

    Enum.filter(book, fn d ->
      Map.get(d, :mode) != :run or MapSet.member?(keep, d.name)
    end)
  end

  defp same_file?(file, path) when is_binary(file) and is_binary(path) do
    Path.expand(file) == Path.expand(path)
  end

  defp same_file?(_, _), do: false

  defp close_mentions(book, keep) do
    runs = Enum.filter(book, &(Map.get(&1, :mode) == :run and MapSet.member?(keep, &1.name)))

    more =
      Enum.reduce(runs, keep, fn d, acc ->
        MapSet.union(acc, mentions(Map.get(d, :body), mentions(Map.get(d, :type), MapSet.new())))
      end)

    if MapSet.equal?(more, keep), do: keep, else: close_mentions(book, more)
  end

  defp mentions({:def, name}, acc) when is_binary(name), do: MapSet.put(acc, name)
  defp mentions({:var, name}, acc) when is_binary(name), do: MapSet.put(acc, name)

  defp mentions(t, acc) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.reduce(acc, &mentions/2)
  end

  defp mentions(t, acc) when is_list(t), do: Enum.reduce(t, acc, &mentions/2)
  defp mentions(_, acc), do: acc

  defp compile(book, _runs) do
    case Muro.IR.elaborate(book, refuse_f32: true) do
      {:error, reason} ->
        {:error, reason}

      {:ok, funs} ->
        try do
          schema = schema_of(book)
          ids = assign(Enum.map(funs, & &1.name), MapSet.new(@reserved_ids))
          id_of = Map.new(Enum.zip(Enum.map(funs, & &1.name), ids))

          known =
            Map.new(funs, fn fun -> {fun.name, Map.put(fun, :id, Map.fetch!(id_of, fun.name))} end)

          {recursive, tco} = analyze_recursion(funs)

          {texts, need} =
            Enum.reduce(funs, {[], false}, fn fun, {acc, need} ->
              {text, need2} =
                emit_fun(
                  fun,
                  known,
                  schema,
                  id_of,
                  MapSet.member?(recursive, fun.name),
                  MapSet.member?(tco, fun.name)
                )

              {[text | acc], need or need2}
            end)

          body = texts |> Enum.reverse() |> Enum.join("\n")
          extra = if need, do: "\n" <> bitop_program(), else: ""
          {:ok, body <> extra}
        catch
          {:cobol, msg} -> {:error, msg}
        end
    end
  end

  defp analyze_recursion(funs) do
    info =
      Map.new(funs, fn fun ->
        {non_tail, has_tail_self?} = scan_calls(fun.body, true, fun.name, MapSet.new(), false)
        {fun.name, {non_tail, has_tail_self?}}
      end)

    real_calls = Map.new(info, fn {name, {non_tail, _}} -> {name, non_tail} end)

    recursive =
      funs
      |> Enum.filter(fn fun -> reaches_self?(fun.name, real_calls) end)
      |> MapSet.new(& &1.name)

    tco =
      funs
      |> Enum.filter(fn fun ->
        {_, has_tail_self?} = Map.fetch!(info, fun.name)
        has_tail_self? and not MapSet.member?(recursive, fun.name)
      end)
      |> MapSet.new(& &1.name)

    {recursive, tco}
  end

  defp scan_calls({:let, _name, :erased, _g, _val, body}, tail?, self_name, acc, tself) do
    scan_calls(body, tail?, self_name, acc, tself)
  end

  defp scan_calls({:let, _name, _lay, _g, val, body}, tail?, self_name, acc, tself) do
    {acc, tself} = scan_calls(val, false, self_name, acc, tself)
    scan_calls(body, tail?, self_name, acc, tself)
  end

  defp scan_calls({:letp, _a, _b, scrut, body}, tail?, self_name, acc, tself) do
    {acc, tself} = scan_calls(scrut, false, self_name, acc, tself)
    scan_calls(body, tail?, self_name, acc, tself)
  end

  defp scan_calls({:match, scrut, arms}, tail?, self_name, acc, tself) do
    {acc, tself} = scan_calls(scrut, false, self_name, acc, tself)

    Enum.reduce(arms, {acc, tself}, fn {:arm, _ctor, _binders, body}, {a, ts} ->
      scan_calls(body, tail?, self_name, a, ts)
    end)
  end

  defp scan_calls({:call, name, args}, tail?, self_name, acc, tself) when is_binary(name) do
    {acc, tself} = scan_calls(args, false, self_name, acc, tself)

    if tail? and name == self_name do
      {acc, true}
    else
      {MapSet.put(acc, name), tself}
    end
  end

  defp scan_calls(t, _tail?, self_name, acc, tself) when is_tuple(t) do
    t
    |> Tuple.to_list()
    |> Enum.reduce({acc, tself}, fn el, {a, ts} ->
      scan_calls(el, false, self_name, a, ts)
    end)
  end

  defp scan_calls(t, _tail?, self_name, acc, tself) when is_list(t) do
    Enum.reduce(t, {acc, tself}, fn el, {a, ts} ->
      scan_calls(el, false, self_name, a, ts)
    end)
  end

  defp scan_calls(_, _tail?, _self_name, acc, tself), do: {acc, tself}

  defp reaches_self?(start, calls) do
    next = Map.get(calls, start, MapSet.new())
    bfs_reaches?(MapSet.to_list(next), MapSet.new(), start, calls)
  end

  defp bfs_reaches?([], _seen, _target, _calls), do: false

  defp bfs_reaches?([node | rest], seen, target, calls) do
    cond do
      node == target ->
        true

      MapSet.member?(seen, node) ->
        bfs_reaches?(rest, seen, target, calls)

      true ->
        next = Map.get(calls, node, MapSet.new()) |> MapSet.to_list()
        bfs_reaches?(next ++ rest, MapSet.put(seen, node), target, calls)
    end
  end

  defp emit_fun(fun, known, schema, _id_of, recursive?, tco?) do
    if Map.get(fun, :fold) == true or term_has?(fun.body, :bfold) do
      boom("cobol: fold in #{fun.name}")
    end

    refuse_term(fun.body, fun.name)
    Enum.each(fun.params, fn p -> demand_lay(Muro.IR.param_lay(p), schema, fun.name) end)
    demand_lay(fun.ret, schema, fun.name)

    id = Map.fetch!(known, fun.name).id
    params = Enum.with_index(fun.params, 1)

    param_prefix = if tco?, do: "A", else: "P"

    env =
      Map.new(params, fn {p, i} -> {Muro.IR.param_name(p), "#{param_prefix}#{i}"} end)

    lays =
      Map.new(params, fn {p, i} -> {"P#{i}", Muro.IR.param_lay(p)} end)
      |> Map.put("RET", fun.ret)

    places = index_places("RET", fun.ret, schema, lays)

    places =
      Enum.reduce(params, places, fn {p, i}, acc ->
        acc = index_places("P#{i}", Muro.IR.param_lay(p), schema, acc)
        if tco?, do: index_places("A#{i}", Muro.IR.param_lay(p), schema, acc), else: acc
      end)

    tco_locals =
      if tco? do
        Enum.map(params, fn {p, i} -> {"A#{i}", Muro.IR.param_lay(p)} end) |> Enum.reverse()
      else
        []
      end

    st = %{
      env: env,
      lays: Map.new(fun.params, fn p -> {Muro.IR.param_name(p), Muro.IR.param_lay(p)} end),
      places: places,
      locals: tco_locals,
      lines: [],
      tmp: 0,
      fun: fun.name,
      schema: schema,
      known: known,
      need_bit: false,
      cap: @cap,
      tco: tco?,
      tail: tco?
    }

    st = comp!(fun.body, "RET", st)
    {program_text(id, params, fun.ret, st, recursive?, tco?), st.need_bit}
  end

  defp refuse_term(t, name) do
    cond do
      term_has?(t, :bfold) -> boom("cobol: fold in #{name}")
      term_has?(t, :lam) -> boom("cobol: lambda in #{name}")
      term_has?(t, :f32) -> boom("cobol: machine in #{name} (f32)")
      stream_term?(t) -> boom("cobol: stream in #{name}")
      true -> :ok
    end
  end

  defp stream_term?(t), do: term_has?(t, :uncons) or term_has?(t, :stream) or term_tag?(t, :nu)

  defp term_has?(t, tag) when is_tuple(t) and tuple_size(t) > 0 do
    elem(t, 0) == tag or t |> Tuple.to_list() |> Enum.any?(&term_has?(&1, tag))
  end

  defp term_has?(t, tag) when is_list(t), do: Enum.any?(t, &term_has?(&1, tag))
  defp term_has?(_, _), do: false

  defp term_tag?(t, tag), do: term_has?(t, tag)

  defp program_text(id, params, ret, st, recursive?, tco?) do
    args = Enum.map(params, fn {_p, i} -> "P#{i}" end) ++ ["RET"]

    local_items =
      scratch_items() ++
        Enum.flat_map(Enum.reverse(st.locals), fn {n, lay} -> items(n, lay, 1, st.schema) end)

    link_items =
      Enum.flat_map(params, fn {p, i} -> items("P#{i}", Muro.IR.param_lay(p), 1, st.schema) end) ++
        items("RET", ret, 1, st.schema)

    body = Enum.reverse(st.lines) ++ ["GOBACK."]

    {prog_id, storage_sections} =
      if recursive? do
        {"PROGRAM-ID. #{id} IS RECURSIVE.",
         [
           "WORKING-STORAGE SECTION.",
           Enum.map_join(const_items(), "\n", & &1),
           "LOCAL-STORAGE SECTION.",
           Enum.map_join(local_items, "\n", & &1)
         ]}
      else
        {"PROGRAM-ID. #{id}.",
         [
           "WORKING-STORAGE SECTION.",
           Enum.map_join(const_items() ++ local_items, "\n", & &1)
         ]}
      end

    entry_lines =
      if tco? do
        copies =
          Enum.flat_map(params, fn {p, i} ->
            move_lines("P#{i}", "A#{i}", Muro.IR.param_lay(p), st.schema)
          end)

        if(copies == [],
          do: ["    CONTINUE."],
          else: [Enum.map_join(copies, "\n", &("    " <> &1)) <> "."]
        ) ++
          ["MURO-LOOP.", Enum.map_join(body, "\n", &("    " <> &1))]
      else
        [Enum.map_join(body, "\n", &("    " <> &1))]
      end

    ([
       "IDENTIFICATION DIVISION.",
       prog_id,
       "DATA DIVISION."
     ] ++
       storage_sections ++
       [
         "LINKAGE SECTION.",
         Enum.map_join(link_items, "\n", & &1),
         "PROCEDURE DIVISION USING BY REFERENCE #{Enum.join(args, " ")}.",
         "MURO-ENTRY."
       ] ++
       entry_lines ++
       [
         "MURO-TRAP.",
         "    DISPLAY \"cobol: slice capacity\" UPON SYSERR",
         "    STOP RUN RETURNING 1.",
         "MURO-NAT-TRAP.",
         "    DISPLAY \"cobol: nat overflow\" UPON SYSERR",
         "    STOP RUN RETURNING 1.",
         "END PROGRAM #{id}.",
         ""
       ])
    |> Enum.reject(&(&1 == ""))
    |> Enum.join("\n")
    |> Kernel.<>("\n")
  end

  defp const_items do
    [
      "01 MK-HALF USAGE BINARY-DOUBLE UNSIGNED VALUE 9223372036854775808.",
      "01 MK-Z USAGE BINARY-DOUBLE SIGNED VALUE -9223372036854775808."
    ]
  end

  defp scratch_items do
    [
      "01 MK-CELL.",
      "   03 MK-N USAGE BINARY-CHAR UNSIGNED.",
      "   03 MK-X REDEFINES MK-N PIC X.",
      "01 MK-U USAGE BINARY-DOUBLE UNSIGNED.",
      "01 MK-V USAGE BINARY-DOUBLE UNSIGNED.",
      "01 MK-T USAGE BINARY-DOUBLE UNSIGNED.",
      "01 MK-S USAGE BINARY-DOUBLE SIGNED.",
      "01 MK-I USAGE BINARY-LONG UNSIGNED.",
      "01 MK-J USAGE BINARY-LONG UNSIGNED.",
      "01 MK-D PIC S9(38).",
      "01 MK-Q USAGE BINARY-CHAR UNSIGNED.",
      "01 MK-W USAGE BINARY-CHAR UNSIGNED.",
      "01 MK-F USAGE BINARY-CHAR UNSIGNED."
    ]
  end

  # -- layouts and data ----------------------------------------------------

  defp schema_of(book) do
    data =
      for %{kind: :data, name: name} = d <- book, into: %{} do
        {name, data_schema(d, book)}
      end

    atoms = Muro.Ast.atoms(book)

    if atoms != [] and not Map.has_key?(data, "Atom") do
      ctors = Enum.map(atoms, &%{name: &1, fields: []})
      Map.put(data, "Atom", %{name: "Atom", bad: nil, ctors: ctors})
    else
      data
    end
  end

  defp data_schema(d, book) do
    cond do
      Map.get(d, :params, []) != [] ->
        %{name: d.name, bad: "cobol: polymorphic data #{d.name}", ctors: []}

      Map.get(d, :indices, []) != [] ->
        %{name: d.name, bad: "cobol: indexed data #{d.name}", ctors: []}

      true ->
        ctors =
          Enum.map(d.ctors, fn c ->
            fields =
              c.type
              |> telescope()
              |> Enum.flat_map(fn {q, a, _x} ->
                if Muro.IR.erased_qty?(q), do: [], else: [type_lay(a, book)]
              end)

            %{name: c.name, fields: fields}
          end)

        bad =
          Enum.find_value(ctors, fn c ->
            Enum.find_value(c.fields, &field_bad(&1, d.name))
          end)

        %{name: d.name, bad: bad, ctors: ctors}
    end
  end

  defp field_bad(:opaque, name), do: "cobol: opaque field in #{name}"
  defp field_bad({:stream, _}, name), do: "cobol: stream in #{name}"
  defp field_bad(:f32, name), do: "cobol: machine in #{name} (f32)"
  defp field_bad({:pair, a, b}, name), do: field_bad(a, name) || field_bad(b, name)
  defp field_bad({:opt, a}, name), do: field_bad(a, name)
  defp field_bad(_, _), do: nil

  defp telescope(t), do: telescope(t, [])
  defp telescope({:pi, q, a, x, b}, acc), do: telescope(b, [{q, a, x} | acc])
  defp telescope(_, acc), do: Enum.reverse(acc)

  defp type_lay(:nat, _book), do: :nat
  defp type_lay(:unit, _book), do: :unit
  defp type_lay(:atom, _book), do: {:data, "Atom"}
  defp type_lay(:bytes, _book), do: :slice
  defp type_lay(:slice, _book), do: :slice
  defp type_lay(:string, _book), do: :string
  defp type_lay(:i64, _book), do: :i64
  defp type_lay(:f32ty, _book), do: :f32
  defp type_lay({:word, {:ty, :u8}, []}, _book), do: :u8
  defp type_lay({:word, {:ty, :u32}, []}, _book), do: :u32
  defp type_lay({:word, {:ty, :u64}, []}, _book), do: :u64
  defp type_lay({:word, :bool, []}, _book), do: :wbool
  defp type_lay({:word, {:optk, k}, []}, _book), do: {:opt, word_lay(k)}

  defp type_lay({:word, :opt, [a]}, book), do: {:opt, type_lay(a, book)}

  defp type_lay({:prod, a, b}, book), do: {:pair, type_lay(a, book), type_lay(b, book)}

  defp type_lay({:var, name}, book) do
    if Enum.any?(book, &(Map.get(&1, :kind) == :data and &1.name == name)),
      do: {:data, name},
      else: :opaque
  end

  defp type_lay({:app, f, _}, book), do: type_lay(f, book)
  defp type_lay({:ann, e, _}, book), do: type_lay(e, book)
  defp type_lay({:stream, a}, book), do: {:stream, type_lay(a, book)}
  defp type_lay(_, _), do: :opaque

  defp word_lay(:u8), do: :u8
  defp word_lay(:u32), do: :u32
  defp word_lay(:u64), do: :u64
  defp word_lay(:i64), do: :i64
  defp word_lay(k), do: k

  defp demand_lay(lay, schema, fun) do
    case walk_lay(lay, schema, []) do
      :ok -> :ok
      {:error, msg} -> boom(msg <> mention(fun, msg))
    end
  end

  defp mention(fun, msg) do
    cond do
      String.contains?(msg, " in ") -> ""
      String.starts_with?(msg, "cobol: recursive data") -> ""
      String.starts_with?(msg, "cobol: polymorphic data") -> ""
      String.starts_with?(msg, "cobol: indexed data") -> ""
      String.contains?(msg, fun) -> ""
      true -> " in #{fun}"
    end
  end

  defp walk_lay(:opaque, _schema, _path), do: {:error, "cobol: unsupported"}
  defp walk_lay(:f32, _schema, _path), do: {:error, "cobol: machine"}
  defp walk_lay({:stream, _}, _schema, _path), do: {:error, "cobol: stream"}

  defp walk_lay(lay, _schema, _path)
       when lay in [:nat, :unit, :u8, :u32, :u64, :i64, :wbool, :slice, :string, :bunc],
       do: :ok

  defp walk_lay({:pair, a, b}, schema, path) do
    with :ok <- walk_lay(a, schema, path), do: walk_lay(b, schema, path)
  end

  defp walk_lay({:opt, a}, schema, path), do: walk_lay(a, schema, path)

  defp walk_lay({:data, name}, schema, path) do
    cond do
      name in path ->
        {:error, "cobol: recursive data #{name}"}

      not Map.has_key?(schema, name) ->
        {:error, "cobol: opaque field in #{name}"}

      schema[name].bad != nil ->
        {:error, schema[name].bad}

      true ->
        schema[name].ctors
        |> Enum.flat_map(& &1.fields)
        |> Enum.reduce_while(:ok, fn lay, :ok ->
          case walk_lay(lay, schema, [name | path]) do
            :ok -> {:cont, :ok}
            err -> {:halt, err}
          end
        end)
    end
  end

  defp walk_lay(_lay, _schema, _path), do: {:error, "cobol: unsupported"}

  defp ctor(schema, data, name) do
    case schema[data] do
      %{ctors: ctors} ->
        case Enum.find_index(ctors, &(&1.name == name)) do
          nil -> boom("cobol: unsupported in data #{data}")
          i -> {i, Enum.at(ctors, i)}
        end

      _ ->
        boom("cobol: unsupported in data #{data}")
    end
  end

  # -- statements ----------------------------------------------------------

  defp comp!(tm, dest, st) do
    case comp(tm, dest, st) do
      {:ok, st} -> st
      {:error, msg} -> boom(msg)
    end
  end

  defp comp({:let, _name, :erased, _g, _val, body}, dest, st), do: comp(body, dest, st)

  defp comp({:let, name, lay, _g, val, body}, dest, st) do
    demand_lay(lay, st.schema, st.fun)
    {tmp, st} = alloc(lay, st)
    tail = st.tail
    st = comp!(val, tmp, %{st | tail: false})
    outer = st
    st = %{st | env: Map.put(st.env, name, tmp), lays: Map.put(st.lays, name, lay), tail: tail}
    st = comp!(body, dest, st)
    {:ok, %{st | env: outer.env, lays: outer.lays, tail: tail}}
  end

  defp comp({:letp, a, b, scrut, body}, dest, st) do
    lay = lay_of(scrut, st)
    {la, lb} = pair_halves(lay)
    {tmp, st} = alloc(lay, st)
    tail = st.tail
    st = comp!(scrut, tmp, %{st | tail: false})
    outer = st

    st = %{
      st
      | env: st.env |> Map.put(a, piece(tmp, "A")) |> Map.put(b, piece(tmp, "R")),
        lays: st.lays |> Map.put(a, la) |> Map.put(b, lb),
        tail: tail
    }

    st = comp!(body, dest, st)
    {:ok, %{st | env: outer.env, lays: outer.lays, tail: tail}}
  end

  defp comp({:match, {:wrd, _k, :none, []}, arms}, dest, st) do
    none = arm!(arms, "wnone")
    comp(arm_body(none), dest, st)
  end

  defp comp({:match, scrut, arms}, dest, st) do
    case lay_of(scrut, st) do
      :abort ->
        {:ok, comp!(scrut, dest, st)}

      lay ->
        demand_lay(lay, st.schema, st.fun)
        {tmp, st} = alloc(lay, st)
        tail = st.tail
        st = comp!(scrut, tmp, %{st | tail: false})
        {:ok, match_on(lay, tmp, arms, dest, %{st | tail: tail})}
    end
  end

  defp comp({:var, name}, dest, st) do
    src = Map.get(st.env, name) || boom("cobol: unsupported in #{st.fun}")
    lay = Map.get(st.lays, name) || boom("cobol: unsupported in #{st.fun}")
    {:ok, emit(st, move_lines(src, dest, lay, st.schema))}
  end

  defp comp({:call, name, args}, dest, st) do
    fun = Map.get(st.known, name) || boom("cobol: unsupported in #{st.fun}")
    lays = Enum.map(fun.params, &Muro.IR.param_lay/1)

    if length(lays) != length(args) do
      boom("cobol: unsupported in #{st.fun}")
    end

    if st.tco and st.tail and name == st.fun and dest == "RET" do
      {updates, st} =
        args
        |> Enum.zip(lays)
        |> Enum.with_index(1)
        |> Enum.reduce({[], %{st | tail: false}}, fn {{arg, lay}, i}, {acc, st} ->
          target = "A#{i}"

          case arg do
            {:var, vname} when is_map_key(st.env, vname) ->
              if Map.fetch!(st.env, vname) == target do
                {acc, st}
              else
                {tmp, st} = alloc(lay, st)
                st = comp!(arg, tmp, st)
                {[{tmp, target, lay} | acc], st}
              end

            _ ->
              {tmp, st} = alloc(lay, st)
              st = comp!(arg, tmp, st)
              {[{tmp, target, lay} | acc], st}
          end
        end)

      moves =
        updates
        |> Enum.reverse()
        |> Enum.flat_map(fn {tmp, target, lay} ->
          move_lines(tmp, target, lay, st.schema)
        end)

      {:ok, emit(%{st | tail: true}, moves ++ ["GO TO MURO-LOOP"])}
    else
      tail = st.tail

      {tmps, st} =
        Enum.zip(args, lays)
        |> Enum.reduce({[], %{st | tail: false}}, fn {arg, lay}, {acc, st} ->
          {tmp, st} = alloc(lay, st)
          st = comp!(arg, tmp, st)
          {[tmp | acc], st}
        end)

      tmps = Enum.reverse(tmps)
      {ret, st} = alloc(fun.ret, st)

      using = Enum.join(tmps ++ [ret], " ")

      st =
        emit(%{st | tail: tail}, [
          "CALL \"#{fun.id}\" USING BY REFERENCE #{using}"
        ])

      {:ok, emit(st, move_lines(ret, dest, fun.ret, st.schema))}
    end
  end

  defp comp({:pair, a, b}, dest, st) do
    {:pair, la, lb} = Map.fetch!(st.places, dest)
    {ta, st} = alloc(la, st)
    st = comp!(a, ta, st)
    {tb, st} = alloc(lb, st)
    st = comp!(b, tb, st)

    {:ok,
     emit(
       st,
       move_lines(ta, piece(dest, "A"), la, st.schema) ++
         move_lines(tb, piece(dest, "R"), lb, st.schema)
     )}
  end

  defp comp({:con, data, ctor, fields}, dest, st) do
    {index, spec} = ctor(st.schema, data, ctor)

    if length(fields) != length(spec.fields) do
      boom("cobol: unsupported in #{st.fun}")
    end

    st = emit(st, ["MOVE #{index} TO #{piece(dest, "G")}"])

    st =
      fields
      |> Enum.zip(spec.fields)
      |> Enum.with_index()
      |> Enum.reduce(st, fn {{tm, lay}, i}, st ->
        path = piece(dest, "C#{index}F#{i}")
        {tmp, st} = alloc(lay, st)
        st = comp!(tm, tmp, st)
        emit(st, move_lines(tmp, path, lay, st.schema))
      end)

    {:ok, st}
  end

  defp comp(:ze, dest, st), do: {:ok, emit(st, ["MOVE 0 TO #{dest}"])}
  defp comp(:tt, dest, st), do: {:ok, emit(st, ["MOVE 0 TO #{dest}"])}

  defp comp(:abort, _dest, st),
    do: {:ok, emit(st, ["DISPLAY \"cobol: abort\" UPON SYSERR", "STOP RUN RETURNING 1"])}

  defp comp({:nat, n}, dest, st) when is_integer(n) and n >= 0 do
    if n >= @u64, do: boom("cobol: nat literal")
    {:ok, emit(st, u64_lines(dest, n))}
  end

  defp comp({:su, t}, dest, st) do
    {tmp, st} = alloc(:nat, st)
    st = comp!(t, tmp, st)

    {:ok,
     emit(st, [
       "IF #{tmp} = 18446744073709551615",
       "PERFORM MURO-NAT-TRAP",
       "END-IF",
       "MOVE #{tmp} TO #{dest}",
       "ADD 1 TO #{dest}"
     ])}
  end

  defp comp({:byt, bin}, dest, st) when is_binary(bin) do
    if byte_size(bin) > @cap, do: boom("cobol: slice literal exceeds #{@cap}")
    {:ok, emit(st, blob_lines(dest, bin, nil))}
  end

  defp comp({:str, bin}, dest, st) when is_binary(bin) do
    if byte_size(bin) > @cap, do: boom("cobol: slice literal exceeds #{@cap}")
    {:ok, emit(st, blob_lines(dest, bin, Muro.Print.scalar_count(bin)))}
  end

  defp comp({:bcat, a, b}, dest, st), do: {:ok, bin_cat(a, b, dest, st, :slice)}
  defp comp({:scat, a, b}, dest, st), do: {:ok, bin_cat(a, b, dest, st, :string)}

  defp comp({:blen, a}, dest, st) do
    {tmp, st} = alloc(:slice, st)
    st = comp!(a, tmp, st)
    {:ok, emit(st, ["MOVE #{piece(tmp, "L")} TO #{dest}"])}
  end

  defp comp({:slen, a}, dest, st) do
    {tmp, st} = alloc(:string, st)
    st = comp!(a, tmp, st)
    {:ok, emit(st, ["MOVE #{piece(tmp, "C")} TO #{dest}"])}
  end

  defp comp({:beq, a, b}, dest, st), do: {:ok, bin_eq(a, b, dest, st, :slice)}
  defp comp({:seq, a, b}, dest, st), do: {:ok, bin_eq(a, b, dest, st, :string)}

  defp comp({:bsub, s, off, len}, dest, st) do
    {ss, st} = alloc(:slice, st)
    st = comp!(s, ss, st)
    {oo, st} = alloc(:u64, st)
    st = comp!(off, oo, st)
    {ll, st} = alloc(:u64, st)
    st = comp!(len, ll, st)
    {:ok, emit(st, sub_lines(ss, oo, ll, dest))}
  end

  defp comp({:bget, s, i}, dest, st) do
    {ss, st} = alloc(:slice, st)
    st = comp!(s, ss, st)
    {ii, st} = alloc(:u64, st)
    st = comp!(i, ii, st)
    {:ok, emit(st, get_lines(ss, ii, dest))}
  end

  defp comp({:btil, s, b}, dest, st), do: {:ok, split_lines(s, b, dest, st, :til)}
  defp comp({:baft, s, b}, dest, st), do: {:ok, split_lines(s, b, dest, st, :aft)}

  defp comp({:bunc, s}, dest, st) do
    {ss, st} = alloc(:slice, st)
    st = comp!(s, ss, st)
    {:ok, emit(st, uncons_lines(ss, dest))}
  end

  defp comp({:sbytes, s}, dest, st) do
    {ss, st} = alloc(:string, st)
    st = comp!(s, ss, st)

    lines = [
      "MOVE #{piece(ss, "L")} TO #{piece(dest, "L")}",
      "IF #{piece(ss, "L")} > 0",
      "MOVE #{piece(ss, "B")}(1:#{piece(ss, "L")}) TO #{piece(dest, "B")}(1:#{piece(ss, "L")})",
      "END-IF"
    ]

    {:ok, emit(st, lines)}
  end

  defp comp({:wrd, k, op, args}, dest, st), do: {:ok, comp_word(k, op, args, dest, st)}

  defp comp(_other, _dest, st), do: {:error, "cobol: unsupported in #{st.fun}"}

  defp pair_halves({:pair, a, b}), do: {a, b}
  defp pair_halves(:bunc), do: {:u8, :slice}
  defp pair_halves(_), do: boom("cobol: unsupported")

  # -- match ---------------------------------------------------------------

  defp match_on(:nat, tmp, arms, dest, st) do
    zero = arm!(arms, "zero")
    suc = arm!(arms, "suc")
    [binder] = suc_binders(suc)
    {pred, st} = alloc(:nat, st)
    {zlines, st} = isolate(st, st, fn s -> comp!(arm_body(zero), dest, s) end)
    bound = %{st | env: Map.put(st.env, binder, pred), lays: Map.put(st.lays, binder, :nat)}
    {slines, st} = isolate(st, bound, fn s -> comp!(arm_body(suc), dest, s) end)

    emit(
      st,
      [
        "IF #{tmp} = 0"
      ] ++
        zlines ++
        [
          "ELSE",
          "MOVE #{tmp} TO #{pred}",
          "SUBTRACT 1 FROM #{pred}"
        ] ++ slines ++ ["END-IF"]
    )
  end

  defp match_on(:wbool, tmp, arms, dest, st) do
    tarm = arm!(arms, "wtrue")
    farm = arm!(arms, "wfalse")
    {tlines, st} = isolate(st, st, fn s -> comp!(arm_body(tarm), dest, s) end)
    {flines, st} = isolate(st, st, fn s -> comp!(arm_body(farm), dest, s) end)

    emit(st, ["IF #{tmp} = 1"] ++ tlines ++ ["ELSE"] ++ flines ++ ["END-IF"])
  end

  defp match_on({:opt, pay}, tmp, arms, dest, st) do
    some = arm!(arms, "wsome")
    none = arm!(arms, "wnone")
    [binder] = suc_binders(some)
    path = piece(tmp, "P")
    bound = %{st | env: Map.put(st.env, binder, path), lays: Map.put(st.lays, binder, pay)}
    {slines, st} = isolate(st, bound, fn s -> comp!(arm_body(some), dest, s) end)
    {nlines, st} = isolate(st, st, fn s -> comp!(arm_body(none), dest, s) end)

    emit(st, ["IF #{piece(tmp, "G")} = 1"] ++ slines ++ ["ELSE"] ++ nlines ++ ["END-IF"])
  end

  defp match_on(:bunc, tmp, arms, dest, st) do
    just = arm!(arms, "just")
    nothing = arm!(arms, "nothing")
    [binder] = suc_binders(just)
    path = piece(tmp, "P")

    bound = %{
      st
      | env: Map.put(st.env, binder, path),
        lays: Map.put(st.lays, binder, {:pair, :u8, :slice})
    }

    {jlines, st} = isolate(st, bound, fn s -> comp!(arm_body(just), dest, s) end)
    {nlines, st} = isolate(st, st, fn s -> comp!(arm_body(nothing), dest, s) end)

    emit(st, ["IF #{piece(tmp, "G")} = 1"] ++ jlines ++ ["ELSE"] ++ nlines ++ ["END-IF"])
  end

  defp match_on({:data, _name}, _tmp, [], dest, st), do: comp!(:abort, dest, st)

  defp match_on({:data, name}, tmp, arms, dest, st) do
    parts =
      Enum.reduce(arms, {st, []}, fn arm, {st, acc} ->
        {:arm, ctor, binders, body} = arm
        {index, spec} = ctor(st.schema, name, ctor)

        if length(binders) != length(spec.fields) do
          boom("cobol: unsupported in #{st.fun}")
        end

        bound =
          Enum.zip(binders, spec.fields)
          |> Enum.with_index()
          |> Enum.reduce(st, fn {{b, lay}, i}, st ->
            path = piece(tmp, "C#{index}F#{i}")
            %{st | env: Map.put(st.env, b, path), lays: Map.put(st.lays, b, lay)}
          end)

        {lines, st} = isolate(st, bound, fn s -> comp!(body, dest, s) end)
        {st, [{index, lines} | acc]}
      end)

    {st, rev} = parts

    whens =
      rev
      |> Enum.reverse()
      |> Enum.flat_map(fn {index, lines} -> ["WHEN #{index}"] ++ lines end)

    emit(st, ["EVALUATE #{piece(tmp, "G")}"] ++ whens ++ ["END-EVALUATE"])
  end

  defp match_on(_lay, _tmp, _arms, _dest, st), do: boom("cobol: unsupported in #{st.fun}")

  defp arm!(arms, name) do
    Enum.find(arms, fn {:arm, n, _, _} -> n == name end) || boom("cobol: unsupported")
  end

  defp arm_body({:arm, _, _, body}), do: body
  defp suc_binders({:arm, _, binders, _}), do: binders

  defp isolate(outer, st, fun) do
    marker = length(st.lines)
    st2 = fun.(st)
    added = st2.lines |> Enum.take(length(st2.lines) - marker) |> Enum.reverse()
    {added, %{st2 | lines: outer.lines, env: outer.env, lays: outer.lays}}
  end

  # -- words ---------------------------------------------------------------

  defp comp_word(k, {:lit, k, n}, [], dest, st) when is_integer(n) and n >= 0 do
    cond do
      k == :i64 -> emit(st, i64_from_residue(dest, n))
      k in [:u8, :u32] -> emit(st, ["MOVE #{n} TO #{dest}"])
      true -> emit(st, u64_lines(dest, n))
    end
  end

  defp comp_word(_k, true, [], dest, st), do: emit(st, ["MOVE 1 TO #{dest}"])
  defp comp_word(_k, false, [], dest, st), do: emit(st, ["MOVE 0 TO #{dest}"])

  defp comp_word(_k, :none, [], dest, st), do: emit(st, ["MOVE 0 TO #{piece(dest, "G")}"])

  defp comp_word(_k, :some, [t], dest, st) do
    {:opt, pay} = Map.fetch!(st.places, dest)
    {tmp, st} = alloc(pay, st)
    st = comp!(t, tmp, st)

    emit(
      st,
      ["MOVE 1 TO #{piece(dest, "G")}"] ++ move_lines(tmp, piece(dest, "P"), pay, st.schema)
    )
  end

  defp comp_word(k, op, [a, b], dest, st) when op in [:add, :sub, :mul] do
    {ta, st} = alloc(word_lay(k), st)
    st = comp!(a, ta, st)
    {tb, st} = alloc(word_lay(k), st)
    st = comp!(b, tb, st)
    emit(st, arith_lines(op, k, ta, tb, dest))
  end

  defp comp_word(k, op, [a, b], dest, st) when op in [:cadd, :csub, :cmul, :div, :rem] do
    {ta, st} = alloc(word_lay(k), st)
    st = comp!(a, ta, st)
    {tb, st} = alloc(word_lay(k), st)
    st = comp!(b, tb, st)
    emit(st, checked_lines(op, k, ta, tb, dest))
  end

  defp comp_word(k, op, [a, b], dest, st) when op in [:eq, :lt, :le] do
    {ta, st} = alloc(word_lay(k), st)
    st = comp!(a, ta, st)
    {tb, st} = alloc(word_lay(k), st)
    st = comp!(b, tb, st)
    rel = %{eq: "=", lt: "<", le: "<="}[op]

    emit(st, ["IF #{ta} #{rel} #{tb}", "MOVE 1 TO #{dest}", "ELSE", "MOVE 0 TO #{dest}", "END-IF"])
  end

  defp comp_word(k, op, [a, b], dest, st) when op in [:and, :or, :xor] do
    {ta, st} = alloc(word_lay(k), st)
    st = comp!(a, ta, st)
    {tb, st} = alloc(word_lay(k), st)
    st = comp!(b, tb, st)
    bit_lines(op, k, ta, tb, dest, st)
  end

  defp comp_word(k, :not, [a], dest, st) do
    {ta, st} = alloc(word_lay(k), st)
    st = comp!(a, ta, st)
    emit(st, not_lines(k, ta, dest))
  end

  defp comp_word(k, op, [a, n], dest, st) when op in [:shl, :shr] do
    {ta, st} = alloc(word_lay(k), st)
    st = comp!(a, ta, st)
    {tn, st} = alloc(:nat, st)
    st = comp!(n, tn, st)
    emit(st, shift_lines(op, k, ta, tn, dest))
  end

  defp comp_word(k, {:of, k}, [a], dest, st) do
    {ta, st} = alloc(:nat, st)
    st = comp!(a, ta, st)
    emit(st, cast_from_unsigned(k, ta, dest))
  end

  defp comp_word(k, {:cast, k}, [a], dest, st) do
    slay = lay_of(a, st)
    {ta, st} = alloc(slay, st)
    st = comp!(a, ta, st)
    {tu, st} = alloc(:u64, st)
    st = emit(st, to_unsigned(slay, ta, tu))
    emit(st, cast_from_unsigned(k, tu, dest))
  end

  defp comp_word(k, :ton, [a], dest, st) do
    {ta, st} = alloc(word_lay(k), st)
    st = comp!(a, ta, st)
    emit(st, to_unsigned(k, ta, dest))
  end

  defp comp_word(_k, _op, _args, _dest, st), do: boom("cobol: unsupported in #{st.fun}")

  defp arith_lines(:add, _k, a, b, dest) do
    ["MOVE #{a} TO #{dest}", "ADD #{b} TO #{dest}"]
  end

  defp arith_lines(:sub, :u64, a, b, dest) do
    [
      "IF #{a} >= #{b}",
      "MOVE #{a} TO #{dest}",
      "SUBTRACT #{b} FROM #{dest}",
      "ELSE",
      "MOVE 18446744073709551615 TO #{dest}",
      "SUBTRACT #{b} FROM #{dest}",
      "ADD #{a} TO #{dest}",
      "ADD 1 TO #{dest}",
      "END-IF"
    ]
  end

  defp arith_lines(:sub, _k, a, b, dest) do
    ["MOVE #{a} TO #{dest}", "SUBTRACT #{b} FROM #{dest}"]
  end

  defp arith_lines(:mul, _k, a, b, dest) do
    ["MOVE #{a} TO #{dest}", "MULTIPLY #{b} BY #{dest}"]
  end

  defp checked_lines(:cadd, k, a, b, dest) when k != :i64 do
    pay = piece(dest, "P")

    [
      "MOVE #{a} TO #{pay}",
      "ADD #{b} TO #{pay}",
      "IF #{pay} < #{a}",
      "MOVE 0 TO #{piece(dest, "G")}",
      "ELSE",
      "MOVE 1 TO #{piece(dest, "G")}",
      "END-IF"
    ]
  end

  defp checked_lines(op, k, a, b, dest) when op in [:cadd, :csub, :cmul] do
    pay = piece(dest, "P")
    good = arith_lines(arith_op(op), k, a, b, pay)
    test = checked_test(op, k, a, b, pay)

    ["MOVE 0 TO #{piece(dest, "G")}"] ++
      test ++
      ["MOVE 1 TO #{piece(dest, "G")}"] ++
      good ++
      ["END-IF"]
  end

  defp checked_lines(op, k, a, b, dest) when op in [:div, :rem] do
    pay = piece(dest, "P")
    zero = ["IF #{b} = 0", "MOVE 0 TO #{piece(dest, "G")}", "ELSE"]

    bad_i64 =
      if k == :i64 do
        ["IF #{a} = MK-Z AND #{b} = -1", "MOVE 0 TO #{piece(dest, "G")}", "ELSE"]
      else
        []
      end

    calc =
      case op do
        :div ->
          ["DIVIDE #{a} BY #{b} GIVING #{pay}"]

        :rem ->
          quot = if k == :i64, do: "MK-S", else: "MK-U"
          ["DIVIDE #{a} BY #{b} GIVING #{quot} REMAINDER #{pay}"]
      end

    close = List.duplicate("END-IF", 1 + length(if(k == :i64, do: [1], else: [])))

    ["MOVE 0 TO #{piece(dest, "G")}"] ++
      zero ++
      bad_i64 ++
      ["MOVE 1 TO #{piece(dest, "G")}"] ++
      calc ++
      close
  end

  defp arith_op(:cadd), do: :add
  defp arith_op(:csub), do: :sub
  defp arith_op(:cmul), do: :mul

  defp checked_test(:cadd, :i64, a, b, _pay) do
    [
      "COMPUTE MK-D = #{a} + #{b}",
      "IF MK-D > #{@i64max} OR MK-D < MK-Z",
      "MOVE 0 TO MK-F",
      "ELSE",
      "MOVE 1 TO MK-F",
      "END-IF",
      "IF MK-F = 1"
    ]
  end

  defp checked_test(:csub, :i64, a, b, _pay) do
    [
      "COMPUTE MK-D = #{a} - #{b}",
      "IF MK-D > #{@i64max} OR MK-D < MK-Z",
      "MOVE 0 TO MK-F",
      "ELSE",
      "MOVE 1 TO MK-F",
      "END-IF",
      "IF MK-F = 1"
    ]
  end

  defp checked_test(:cmul, :i64, a, b, _pay) do
    [
      "COMPUTE MK-D = #{a} * #{b}",
      "IF MK-D > #{@i64max} OR MK-D < MK-Z",
      "MOVE 0 TO MK-F",
      "ELSE",
      "MOVE 1 TO MK-F",
      "END-IF",
      "IF MK-F = 1"
    ]
  end

  defp checked_test(:csub, _k, a, b, _pay) do
    [
      "IF #{b} > #{a}",
      "MOVE 0 TO MK-F",
      "ELSE",
      "MOVE 1 TO MK-F",
      "END-IF",
      "IF MK-F = 1"
    ]
  end

  defp checked_test(:cmul, k, a, b, _pay) do
    max_u = max_unsigned_lit(k)

    [
      "IF #{a} = 0",
      "MOVE 1 TO MK-F",
      "ELSE",
      "DIVIDE #{max_u} BY #{a} GIVING MK-U",
      "IF #{b} > MK-U",
      "MOVE 0 TO MK-F",
      "ELSE",
      "MOVE 1 TO MK-F",
      "END-IF",
      "END-IF",
      "IF MK-F = 1"
    ]
  end

  defp not_lines(:i64, src, dest) do
    ["MOVE -1 TO #{dest}", "SUBTRACT #{src} FROM #{dest}"]
  end

  defp not_lines(:u8, src, dest) do
    ["MOVE 255 TO #{dest}", "SUBTRACT #{src} FROM #{dest}"]
  end

  defp not_lines(:u32, src, dest) do
    ["MOVE 4294967295 TO #{dest}", "SUBTRACT #{src} FROM #{dest}"]
  end

  defp not_lines(:u64, src, dest) do
    ["MOVE 18446744073709551615 TO #{dest}", "SUBTRACT #{src} FROM #{dest}"]
  end

  defp bit_lines(op, k, a, b, dest, st) do
    code = %{and: 1, or: 2, xor: 3}[op]
    width = bits(k)
    st = %{st | need_bit: true}

    prep =
      to_unsigned(if(k == :i64, do: :i64, else: :u64), a, "MK-U") ++
        to_unsigned(if(k == :i64, do: :i64, else: :u64), b, "MK-V")

    call = [
      "MOVE #{code} TO MK-Q",
      "MOVE #{width} TO MK-W",
      "CALL \"MURO-BITOP\" USING BY REFERENCE MK-Q MK-W MK-U MK-V MK-T"
    ]

    done =
      if k == :i64 do
        from_unsigned("MK-T", dest)
      else
        ["MOVE MK-T TO #{dest}"]
      end

    emit(st, prep ++ call ++ done)
  end

  defp shift_lines(:shl, k, src, amt, dest) do
    width = bits(k)

    [
      "IF #{amt} >= #{width}",
      "MOVE 0 TO #{dest}",
      "ELSE",
      "MOVE #{src} TO #{dest}",
      "PERFORM #{amt} TIMES",
      "ADD #{dest} TO #{dest}",
      "END-PERFORM",
      "END-IF"
    ]
  end

  defp shift_lines(:shr, :i64, src, amt, dest) do
    [
      "IF #{amt} >= 64",
      "IF #{src} < 0",
      "MOVE -1 TO #{dest}",
      "ELSE",
      "MOVE 0 TO #{dest}",
      "END-IF",
      "ELSE",
      "MOVE #{src} TO #{dest}",
      "PERFORM #{amt} TIMES",
      "IF #{dest} < 0",
      "COMPUTE MK-D = #{dest} - 1",
      "COMPUTE #{dest} = FUNCTION INTEGER-PART(MK-D / 2)",
      "ELSE",
      "COMPUTE #{dest} = FUNCTION INTEGER-PART(#{dest} / 2)",
      "END-IF",
      "END-PERFORM",
      "END-IF"
    ]
  end

  defp shift_lines(:shr, k, src, amt, dest) do
    width = bits(k)

    [
      "IF #{amt} >= #{width}",
      "MOVE 0 TO #{dest}",
      "ELSE",
      "MOVE #{src} TO #{dest}",
      "PERFORM #{amt} TIMES",
      "DIVIDE #{dest} BY 2 GIVING #{dest}",
      "END-PERFORM",
      "END-IF"
    ]
  end

  defp cast_from_unsigned(:i64, src, dest), do: from_unsigned(src, dest)

  defp cast_from_unsigned(_k, src, dest) do
    ["MOVE #{src} TO #{dest}"]
  end

  defp to_unsigned(:i64, src, dest) do
    [
      "IF #{src} < 0",
      "COMPUTE MK-D = #{src} + MK-HALF",
      "COMPUTE #{dest} = MK-D + MK-HALF",
      "ELSE",
      "MOVE #{src} TO #{dest}",
      "END-IF"
    ]
  end

  defp to_unsigned(_k, src, dest), do: ["MOVE #{src} TO #{dest}"]

  defp from_unsigned(src, dest) do
    [
      "IF #{src} >= MK-HALF",
      "COMPUTE MK-D = #{src} - MK-HALF",
      "COMPUTE MK-D = MK-D - MK-HALF",
      "MOVE MK-D TO #{dest}",
      "ELSE",
      "MOVE #{src} TO #{dest}",
      "END-IF"
    ]
  end

  defp max_unsigned_lit(:u8), do: "255"
  defp max_unsigned_lit(:u32), do: "4294967295"
  defp max_unsigned_lit(:u64), do: "18446744073709551615"

  defp bits(:u8), do: 8
  defp bits(:u32), do: 32
  defp bits(:u64), do: 64
  defp bits(:i64), do: 64

  defp i64_from_residue(dest, n) when n < @half, do: ["MOVE #{n} TO #{dest}"]
  defp i64_from_residue(dest, n), do: ["MOVE -#{@u64 - n} TO #{dest}"]

  defp u64_lines(dest, n), do: ["MOVE #{n} TO #{dest}"]

  # -- bytes and strings ---------------------------------------------------

  defp blob_lines(dest, bin, cps) do
    len = byte_size(bin)
    base = ["MOVE #{len} TO #{piece(dest, "L")}"]
    base = if cps == nil, do: base, else: base ++ ["MOVE #{cps} TO #{piece(dest, "C")}"]

    chunks =
      bin
      |> :binary.bin_to_list()
      |> Enum.chunk_every(32)
      |> Enum.with_index()
      |> Enum.map(fn {chunk, i} ->
        pos = i * 32 + 1

        hex =
          Enum.map_join(chunk, fn b ->
            b |> Integer.to_string(16) |> String.pad_leading(2, "0")
          end)

        "MOVE X\"#{hex}\" TO #{piece(dest, "B")}(#{pos}:#{length(chunk)})"
      end)

    base ++ chunks
  end

  defp bin_cat(a, b, dest, st, kind) do
    {ta, st} = alloc(kind, st)
    st = comp!(a, ta, st)
    {tb, st} = alloc(kind, st)
    st = comp!(b, tb, st)
    al = piece(ta, "L")
    bl = piece(tb, "L")
    ab = piece(ta, "B")
    bb = piece(tb, "B")
    dl = piece(dest, "L")
    db = piece(dest, "B")

    lines = [
      "MOVE #{al} TO MK-I",
      "ADD #{bl} TO MK-I",
      "IF MK-I > #{@cap}",
      "PERFORM MURO-TRAP",
      "END-IF",
      "MOVE MK-I TO #{dl}",
      "IF #{al} > 0",
      "MOVE #{ab}(1:#{al}) TO #{db}(1:#{al})",
      "END-IF",
      "IF #{bl} > 0",
      "MOVE #{al} TO MK-J",
      "ADD 1 TO MK-J",
      "MOVE #{bb}(1:#{bl}) TO #{db}(MK-J:#{bl})",
      "END-IF"
    ]

    lines =
      if kind == :string do
        lines ++
          [
            "MOVE #{piece(ta, "C")} TO #{piece(dest, "C")}",
            "ADD #{piece(tb, "C")} TO #{piece(dest, "C")}"
          ]
      else
        lines
      end

    emit(st, lines)
  end

  defp bin_eq(a, b, dest, st, kind) do
    {ta, st} = alloc(kind, st)
    st = comp!(a, ta, st)
    {tb, st} = alloc(kind, st)
    st = comp!(b, tb, st)
    al = piece(ta, "L")
    bl = piece(tb, "L")
    ab = piece(ta, "B")
    bb = piece(tb, "B")

    lines = [
      "IF #{al} = #{bl}",
      "IF #{al} = 0",
      "MOVE 1 TO #{dest}",
      "ELSE",
      "IF #{ab}(1:#{al}) = #{bb}(1:#{bl})",
      "MOVE 1 TO #{dest}",
      "ELSE",
      "MOVE 0 TO #{dest}",
      "END-IF",
      "END-IF",
      "ELSE",
      "MOVE 0 TO #{dest}",
      "END-IF"
    ]

    emit(st, lines)
  end

  defp sub_lines(src, off, len, dest) do
    sl = piece(src, "L")
    sb = piece(src, "B")
    dl = piece(dest, "L")
    db = piece(dest, "B")

    [
      "IF #{off} > #{sl}",
      "MOVE 0 TO #{dl}",
      "ELSE",
      "MOVE #{sl} TO MK-I",
      "SUBTRACT #{off} FROM MK-I",
      "IF #{len} > MK-I",
      "MOVE 0 TO #{dl}",
      "ELSE",
      "MOVE #{len} TO #{dl}",
      "IF #{len} > 0",
      "MOVE #{off} TO MK-J",
      "ADD 1 TO MK-J",
      "MOVE #{sb}(MK-J:#{len}) TO #{db}(1:#{len})",
      "END-IF",
      "END-IF",
      "END-IF"
    ]
  end

  defp get_lines(src, i, dest) do
    [
      "IF #{i} < #{piece(src, "L")}",
      "MOVE #{i} TO MK-J",
      "ADD 1 TO MK-J",
      "MOVE #{piece(src, "B")}(MK-J:1) TO MK-X",
      "MOVE 1 TO #{piece(dest, "G")}",
      "MOVE MK-N TO #{piece(dest, "P")}",
      "ELSE",
      "MOVE 0 TO #{piece(dest, "G")}",
      "END-IF"
    ]
  end

  defp split_lines(s, b, dest, st, which) do
    {ss, st} = alloc(:slice, st)
    st = comp!(s, ss, st)
    {bb, st} = alloc(:u8, st)
    st = comp!(b, bb, st)
    sl = piece(ss, "L")
    sb = piece(ss, "B")
    dl = piece(dest, "L")
    db = piece(dest, "B")

    found = [
      "MOVE 0 TO MK-F",
      "MOVE 0 TO MK-J",
      "MOVE 1 TO MK-I",
      "PERFORM UNTIL MK-I > #{sl} OR MK-F = 1",
      "MOVE #{sb}(MK-I:1) TO MK-X",
      "IF MK-N = #{bb}",
      "MOVE 1 TO MK-F",
      "MOVE MK-I TO MK-J",
      "END-IF",
      "ADD 1 TO MK-I",
      "END-PERFORM"
    ]

    copy =
      case which do
        :til ->
          [
            "IF MK-F = 0",
            "MOVE #{sl} TO #{dl}",
            "IF #{sl} > 0",
            "MOVE #{sb}(1:#{sl}) TO #{db}(1:#{sl})",
            "END-IF",
            "ELSE",
            "MOVE MK-J TO MK-I",
            "SUBTRACT 1 FROM MK-I",
            "MOVE MK-I TO #{dl}",
            "IF MK-I > 0",
            "MOVE #{sb}(1:MK-I) TO #{db}(1:MK-I)",
            "END-IF",
            "END-IF"
          ]

        :aft ->
          [
            "IF MK-F = 0",
            "MOVE 0 TO #{dl}",
            "ELSE",
            "MOVE #{sl} TO MK-I",
            "SUBTRACT MK-J FROM MK-I",
            "ADD 1 TO MK-J",
            "MOVE MK-I TO #{dl}",
            "IF MK-I > 0",
            "MOVE #{sb}(MK-J:MK-I) TO #{db}(1:MK-I)",
            "END-IF",
            "END-IF"
          ]
      end

    emit(st, found ++ copy)
  end

  defp uncons_lines(src, dest) do
    sl = piece(src, "L")
    sb = piece(src, "B")
    g = piece(dest, "G")
    byte = piece(piece(dest, "P"), "A")
    rl = piece(piece(dest, "P"), "R") |> piece("L")
    rb = piece(piece(dest, "P"), "R") |> piece("B")

    [
      "IF #{sl} = 0",
      "MOVE 0 TO #{g}",
      "ELSE",
      "MOVE 1 TO #{g}",
      "MOVE #{sb}(1:1) TO MK-X",
      "MOVE MK-N TO #{byte}",
      "MOVE #{sl} TO #{rl}",
      "SUBTRACT 1 FROM #{rl}",
      "IF #{rl} > 0",
      "MOVE #{sb}(2:#{rl}) TO #{rb}(1:#{rl})",
      "END-IF",
      "END-IF"
    ]
  end

  # -- pictures ------------------------------------------------------------

  defp items(name, lay, level, schema) do
    lvl = pad_level(level)
    sub = level + 2

    case lay do
      :slice ->
        [
          "#{lvl} #{name}.",
          "#{pad_level(sub)} #{piece(name, "L")} USAGE BINARY-LONG UNSIGNED.",
          "#{pad_level(sub)} #{piece(name, "B")} PIC X(#{@cap})."
        ]

      :string ->
        [
          "#{lvl} #{name}.",
          "#{pad_level(sub)} #{piece(name, "L")} USAGE BINARY-LONG UNSIGNED.",
          "#{pad_level(sub)} #{piece(name, "C")} USAGE BINARY-LONG UNSIGNED.",
          "#{pad_level(sub)} #{piece(name, "B")} PIC X(#{@cap})."
        ]

      {:pair, a, b} ->
        ["#{lvl} #{name}."] ++
          items(piece(name, "A"), a, sub, schema) ++
          items(piece(name, "R"), b, sub, schema)

      {:opt, p} ->
        ["#{lvl} #{name}.", "#{pad_level(sub)} #{piece(name, "G")} USAGE BINARY-CHAR UNSIGNED."] ++
          items(piece(name, "P"), p, sub, schema)

      :bunc ->
        ["#{lvl} #{name}.", "#{pad_level(sub)} #{piece(name, "G")} USAGE BINARY-CHAR UNSIGNED."] ++
          items(piece(name, "P"), {:pair, :u8, :slice}, sub, schema)

      {:data, dname} ->
        spec = Map.fetch!(schema, dname)

        fields =
          spec.ctors
          |> Enum.with_index()
          |> Enum.flat_map(fn {c, ci} ->
            c.fields
            |> Enum.with_index()
            |> Enum.flat_map(fn {lay, fi} ->
              items(piece(name, "C#{ci}F#{fi}"), lay, sub, schema)
            end)
          end)

        ["#{lvl} #{name}.", "#{pad_level(sub)} #{piece(name, "G")} USAGE BINARY-SHORT UNSIGNED."] ++
          fields

      other ->
        ["#{lvl} #{name} USAGE #{usage(other)}."]
    end
  end

  defp pad_level(1), do: "01"
  defp pad_level(n) when n < 10, do: "0#{n}"
  defp pad_level(n), do: Integer.to_string(n)

  defp usage(:wbool), do: "BINARY-CHAR UNSIGNED"
  defp usage(:u8), do: "BINARY-CHAR UNSIGNED"
  defp usage(:unit), do: "BINARY-CHAR UNSIGNED"
  defp usage(:u32), do: "BINARY-LONG UNSIGNED"
  defp usage(:nat), do: "BINARY-DOUBLE UNSIGNED"
  defp usage(:u64), do: "BINARY-DOUBLE UNSIGNED"
  defp usage(:i64), do: "BINARY-DOUBLE SIGNED"
  defp usage(other), do: boom("cobol: unsupported layout #{inspect(other)}")

  defp index_places(name, lay, schema, places) do
    places = Map.put(places, name, lay)

    case lay do
      {:pair, a, b} ->
        places
        |> then(&index_places(piece(name, "A"), a, schema, &1))
        |> then(&index_places(piece(name, "R"), b, schema, &1))

      {:opt, p} ->
        index_places(piece(name, "P"), p, schema, places)

      :bunc ->
        index_places(piece(name, "P"), {:pair, :u8, :slice}, schema, places)

      {:data, dname} ->
        spec = Map.fetch!(schema, dname)

        Enum.reduce(Enum.with_index(spec.ctors), places, fn {c, ci}, acc ->
          Enum.reduce(Enum.with_index(c.fields), acc, fn {fl, fi}, acc ->
            index_places(piece(name, "C#{ci}F#{fi}"), fl, schema, acc)
          end)
        end)

      _ ->
        places
    end
  end

  defp move_lines(src, dst, lay, schema) do
    case lay do
      :slice ->
        [
          "MOVE #{piece(src, "L")} TO #{piece(dst, "L")}",
          "IF #{piece(src, "L")} > 0",
          "MOVE #{piece(src, "B")}(1:#{piece(src, "L")}) TO #{piece(dst, "B")}(1:#{piece(src, "L")})",
          "END-IF"
        ]

      :string ->
        [
          "MOVE #{piece(src, "L")} TO #{piece(dst, "L")}",
          "MOVE #{piece(src, "C")} TO #{piece(dst, "C")}",
          "IF #{piece(src, "L")} > 0",
          "MOVE #{piece(src, "B")}(1:#{piece(src, "L")}) TO #{piece(dst, "B")}(1:#{piece(src, "L")})",
          "END-IF"
        ]

      {:pair, a, b} ->
        move_lines(piece(src, "A"), piece(dst, "A"), a, schema) ++
          move_lines(piece(src, "R"), piece(dst, "R"), b, schema)

      {:opt, p} ->
        ["MOVE #{piece(src, "G")} TO #{piece(dst, "G")}", "IF #{piece(src, "G")} = 1"] ++
          move_lines(piece(src, "P"), piece(dst, "P"), p, schema) ++
          ["END-IF"]

      :bunc ->
        ["MOVE #{piece(src, "G")} TO #{piece(dst, "G")}", "IF #{piece(src, "G")} = 1"] ++
          move_lines(piece(src, "P"), piece(dst, "P"), {:pair, :u8, :slice}, schema) ++
          ["END-IF"]

      {:data, dname} ->
        spec = Map.fetch!(schema, dname)

        whens =
          spec.ctors
          |> Enum.with_index()
          |> Enum.flat_map(fn {c, ci} ->
            lines =
              c.fields
              |> Enum.with_index()
              |> Enum.flat_map(fn {fl, fi} ->
                move_lines(piece(src, "C#{ci}F#{fi}"), piece(dst, "C#{ci}F#{fi}"), fl, schema)
              end)

            if lines == [], do: [], else: ["WHEN #{ci}"] ++ lines
          end)

        if whens == [] do
          ["MOVE #{piece(src, "G")} TO #{piece(dst, "G")}"]
        else
          ["MOVE #{piece(src, "G")} TO #{piece(dst, "G")}", "EVALUATE #{piece(src, "G")}"] ++
            whens ++ ["END-EVALUATE"]
        end

      _ ->
        ["MOVE #{src} TO #{dst}"]
    end
  end

  defp alloc(lay, st) do
    n = st.tmp + 1
    name = "T#{n}"
    if byte_size(name) > 30, do: boom("cobol: name too long")
    places = index_places(name, lay, st.schema, st.places)
    st = %{st | tmp: n, locals: [{name, lay} | st.locals], places: places}
    {name, st}
  end

  defp piece(parent, suf) do
    name = parent <> "-" <> suf
    if byte_size(name) > 30, do: boom("cobol: name too long")
    name
  end

  defp emit(st, lines), do: %{st | lines: Enum.reverse(lines) ++ st.lines}

  defp lay_of({:var, name}, st), do: Map.fetch!(st.lays, name)
  defp lay_of({:call, name, _}, st), do: Map.fetch!(st.known, name).ret
  defp lay_of({:let, _n, :erased, _g, _v, body}, st), do: lay_of(body, st)
  defp lay_of({:let, n, lay, _g, _v, body}, st), do: lay_of(body, put_lay(st, n, lay))

  defp lay_of({:letp, a, b, scrut, body}, st) do
    {la, lb} = pair_halves(lay_of(scrut, st))
    lay_of(body, st |> put_lay(a, la) |> put_lay(b, lb))
  end

  defp lay_of(:abort, _st), do: :abort
  defp lay_of({:match, _scrut, []}, _st), do: :abort

  defp lay_of({:match, {:wrd, _k, :none, []}, arms}, st) do
    lay_of(arm_body(arm!(arms, "wnone")), st)
  end

  defp lay_of({:match, scrut, arms}, st) do
    arms
    |> Enum.map(fn {:arm, ctor, binders, body} ->
      binds = binder_lays(scrut, ctor, binders, st)
      st2 = Enum.reduce(binds, st, fn {n, lay}, s -> put_lay(s, n, lay) end)
      lay_of(body, st2)
    end)
    |> Enum.reduce(&merge_lay/2)
  end

  defp lay_of({:pair, a, b}, st), do: {:pair, lay_of(a, st), lay_of(b, st)}
  defp lay_of({:con, data, _, _}, _st), do: {:data, data}
  defp lay_of(:ze, _st), do: :nat
  defp lay_of({:nat, _}, _st), do: :nat
  defp lay_of({:su, _}, _st), do: :nat
  defp lay_of(:tt, _st), do: :unit
  defp lay_of({:byt, _}, _st), do: :slice
  defp lay_of({:str, _}, _st), do: :string
  defp lay_of({:bcat, _, _}, _st), do: :slice
  defp lay_of({:scat, _, _}, _st), do: :string
  defp lay_of({:blen, _}, _st), do: :u64
  defp lay_of({:slen, _}, _st), do: :nat
  defp lay_of({:beq, _, _}, _st), do: :wbool
  defp lay_of({:seq, _, _}, _st), do: :wbool
  defp lay_of({:bsub, _, _, _}, _st), do: :slice
  defp lay_of({:bget, _, _}, _st), do: {:opt, :u8}
  defp lay_of({:btil, _, _}, _st), do: :slice
  defp lay_of({:baft, _, _}, _st), do: :slice
  defp lay_of({:bunc, _}, _st), do: :bunc
  defp lay_of({:sbytes, _}, _st), do: :slice

  defp lay_of({:wrd, k, op, args}, st) do
    cond do
      op in [:eq, :lt, :le] -> :wbool
      op in [:cadd, :csub, :cmul, :div, :rem] -> {:opt, word_lay(k)}
      op == :ton -> :nat
      op == :some -> {:opt, lay_of(hd(args), st)}
      op == :none -> {:opt, :opaque}
      op == true or op == false -> :wbool
      true -> word_lay(k)
    end
  end

  defp lay_of(_tm, st), do: boom("cobol: unsupported in #{st.fun}")

  defp merge_lay(:abort, b), do: b
  defp merge_lay(a, :abort), do: a
  defp merge_lay(:opaque, b), do: b
  defp merge_lay(a, :opaque), do: a
  defp merge_lay({:opt, :opaque}, {:opt, b}), do: {:opt, b}
  defp merge_lay({:opt, a}, {:opt, :opaque}), do: {:opt, a}
  defp merge_lay({:opt, a}, {:opt, b}), do: {:opt, merge_lay(a, b)}

  defp merge_lay({:pair, a1, b1}, {:pair, a2, b2}),
    do: {:pair, merge_lay(a1, a2), merge_lay(b1, b2)}

  defp merge_lay(a, _b), do: a

  defp put_lay(st, name, lay), do: %{st | lays: Map.put(st.lays, name, lay)}

  defp binder_lays(scrut, ctor, binders, st) do
    lays =
      case {lay_of(scrut, st), ctor} do
        {:nat, "suc"} -> [:nat]
        {:nat, "zero"} -> []
        {:wbool, _} -> []
        {{:opt, p}, "wsome"} -> [p]
        {{:opt, _}, "wnone"} -> []
        {:bunc, "just"} -> [{:pair, :u8, :slice}]
        {:bunc, "nothing"} -> []
        {{:data, name}, ctor} -> elem(ctor(st.schema, name, ctor), 1).fields
        _ -> boom("cobol: unsupported in #{st.fun}")
      end

    if length(lays) != length(binders), do: boom("cobol: unsupported in #{st.fun}")
    Enum.zip(binders, lays)
  end

  # -- names ---------------------------------------------------------------

  defp assign(names, used) do
    {rev, _} =
      Enum.reduce(names, {[], used}, fn name, {acc, used} ->
        id = claim(sanitize(name), used)
        {[id | acc], MapSet.put(used, id)}
      end)

    Enum.reverse(rev)
  end

  defp sanitize(name) do
    name
    |> String.upcase()
    |> String.replace(~r/[^A-Z0-9]/, "-")
    |> String.replace(~r/-+/, "-")
    |> String.trim("-")
    |> force_letter()
  end

  defp force_letter(""), do: "M"
  defp force_letter(<<c, _::binary>> = s) when c in ?0..?9, do: force_letter("M-" <> s)
  defp force_letter(s), do: s

  defp claim(base, used) do
    Enum.find_value(Stream.iterate(0, &(&1 + 1)), fn n ->
      cand = candidate(base, n)
      if usable?(cand, used), do: cand
    end)
  end

  defp candidate(base, 0), do: clip(base, 30)

  defp candidate(base, n) do
    reserved = reserved?(clip(base, 30))

    suf =
      cond do
        reserved and n == 1 -> "-K"
        reserved and n < 40 -> "-K#{n}"
        reserved -> "-#{n}"
        true -> "-#{n + 1}"
      end

    root = clip(base, 30 - byte_size(suf))
    clip(root <> suf, 30)
  end

  defp clip(_s, n) when n < 1, do: "M"

  defp clip(s, n) do
    s = s |> String.slice(0, n) |> String.trim_trailing("-")
    s = if s == "", do: "M", else: s
    if String.match?(s, ~r/^[0-9]/), do: clip("M-" <> s, n), else: s
  end

  defp usable?(cand, used) do
    byte_size(cand) <= 30 and String.match?(cand, ~r/^[A-Z][A-Z0-9-]*$/) and
      not String.ends_with?(cand, "-") and not reserved?(cand) and not MapSet.member?(used, cand)
  end

  defp reserved?(word), do: MapSet.member?(CobolWords.words(), word)

  defp boom(msg), do: throw({:cobol, msg})

  defp bitop_program do
    """
    IDENTIFICATION DIVISION.
    PROGRAM-ID. MURO-BITOP.
    DATA DIVISION.
    WORKING-STORAGE SECTION.
    01 IX USAGE BINARY-CHAR UNSIGNED.
    01 POW USAGE BINARY-DOUBLE UNSIGNED.
    01 BA USAGE BINARY-CHAR UNSIGNED.
    01 BB USAGE BINARY-CHAR UNSIGNED.
    01 BITV USAGE BINARY-CHAR UNSIGNED.
    01 CA USAGE BINARY-DOUBLE UNSIGNED.
    01 CB USAGE BINARY-DOUBLE UNSIGNED.
    LINKAGE SECTION.
    01 L-OP USAGE BINARY-CHAR UNSIGNED.
    01 L-WD USAGE BINARY-CHAR UNSIGNED.
    01 L-A USAGE BINARY-DOUBLE UNSIGNED.
    01 L-B USAGE BINARY-DOUBLE UNSIGNED.
    01 L-R USAGE BINARY-DOUBLE UNSIGNED.
    PROCEDURE DIVISION USING BY REFERENCE L-OP L-WD L-A L-B L-R.
    MURO-ENTRY.
        MOVE 0 TO L-R
        MOVE 1 TO POW
        MOVE L-A TO CA
        MOVE L-B TO CB
        PERFORM VARYING IX FROM 1 BY 1 UNTIL IX > L-WD
            DIVIDE CA BY 2 GIVING CA REMAINDER BA
            DIVIDE CB BY 2 GIVING CB REMAINDER BB
            IF L-OP = 1
                IF BA = 1 AND BB = 1
                    MOVE 1 TO BITV
                ELSE
                    MOVE 0 TO BITV
                END-IF
            END-IF
            IF L-OP = 2
                IF BA = 1 OR BB = 1
                    MOVE 1 TO BITV
                ELSE
                    MOVE 0 TO BITV
                END-IF
            END-IF
            IF L-OP = 3
                IF BA = BB
                    MOVE 0 TO BITV
                ELSE
                    MOVE 1 TO BITV
                END-IF
            END-IF
            IF BITV = 1
                ADD POW TO L-R
            END-IF
            IF IX < L-WD
                ADD POW TO POW
            END-IF
        END-PERFORM
        GOBACK.
    END PROGRAM MURO-BITOP.
    """
  end
end
