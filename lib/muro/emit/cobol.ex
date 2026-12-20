defmodule Muro.Emit.Cobol do
  @moduledoc """
  GnuCOBOL image of a book.

  One free-format file. Each run is a recursive subprogram. `Nat`,
  `U8`, `U32`, `U64`, `I64`, and `WBool` are native binary fields.
  A slice or a string is a length plus a fixed `PIC X` buffer.
  Spec and evidence are omitted. A session, a choreography, a keyed
  family, a temporal formula, a stream, a lambda, a fold, an F32
  operator, or a recursive data type is refused.

  `Nat` in this image is a 64-bit word. A closed numeral above
  2^64-1 is refused. The slice buffer holds #{4096} octets.
  """

  alias Muro.Emit.CobolWords

  @cap 4096
  @u64 18_446_744_073_709_551_616
  @half 9_223_372_036_854_775_808
  @i64max 9_223_372_036_854_775_807
  @u32 4_294_967_296
  @reserved_ids ["MURO-BITOP", "MURO-TRAP"]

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

          {texts, need} =
            Enum.reduce(funs, {[], false}, fn fun, {acc, need} ->
              {text, need2} = emit_fun(fun, known, schema, id_of)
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

  defp emit_fun(fun, known, schema, _id_of) do
    if Map.get(fun, :fold) == true or term_has?(fun.body, :bfold) do
      boom("cobol: fold in #{fun.name}")
    end

    refuse_term(fun.body, fun.name)
    Enum.each(fun.params, fn p -> demand_lay(Muro.IR.param_lay(p), schema, fun.name) end)
    demand_lay(fun.ret, schema, fun.name)

    id = Map.fetch!(known, fun.name).id
    params = Enum.with_index(fun.params, 1)

    env =
      Map.new(params, fn {p, i} -> {Muro.IR.param_name(p), "P#{i}"} end)

    lays =
      Map.new(params, fn {p, i} -> {"P#{i}", Muro.IR.param_lay(p)} end)
      |> Map.put("RET", fun.ret)

    places = index_places("RET", fun.ret, schema, lays)

    places =
      Enum.reduce(params, places, fn {p, i}, acc ->
        index_places("P#{i}", Muro.IR.param_lay(p), schema, acc)
      end)

    st = %{
      env: env,
      lays: Map.new(fun.params, fn p -> {Muro.IR.param_name(p), Muro.IR.param_lay(p)} end),
      places: places,
      locals: [],
      lines: [],
      tmp: 0,
      fun: fun.name,
      schema: schema,
      known: known,
      need_bit: false,
      cap: @cap
    }

    st = comp!(fun.body, "RET", st)
    {program_text(id, params, fun.ret, st), st.need_bit}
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

  defp program_text(id, params, ret, st) do
    args = Enum.map(params, fn {_p, i} -> "P#{i}" end) ++ ["RET"]

    local_items =
      scratch_items() ++
        Enum.flat_map(Enum.reverse(st.locals), fn {n, lay} -> items(n, lay, 1, st.schema) end)

    link_items =
      Enum.flat_map(params, fn {p, i} -> items("P#{i}", Muro.IR.param_lay(p), 1, st.schema) end) ++
        items("RET", ret, 1, st.schema)

    init = [
      "COMPUTE MK-HALF = 9223372036854775807 + 1",
      "COMPUTE MK-Z = 0 - 9223372036854775807",
      "COMPUTE MK-Z = MK-Z - 1"
    ]

    body = init ++ Enum.reverse(st.lines) ++ ["GOBACK."]

    [
      "IDENTIFICATION DIVISION.",
      "PROGRAM-ID. #{id} IS RECURSIVE.",
      "DATA DIVISION.",
      "LOCAL-STORAGE SECTION.",
      Enum.map_join(local_items, "\n", & &1),
      "LINKAGE SECTION.",
      Enum.map_join(link_items, "\n", & &1),
      "PROCEDURE DIVISION USING BY REFERENCE #{Enum.join(args, " ")}.",
      "MURO-ENTRY.",
      Enum.map_join(body, "\n", &("    " <> &1)),
      "MURO-TRAP.",
      "    DISPLAY \"cobol: slice capacity\" UPON SYSERR",
      "    STOP RUN RETURNING 1.",
      "END PROGRAM #{id}.",
      ""
    ]
    |> Enum.reject(&(&1 == ""))
    |> Enum.join("\n")
    |> Kernel.<>("\n")
  end

  defp scratch_items do
    [
      "01 MK-CELL.",
      "   03 MK-N USAGE BINARY-CHAR UNSIGNED.",
      "   03 MK-X REDEFINES MK-N PIC X.",
      "01 MK-U USAGE BINARY-DOUBLE UNSIGNED.",
      "01 MK-V USAGE BINARY-DOUBLE UNSIGNED.",
      "01 MK-T USAGE BINARY-DOUBLE UNSIGNED.",
      "01 MK-HALF USAGE BINARY-DOUBLE UNSIGNED.",
      "01 MK-A1 USAGE BINARY-DOUBLE UNSIGNED.",
      "01 MK-A2 USAGE BINARY-DOUBLE UNSIGNED.",
      "01 MK-B1 USAGE BINARY-DOUBLE UNSIGNED.",
      "01 MK-B2 USAGE BINARY-DOUBLE UNSIGNED.",
      "01 MK-LO USAGE BINARY-DOUBLE UNSIGNED.",
      "01 MK-CL USAGE BINARY-DOUBLE UNSIGNED.",
      "01 MK-CR PIC S9(22).",
      "01 MK-I USAGE BINARY-LONG UNSIGNED.",
      "01 MK-J USAGE BINARY-LONG UNSIGNED.",
      "01 MK-D PIC S9(38).",
      "01 MK-Q USAGE BINARY-CHAR UNSIGNED.",
      "01 MK-W USAGE BINARY-CHAR UNSIGNED.",
      "01 MK-F USAGE BINARY-CHAR UNSIGNED.",
      "01 MK-Z USAGE BINARY-DOUBLE SIGNED."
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
    st = comp!(val, tmp, st)
    outer = st
    st = %{st | env: Map.put(st.env, name, tmp), lays: Map.put(st.lays, name, lay)}
    st = comp!(body, dest, st)
    {:ok, %{st | env: outer.env, lays: outer.lays}}
  end

  defp comp({:letp, a, b, scrut, body}, dest, st) do
    lay = lay_of(scrut, st)
    {la, lb} = pair_halves(lay)
    {tmp, st} = alloc(lay, st)
    st = comp!(scrut, tmp, st)
    outer = st

    st = %{
      st
      | env: st.env |> Map.put(a, piece(tmp, "A")) |> Map.put(b, piece(tmp, "R")),
        lays: st.lays |> Map.put(a, la) |> Map.put(b, lb)
    }

    st = comp!(body, dest, st)
    {:ok, %{st | env: outer.env, lays: outer.lays}}
  end

  defp comp({:match, scrut, arms}, dest, st) do
    lay = lay_of(scrut, st)
    {tmp, st} = alloc(lay, st)
    st = comp!(scrut, tmp, st)
    {:ok, match_on(lay, tmp, arms, dest, st)}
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

    {tmps, st} =
      Enum.zip(args, lays)
      |> Enum.reduce({[], st}, fn {arg, lay}, {acc, st} ->
        {tmp, st} = alloc(lay, st)
        st = comp!(arg, tmp, st)
        {[tmp | acc], st}
      end)

    tmps = Enum.reverse(tmps)
    {ret, st} = alloc(fun.ret, st)

    using = Enum.join(tmps ++ [ret], " ")

    st =
      emit(st, [
        "CALL \"#{fun.id}\" USING BY REFERENCE #{using}"
      ])

    {:ok, emit(st, move_lines(ret, dest, fun.ret, st.schema))}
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
    {:ok, emit(st, ["COMPUTE #{dest} = FUNCTION MOD(#{tmp} + 1, #{@u64})"])}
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
          "COMPUTE #{pred} = #{tmp} - 1"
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
    sk = if slay == :i64, do: :i64, else: :u64
    {ta, st} = alloc(if(sk == :i64, do: :i64, else: :u64), st)
    st = comp!(a, ta, st)
    {tu, st} = alloc(:u64, st)
    st = emit(st, to_unsigned(sk, ta, tu))
    emit(st, cast_from_unsigned(k, tu, dest))
  end

  defp comp_word(k, :ton, [a], dest, st) do
    {ta, st} = alloc(word_lay(k), st)
    st = comp!(a, ta, st)
    emit(st, to_unsigned(k, ta, dest))
  end

  defp comp_word(_k, _op, _args, _dest, st), do: boom("cobol: unsupported in #{st.fun}")

  defp arith_lines(:add, k, a, b, dest) do
    mod = modulus_lit(k)

    case k do
      :i64 ->
        [
          "COMPUTE MK-D = #{a} + #{b}",
          "COMPUTE MK-T = FUNCTION MOD(MK-D, #{mod})"
        ] ++ from_unsigned("MK-T", dest)

      _ ->
        ["COMPUTE MK-D = #{a} + #{b}", "COMPUTE #{dest} = FUNCTION MOD(MK-D, #{mod})"]
    end
  end

  defp arith_lines(:sub, k, a, b, dest) do
    mod = modulus_lit(k)

    case k do
      :i64 ->
        [
          "COMPUTE MK-D = #{a} - #{b}",
          "COMPUTE MK-T = FUNCTION MOD(MK-D, #{mod})"
        ] ++ from_unsigned("MK-T", dest)

      _ ->
        ["COMPUTE MK-D = #{a} - #{b}", "COMPUTE #{dest} = FUNCTION MOD(MK-D, #{mod})"]
    end
  end

  defp arith_lines(:mul, :i64, a, b, dest) do
    to_unsigned(:i64, a, "MK-U") ++
      to_unsigned(:i64, b, "MK-V") ++
      mul_u64("MK-U", "MK-V", "MK-T") ++
      from_unsigned("MK-T", dest)
  end

  defp arith_lines(:mul, :u64, a, b, dest), do: mul_u64(a, b, dest)

  defp arith_lines(:mul, k, a, b, dest) do
    ["COMPUTE MK-D = #{a} * #{b}", "COMPUTE #{dest} = FUNCTION MOD(MK-D, #{modulus_lit(k)})"]
  end

  defp mul_u64(a, b, dest) do
    [
      "COMPUTE MK-A1 = FUNCTION MOD(#{a}, #{@u32})",
      "COMPUTE MK-A2 = FUNCTION INTEGER-PART(#{a} / #{@u32})",
      "COMPUTE MK-B1 = FUNCTION MOD(#{b}, #{@u32})",
      "COMPUTE MK-B2 = FUNCTION INTEGER-PART(#{b} / #{@u32})",
      "COMPUTE MK-LO = MK-A1 * MK-B1",
      "COMPUTE MK-CR = MK-A2 * MK-B1 + MK-A1 * MK-B2",
      "COMPUTE MK-CL = FUNCTION MOD(MK-CR, #{@u32})",
      "COMPUTE #{dest} = FUNCTION MOD(MK-LO + MK-CL * #{@u32}, #{@u64})"
    ]
  end

  defp checked_lines(:cadd, k, a, b, dest) when k != :i64 do
    pay = piece(dest, "P")
    mod = modulus_lit(k)

    [
      "COMPUTE MK-D = #{a} + #{b}",
      "COMPUTE MK-T = FUNCTION MOD(MK-D, #{mod})",
      "IF MK-T < #{a}",
      "MOVE 0 TO #{piece(dest, "G")}",
      "ELSE",
      "MOVE 1 TO #{piece(dest, "G")}",
      "MOVE MK-T TO #{pay}",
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
          ["COMPUTE #{pay} = FUNCTION INTEGER-PART(#{a} / #{b})"]

        :rem ->
          [
            "COMPUTE MK-D = #{a} - (#{b} * FUNCTION INTEGER-PART(#{a} / #{b}))",
            "MOVE MK-D TO #{pay}"
          ]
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
    mod = modulus_lit(k)

    [
      "IF #{a} = 0",
      "MOVE 1 TO MK-F",
      "ELSE",
      "COMPUTE MK-D = FUNCTION INTEGER-PART((#{mod} - 1) / #{a})",
      "IF #{b} > MK-D",
      "MOVE 0 TO MK-F",
      "ELSE",
      "MOVE 1 TO MK-F",
      "END-IF",
      "END-IF",
      "IF MK-F = 1"
    ]
  end

  defp not_lines(:i64, src, dest) do
    ["COMPUTE MK-D = 0 - 1 - #{src}", "MOVE MK-D TO #{dest}"]
  end

  defp not_lines(k, src, dest) do
    [
      "COMPUTE MK-D = #{modulus_lit(k)} - 1 - #{src}",
      "COMPUTE #{dest} = FUNCTION MOD(MK-D, #{modulus_lit(k)})"
    ]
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
    mod = modulus_lit(if(k == :i64, do: :u64, else: k))

    into =
      if k == :i64 do
        to_unsigned(:i64, src, "MK-T")
      else
        ["MOVE #{src} TO MK-T"]
      end

    loop = [
      "IF #{amt} >= #{width}",
      "MOVE 0 TO MK-T",
      "ELSE",
      "PERFORM #{amt} TIMES",
      "COMPUTE MK-T = FUNCTION MOD(MK-T * 2, #{mod})",
      "END-PERFORM",
      "END-IF"
    ]

    out = if k == :i64, do: from_unsigned("MK-T", dest), else: ["MOVE MK-T TO #{dest}"]
    into ++ loop ++ out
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
      "COMPUTE #{dest} = FUNCTION INTEGER-PART(#{dest} / 2)",
      "END-PERFORM",
      "END-IF"
    ]
  end

  defp cast_from_unsigned(:i64, src, dest) do
    ["MOVE #{src} TO MK-T"] ++ from_unsigned("MK-T", dest)
  end

  defp cast_from_unsigned(k, src, dest) do
    ["COMPUTE #{dest} = FUNCTION MOD(#{src}, #{modulus_lit(k)})"]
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

  defp modulus_lit(:u8), do: "256"
  defp modulus_lit(:u32), do: Integer.to_string(@u32)
  defp modulus_lit(:u64), do: Integer.to_string(@u64)
  defp modulus_lit(:i64), do: Integer.to_string(@u64)
  defp modulus_lit(:nat), do: Integer.to_string(@u64)

  defp bits(:u8), do: 8
  defp bits(:u32), do: 32
  defp bits(:u64), do: 64
  defp bits(:i64), do: 64

  defp i64_from_residue(dest, n) when n < @half, do: ["MOVE #{n} TO #{dest}"]

  defp i64_from_residue(dest, n) do
    mag = @u64 - n

    if mag == @half do
      ["COMPUTE #{dest} = 0 - 9223372036854775807", "COMPUTE #{dest} = #{dest} - 1"]
    else
      ["COMPUTE #{dest} = 0 - #{mag}"]
    end
  end

  defp u64_lines(dest, n) when n <= @i64max, do: ["MOVE #{n} TO #{dest}"]

  defp u64_lines(dest, n) do
    rest = n - @half
    ["COMPUTE #{dest} = MK-HALF + #{rest}"]
  end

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
      "COMPUTE MK-I = #{al} + #{bl}",
      "IF MK-I > #{@cap}",
      "PERFORM MURO-TRAP",
      "END-IF",
      "MOVE MK-I TO #{dl}",
      "IF #{al} > 0",
      "MOVE #{ab}(1:#{al}) TO #{db}(1:#{al})",
      "END-IF",
      "IF #{bl} > 0",
      "COMPUTE MK-J = #{al} + 1",
      "MOVE #{bb}(1:#{bl}) TO #{db}(MK-J:#{bl})",
      "END-IF"
    ]

    lines =
      if kind == :string do
        lines ++ ["COMPUTE #{piece(dest, "C")} = #{piece(ta, "C")} + #{piece(tb, "C")}"]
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
      "COMPUTE MK-I = #{sl} - #{off}",
      "IF #{len} > MK-I",
      "MOVE 0 TO #{dl}",
      "ELSE",
      "MOVE #{len} TO #{dl}",
      "IF #{len} > 0",
      "COMPUTE MK-J = #{off} + 1",
      "MOVE #{sb}(MK-J:#{len}) TO #{db}(1:#{len})",
      "END-IF",
      "END-IF",
      "END-IF"
    ]
  end

  defp get_lines(src, i, dest) do
    [
      "IF #{i} < #{piece(src, "L")}",
      "COMPUTE MK-J = #{i} + 1",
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
      "COMPUTE MK-I = MK-I + 1",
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
            "COMPUTE MK-I = MK-J - 1",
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
            "COMPUTE MK-I = #{sl} - MK-J",
            "COMPUTE MK-J = MK-J + 1",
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
      "COMPUTE #{rl} = #{sl} - 1",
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
        ["MOVE #{piece(src, "G")} TO #{piece(dst, "G")}"] ++
          move_lines(piece(src, "P"), piece(dst, "P"), p, schema)

      :bunc ->
        ["MOVE #{piece(src, "G")} TO #{piece(dst, "G")}"] ++
          move_lines(piece(src, "P"), piece(dst, "P"), {:pair, :u8, :slice}, schema)

      {:data, dname} ->
        spec = Map.fetch!(schema, dname)

        fields =
          spec.ctors
          |> Enum.with_index()
          |> Enum.flat_map(fn {c, ci} ->
            c.fields
            |> Enum.with_index()
            |> Enum.flat_map(fn {fl, fi} ->
              move_lines(piece(src, "C#{ci}F#{fi}"), piece(dst, "C#{ci}F#{fi}"), fl, schema)
            end)
          end)

        ["MOVE #{piece(src, "G")} TO #{piece(dst, "G")}"] ++ fields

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

  defp lay_of({:match, scrut, [{:arm, ctor, binders, body} | _]}, st) do
    binds = binder_lays(scrut, ctor, binders, st)
    st2 = Enum.reduce(binds, st, fn {n, lay}, s -> put_lay(s, n, lay) end)
    lay_of(body, st2)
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
      op == :none -> {:opt, :u8}
      op == true or op == false -> :wbool
      true -> word_lay(k)
    end
  end

  defp lay_of(_tm, st), do: boom("cobol: unsupported in #{st.fun}")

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
    PROGRAM-ID. MURO-BITOP IS RECURSIVE.
    DATA DIVISION.
    LOCAL-STORAGE SECTION.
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
            COMPUTE BA = FUNCTION MOD(CA, 2)
            COMPUTE BB = FUNCTION MOD(CB, 2)
            COMPUTE CA = FUNCTION INTEGER-PART(CA / 2)
            COMPUTE CB = FUNCTION INTEGER-PART(CB / 2)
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
                COMPUTE L-R = L-R + POW
            END-IF
            IF IX < L-WD
                COMPUTE POW = POW * 2
            END-IF
        END-PERFORM
        GOBACK.
    END PROGRAM MURO-BITOP.
    """
  end
end
