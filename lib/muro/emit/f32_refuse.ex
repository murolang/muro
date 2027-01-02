defmodule Muro.Emit.F32Refuse do
  @moduledoc """
  Refuse or omit an F32 operator outside the WGSL element fragment.

  The scan reads the source book, before elaboration. A lambda passed
  to `gmap` is `c:lambda` once closures are off, and the operator
  inside that lambda would not be named.

  A run is carried when its own file also declares a session,
  choreography, family, data type, or repr. The file is that
  declaration's `:file`. `nil` is not a file, and it does not match
  another `nil`. An imported declaration carries only its own file.

  `rattle`, `zig`, `js`, `go`, `lean`, `haskell`, `v`, and `cobol` call
  `prepare/2` to refuse a run that is not carried (outside supported
  `gfold2` runs). The message is `line/2`. A carried run is dropped and
  `banner/2` keeps the same text as a comment. `elixir` calls `prepare/2`
  to omit non-`gfold2` operator runs in that comment even when not carried.

  `c`, `rust`, and Cortex-M4F/M7 `asm` now emit scalar `F32` runs directly
  without calling `prepare/2` (non-FPU Cortex-M0 and Cortex-M4 targets
  refuse `F32` in `Muro.Emit.AsmProto` and `Muro.Emit.AsmSel`, and
  `Muro.emit_c/2` builds C plus exported `Nat` NIFs via
  `Muro.Emit.C.prepare/3`). `:c`, `:rust`, `:asm`, and `:nif` remain
  accepted kinds in `prepare/2`, `line/2`, and `banner/2` for direct
  callers and shared refusal formatting.

  A kept run that calls a dropped operator run is refused with `line/2`
  when the backend would emit that caller. The definition slot is the
  caller. For direct `:asm` calls on an operator-only book, no callers are
  emitted so the book stays the comment.

  `:nif` uses the C line. `prepare/2` of `:nif` remains available so a
  direct call refuses uncarried operator runs rather than omitting them.
  """

  alias Muro.Ast

  @kinds [:c, :rust, :rattle, :zig, :js, :go, :lean, :haskell, :v, :cobol, :elixir, :asm, :nif]

  @carried [:session, :choreography, :family, :data, :repr]

  @doc """
  `{:error, message}` names the operator when `kind` refuses the book.
  `{:ok, book, notes}` is the book with those runs removed. `notes` is
  `{name, operator}` in book order. An empty `notes` is the original book.

  A kept run that would be emitted and calls a dropped operator run is
  `{:error, message}` with that caller in the definition slot.
  """
  def prepare(book, kind) when is_list(book) and kind in @kinds do
    exempt =
      if Muro.Emit.Gfold2.supported?(kind) do
        Muro.Emit.Gfold2.exempt_names(book)
      else
        MapSet.new()
      end

    {kept, notes} = split(book, exempt)
    carried = carry_notes?(book, notes)
    caller = if notes == [], do: nil, else: caller_note(book, notes, exempt)

    cond do
      notes == [] ->
        {:ok, book, []}

      # Assembly emits the kept runs once one operator run is carried,
      # so a kept caller is refused there as in Elixir. When no operator
      # run is carried, the assembly file is the comment and stays it.
      (kind == :elixir or carried or (kind == :asm and any_carried?(book))) and
          caller != nil ->
        {:error, line(kind, caller)}

      kind in [:elixir, :asm] ->
        {:ok, kept, notes}

      not carried ->
        {:error, line(kind, first_uncarried(book, notes))}

      true ->
        {:ok, kept, notes}
    end
  end

  @doc """
  `{name, operator}` when this run mentions an F32 operator, else nil.

  A mention of the type `F32` with no operator is nil, so a run that
  only passes an opaque `F32` keeps the refusal it already had.
  """
  def note(%{mode: :run, name: name} = d) when is_binary(name) do
    case op_in(Map.get(d, :body)) || op_in(Map.get(d, :type)) do
      nil -> nil
      op -> {name, op}
    end
  end

  def note(_), do: nil

  @doc """
  Drop an imported run that mentions the type `F32`.

  Haskell lowers one module, and one run it cannot lower refuses the
  module. `ggatherf` is that run in a book that imports `std:gpu`.
  The entry file keeps its own runs. A parameter of type `F32` there
  is still `c:machine` when elaborate is asked to refuse it.
  """
  def drop_imported_types(book) when is_list(book) do
    entry = Enum.find_value(book, &Map.get(&1, :file))

    Enum.reject(book, fn d ->
      file = Map.get(d, :file)

      is_binary(file) and file != entry and Map.get(d, :mode) == :run and
        mentions_f32_type?(d)
    end)
  end

  @doc "The first F32 operator in `term`, or nil."
  def operator(term), do: op_in(term)

  @doc "The operator as a refusal token. A literal is `f32`."
  def op_name({:flit, n}) when is_integer(n), do: "f32"
  def op_name(op) when is_atom(op) and op not in [nil, true, false], do: Atom.to_string(op)
  def op_name(op) when is_binary(op), do: op

  @doc """
  True when every operator run is carried by its own file.

  A book with no operator run is false. A missing `:file` is not
  carried. An empty set of files is not a wildcard.
  """
  def carry?(book) when is_list(book) do
    notes = Enum.flat_map(book, fn d -> if(n = note(d), do: [n], else: []) end)
    notes != [] and Enum.all?(notes, &carried_note?(book, &1))
  end

  @doc """
  True when at least one operator run is carried by its own file.

  `carry?/1` needs every operator run carried. A book can carry one
  operator run and import another that is not carried.
  """
  def any_carried?(book) when is_list(book) do
    Enum.any?(book, fn d -> note(d) != nil and carried_def?(d, book) end)
  end

  @doc """
  The refusal line for `kind` and one `{name, operator}` note.

  The shape is `<prefix>machine in <def> (<op>)`. `<def>` is the run.
  `<op>` is the operator. A literal is `f32`. The prefix is `c:` for
  C, Rust, Zig, JavaScript, Elixir, and the NIF, `go: `, `lean: `,
  `v: `, `haskell: `, `asm: `, `cobol: `, or `mbi:`.
  """
  def line(kind, {name, op}) when is_atom(kind) and is_binary(name) do
    "#{prefix(kind)}machine in #{name} (#{op_name(op)})"
  end

  @doc """
  One comment per note, and a trailing newline. Empty notes are `""`.

  The comment text is `line/2`. C wraps it in a block comment, Elixir
  in `#`, Lean and Haskell in `--`, assembly in `@`, COBOL in
  `*>`, and the others in `//`.
  """
  def banner(_kind, []), do: ""

  def banner(kind, notes) when is_list(notes) do
    Enum.map_join(notes, "\n", &comment(kind, &1)) <> "\n"
  end

  defp prefix(kind) when kind in [:c, :rust, :rattle, :zig, :js, :elixir, :nif], do: "c:"
  defp prefix(:go), do: "go: "
  defp prefix(:lean), do: "lean: "
  defp prefix(:v), do: "v: "
  defp prefix(:haskell), do: "haskell: "
  defp prefix(:asm), do: "asm: "
  defp prefix(:cobol), do: "cobol: "
  defp prefix(:mbi), do: "mbi:"

  defp comment(:c, pair), do: "/* #{line(:c, pair)} */"
  defp comment(:nif, pair), do: comment(:c, pair)

  defp comment(kind, pair) when kind in [:rust, :rattle, :zig, :js, :go, :v],
    do: "// #{line(kind, pair)}"

  defp comment(:elixir, pair), do: "# #{line(:elixir, pair)}"
  defp comment(kind, pair) when kind in [:lean, :haskell], do: "-- #{line(kind, pair)}"
  defp comment(:asm, pair), do: "@ #{line(:asm, pair)}"
  defp comment(:cobol, pair), do: "*> #{line(:cobol, pair)}"

  defp carry_notes?(book, notes) do
    notes != [] and Enum.all?(notes, &carried_note?(book, &1))
  end

  defp first_uncarried(book, notes) do
    Enum.find(notes, fn pair -> not carried_note?(book, pair) end)
  end

  defp carried_note?(book, {name, _op}) do
    carried_def?(note_def(book, name), book)
  end

  defp carried_def?(nil, _book), do: false

  defp carried_def?(d, book) do
    case Map.get(d, :file) do
      file when is_binary(file) ->
        Enum.any?(book, fn other ->
          carried_decl?(other) and Map.get(other, :file) == file
        end)

      _ ->
        false
    end
  end

  defp carried_decl?(%{kind: :data} = other), do: Muro.Emit.QuotientRaw.user_data?(other)
  defp carried_decl?(other), do: Map.get(other, :kind) in @carried

  defp note_def(book, name) do
    Enum.find(book, fn d ->
      Map.get(d, :mode) == :run and Map.get(d, :name) == name
    end)
  end

  # The first kept run, in book order, that names a dropped operator run.
  # The operator is the first such name in that run's type and body.
  # Lowered gfold2 runs inline their scalar helpers at emit time, so they
  # do not emit a call to a dropped helper.
  defp caller_note(book, notes, exempt) do
    dropped = Map.new(notes)

    Enum.find_value(book, fn d ->
      name = Map.get(d, :name)

      if Map.get(d, :mode) == :run and is_binary(name) and
           not Map.has_key?(dropped, name) and not MapSet.member?(exempt, name) do
        case Enum.find(refs(d), &Map.has_key?(dropped, &1)) do
          nil -> nil
          called -> {name, Map.fetch!(dropped, called)}
        end
      end
    end)
  end

  @doc false
  def refs(d) do
    [Map.get(d, :type), Map.get(d, :body)]
    |> Enum.flat_map(fn
      nil -> []
      term -> def_names(term)
    end)
  end

  defp def_names(term) do
    case Ast.to_db(term) do
      {:ok, db} -> collect_defs(db)
      {:error, _} -> []
    end
  end

  defp collect_defs(t), do: Enum.reverse(collect_defs(t, []))

  defp collect_defs({:def, n}, acc) when is_binary(n), do: [n | acc]

  defp collect_defs(t, acc) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.reduce(acc, &collect_defs/2)
  end

  defp collect_defs(t, acc) when is_list(t), do: Enum.reduce(t, acc, &collect_defs/2)
  defp collect_defs(_, acc), do: acc

  defp split(book, exempt) do
    {rev_kept, rev_notes} =
      Enum.reduce(book, {[], []}, fn d, {kept, notes} ->
        case note(d) do
          nil ->
            {[d | kept], notes}

          {name, _op} = hit ->
            if MapSet.member?(exempt, name) do
              {[d | kept], notes}
            else
              {kept, [hit | notes]}
            end
        end
      end)

    case rev_notes do
      [] -> {book, []}
      _ -> {Enum.reverse(rev_kept), Enum.reverse(rev_notes)}
    end
  end

  defp mentions_f32_type?(d) do
    has_f32_type?(Map.get(d, :type)) or has_f32_type?(Map.get(d, :body))
  end

  defp has_f32_type?(:f32ty), do: true
  defp has_f32_type?(t) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.any?(&has_f32_type?/1)
  defp has_f32_type?(t) when is_list(t), do: Enum.any?(t, &has_f32_type?/1)
  defp has_f32_type?(_), do: false

  defp op_in({:f32, op, _}), do: op_name(op)
  defp op_in(t) when is_tuple(t), do: t |> Tuple.to_list() |> first_op()
  defp op_in(t) when is_list(t), do: first_op(t)
  defp op_in(_), do: nil

  defp first_op(xs), do: Enum.find_value(xs, &op_in/1)
end
