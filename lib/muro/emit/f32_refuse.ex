defmodule Muro.Emit.F32Refuse do
  @moduledoc """
  Refuse an F32 operator outside the WGSL element fragment.

  The scan reads the source book, before elaboration. A lambda passed
  to `gmap` is `c:lambda` once closures are off, and the operator
  inside that lambda would not be named. A book with no session,
  choreography, family, data, or repr in the same file as the operator
  is an error that names the operator. A declaration of one of those
  in that file drops the run and keeps a comment. Data brought in by
  an import is not that declaration. Assembly never refuses the book.
  """

  @kinds [:c, :rust, :zig, :js, :go, :lean, :haskell, :v, :elixir, :asm, :nif]

  @carried [:session, :choreography, :family, :data, :repr]

  @doc """
  `{:error, message}` names the first operator when `kind` refuses the
  book. `{:ok, book, notes}` is the book with those runs removed.
  `notes` is `{name, operator}` in book order. Assembly always returns
  the ok form. An empty `notes` is the original book.
  """
  def prepare(book, kind) when is_list(book) and kind in @kinds do
    {kept, notes} = split(book)

    cond do
      notes == [] -> {:ok, book, []}
      kind == :asm -> {:ok, kept, notes}
      not carry?(book) -> {:error, line(kind, hd(notes))}
      true -> {:ok, kept, notes}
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
  True when `book` declares a session, choreography, family, data
  type, or repr in the same file as an operator note.

  A missing `:file` counts as the same file. An imported declaration
  carries another file and does not keep the book.
  """
  def carry?(book) when is_list(book) do
    files =
      book
      |> Enum.filter(fn d -> note(d) != nil end)
      |> Enum.map(&Map.get(&1, :file))
      |> Enum.reject(&is_nil/1)
      |> MapSet.new()

    Enum.any?(book, fn d ->
      Map.get(d, :kind) in @carried and same_file?(Map.get(d, :file), files)
    end)
  end

  @doc "The error string for `kind` and one `{name, operator}` note."
  def line(kind, {_name, op}) when kind in [:c, :rust, :zig, :nif, :elixir], do: "c:machine #{op}"
  def line(:js, {name, op}), do: "c:machine in #{name} (#{op})"
  def line(:go, {_name, op}), do: "go: machine in #{op}"
  def line(:lean, {_name, op}), do: "lean: machine in #{op}"
  def line(:v, {_name, op}), do: "v: machine in #{op}"
  def line(:haskell, {name, op}), do: "haskell: f32 #{op} in #{name}"
  def line(:asm, {name, op}), do: op_name_line(name, op)

  @doc """
  One comment per note, and a trailing newline. Empty notes are `""`.
  """
  def banner(_kind, []), do: ""

  def banner(kind, notes) when is_list(notes) do
    Enum.map_join(notes, "\n", &comment(kind, &1)) <> "\n"
  end

  defp op_name_line(name, op), do: "@ run #{name} is not emitted: #{op}"

  defp comment(:c, {name, op}), do: "/* c:machine #{op} in #{name} */"
  defp comment(:nif, pair), do: comment(:c, pair)
  defp comment(kind, {name, op}) when kind in [:rust, :zig], do: "// c:machine #{op} in #{name}"
  defp comment(:js, {name, op}), do: "// c:machine in #{name} (#{op})"
  defp comment(:go, {_name, op}), do: "// go: machine in #{op}"
  defp comment(:lean, {_name, op}), do: "-- lean: machine in #{op}"
  defp comment(:haskell, {name, op}), do: "-- f32 #{op} in #{name}"
  defp comment(:v, {_name, op}), do: "// v: machine in #{op}"
  defp comment(:elixir, {name, op}), do: "# c:machine #{op} in #{name}"
  defp comment(:asm, {name, op}), do: op_name_line(name, op)

  defp same_file?(nil, _files), do: true

  defp same_file?(file, files) do
    MapSet.size(files) == 0 or MapSet.member?(files, file)
  end

  defp split(book) do
    {rev_kept, rev_notes} =
      Enum.reduce(book, {[], []}, fn d, {kept, notes} ->
        case note(d) do
          nil -> {[d | kept], notes}
          hit -> {kept, [hit | notes]}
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
