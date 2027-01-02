defmodule Muro.Doc do
  @moduledoc false

  # A `doc name "…"` clause is outline text. The cached book keeps it so
  # an importer can see a doc written in another file. `Muro.Load.open/2`
  # drops every clause on the book it returns, and `Muro.Ast.book_to_db/2`
  # drops any that are still there, so the kernel and every code backend
  # see the book without them. Constructor docs and family `once` docs
  # are keys on those declarations, not clauses, and stay.

  @doc "Drop top-level doc clauses. Constructor and family docs stay."
  def strip(book) when is_list(book) do
    Enum.reject(book, &(Map.get(&1, :kind) == :doc))
  end

  @doc """
  One failure item per refused clause, in book order.

  A name is in scope when the book has a declaration of that name other
  than a doc, an import, a param, a move, a repr, or a contract. A
  prelude definition counts. A constructor does not: it is not its own
  declaration. The first clause of a name is kept. Each later clause,
  in this book or in an import, reports both that clause and the first.
  """
  def failures(book) when is_list(book) do
    book
    |> failures_at()
    |> Enum.map(&elem(&1, 1))
  end

  @doc """
  One {position, item} pair for each refused clause, position being the
  clause's index in the book. Sorted by position.
  """
  def failures_at(book) when is_list(book) do
    defined = defined(book)
    internals = Muro.Ast.internal_files(book)

    inline_docs =
      for {%{quotient_ctor: true, name: name, doc: text} = d, at} <- Enum.with_index(book),
          is_binary(text),
          into: %{},
          do: {name, {at, d, false}}

    {_, items} =
      book
      |> Enum.with_index()
      |> Enum.reduce({inline_docs, []}, fn
        {%{kind: :doc, name: name} = d, at}, {seen, acc} ->
          hidden = Muro.Ast.hidden_internal_names(internals, Map.get(d, :file))

          case Muro.Ast.Visibility.check_decl(d, hidden) do
            {:error, bad} ->
              {seen,
               acc ++ [{at, item(d, "#{bad} is internal to the file that declares its quotient")}]}

            :ok ->
              cond do
                not MapSet.member?(defined, name) ->
                  {seen, acc ++ [{at, item(d, "doc #{name}: not a definition in scope")}]}

                Map.has_key?(seen, name) ->
                  {first_at, first, reported?} = Map.fetch!(seen, name)

                  acc =
                    if reported? do
                      acc ++ [{at, item(d, dup(name))}]
                    else
                      acc ++ [{first_at, item(first, dup(name))}, {at, item(d, dup(name))}]
                    end

                  {Map.put(seen, name, {first_at, first, true}), acc}

                true ->
                  {Map.put(seen, name, {at, d, false}), acc}
              end
          end

        _, acc ->
          acc
      end)

    Enum.sort_by(items, &elem(&1, 0))
  end

  @doc """
  Docs written in the entry file.

  `local` maps a name declared in that file to the first clause's text.
  `imported` is one `%{"name", "book", "text"}` per clause whose name is
  declared in another file or in the prelude, in book order. A name with
  no declaration is absent: the failure is the checker's, not an entry.
  A later clause for a name already listed does not replace the first.
  """
  def partition(decls, entry) when is_list(decls) do
    entry_names = entry_defined(decls, entry)
    scoped = Muro.Prelude.for_check(decls)
    internals = Muro.Ast.internal_files(decls)

    {local, imported, _} =
      Enum.reduce(decls, {%{}, [], MapSet.new()}, fn
        %{kind: :doc, name: name, text: text} = d, {local, imported, seen} ->
          hidden = Muro.Ast.hidden_internal_names(internals, Map.get(d, :file))

          if not entry_clause?(d, entry) or MapSet.member?(seen, name) or
               MapSet.member?(hidden, name) do
            {local, imported, seen}
          else
            seen = MapSet.put(seen, name)

            if MapSet.member?(entry_names, name) do
              {Map.put(local, name, text), imported, seen}
            else
              case book_of(name, scoped) do
                nil -> {local, imported, seen}
                book -> {local, imported ++ [doc_row(name, book, text)], seen}
              end
            end
          end

        _, acc ->
          acc
      end)

    {local, imported}
  end

  @doc """
  The equation a `refl` proof of `{f args ≡ c : T}` states, or nil.

  `f` is a defined run function applied to one or more closed literals, and
  `c` is a closed literal. A literal is a natural, `true`, `false`,
  `tt`, `suc` of a literal, or a data constructor applied to literals.
  Anything else is nil. The shape is the term as written.
  """
  def equation(decl, decls) when is_map(decl) and is_list(decls) do
    with :rfl <- Map.get(decl, :body),
         {:idt, _ty, left, right} <- Map.get(decl, :type),
         {{:var, name}, [_ | _] = args} <- spine(left),
         true <- function?(name, Muro.Prelude.for_check(decls)) do
      ctors = constructors(decls)

      with {:ok, encoded} <- encode_all(args, ctors),
           {:ok, is} <- encode_lit(right, ctors) do
        %{"fn" => name, "args" => encoded, "is" => is}
      else
        _ -> nil
      end
    else
      _ -> nil
    end
  end

  def equation(_, _), do: nil

  @doc "True when the type has at least one arrow and ends at `Empty`."
  def refuted?({:pi, _, _, _, cod}), do: cod == :empty or refuted?(cod)
  def refuted?(_), do: false

  defp item(d, text) do
    %{name: d.name, kind: :doc, message: loc(d) <> text}
  end

  defp dup(name), do: "doc #{name}: this name already has a doc"

  defp loc(d), do: Muro.Print.loc_prefix(Map.get(d, :loc))

  defp doc_row(name, book, text) do
    %{"name" => name, "book" => book, "text" => text}
  end

  defp defined(book) do
    for d <- book, definition?(d), into: MapSet.new(), do: d.name
  end

  defp entry_defined(decls, entry) do
    for d <- decls, definition?(d), entry_clause?(d, entry), into: MapSet.new(), do: d.name
  end

  # A doc clause names a definition. It does not declare one, and neither
  # does an import, a param, a move, a repr, or a contract.
  defp definition?(d) do
    is_binary(Map.get(d, :name)) and
      not Map.get(d, :quotient_internal, false) and
      Map.get(d, :kind) not in [:doc, :import, :param, :move, :repr, :contract]
  end

  defp entry_clause?(d, nil), do: Map.get(d, :file) == nil and not prelude?(d)

  defp entry_clause?(d, entry) do
    not prelude?(d) and Map.get(d, :file) in [nil, entry]
  end

  defp prelude?(d), do: Map.get(d, :prelude, false)

  defp book_of(name, decls) do
    case Enum.find(decls, &(definition?(&1) and &1.name == name)) do
      nil -> nil
      d -> if prelude?(d), do: "prelude", else: file_book(Map.get(d, :file))
    end
  end

  defp file_book("std:" <> _ = id), do: id
  defp file_book("core-erlang:" <> _ = id), do: id
  defp file_book(path) when is_binary(path), do: relative(path)
  defp file_book(_), do: nil

  defp relative(path) do
    case Path.relative_to_cwd(path) do
      ^path -> path
      rel -> rel
    end
  end

  defp function?(name, decls) do
    case Enum.find(decls, &(definition?(&1) and &1.name == name)) do
      nil -> false
      d -> term_function?(d)
    end
  end

  # An ordinary def. A data type, an axiom, and a session hide a prelude
  # function of the same name and are not themselves called in an equation.
  defp term_function?(d) do
    Map.get(d, :kind) == nil and Map.get(d, :mode) == :run and
      Map.has_key?(d, :body)
  end

  defp constructors(decls) do
    for book <- [decls, Muro.Prelude.book()],
        %{kind: :data, ctors: ctors} <- book,
        %{name: name} <- ctors,
        into: MapSet.new(),
        do: name
  end

  defp spine({:app, fun, arg}) do
    {head, args} = spine(fun)
    {head, args ++ [arg]}
  end

  defp spine(other), do: {other, []}

  defp encode_all(args, ctors) do
    Enum.reduce_while(args, {:ok, []}, fn arg, {:ok, acc} ->
      case encode_lit(arg, ctors) do
        {:ok, enc} -> {:cont, {:ok, acc ++ [enc]}}
        :error -> {:halt, :error}
      end
    end)
  end

  defp encode_lit(:ze, _), do: {:ok, 0}
  defp encode_lit({:nat, n}, _) when is_integer(n) and n >= 0, do: {:ok, n}
  defp encode_lit({:var, "true"}, _), do: {:ok, true}
  defp encode_lit({:var, "false"}, _), do: {:ok, false}
  defp encode_lit(:one, _), do: {:ok, %{"con" => "tt", "args" => []}}

  defp encode_lit({:su, t}, ctors) do
    case encode_lit(t, ctors) do
      {:ok, enc} -> {:ok, %{"con" => "suc", "args" => [enc]}}
      :error -> :error
    end
  end

  defp encode_lit({:var, name}, ctors) do
    if MapSet.member?(ctors, name), do: {:ok, %{"con" => name, "args" => []}}, else: :error
  end

  defp encode_lit({:app, _, _} = term, ctors) do
    case spine(term) do
      {{:var, name}, [_ | _] = args} ->
        if MapSet.member?(ctors, name) do
          case encode_all(args, ctors) do
            {:ok, encoded} -> {:ok, %{"con" => name, "args" => encoded}}
            :error -> :error
          end
        else
          :error
        end

      _ ->
        :error
    end
  end

  defp encode_lit(_, _), do: :error
end
