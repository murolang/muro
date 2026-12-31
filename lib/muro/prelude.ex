defmodule Muro.Prelude do
  @moduledoc """
  The book `Muro.check_file/2` puts in scope behind the file.

  A name the file defines replaces the prelude definition of that name.
  A prelude definition that refers to a replaced name is dropped too, so
  `plus_suc` is not offered as a lemma about a different `plus`.

  Prelude `run` definitions are emitted only when a `run` term in the file
  calls them, and then as `defp`.
  """

  alias Muro.{Ast, Parser}

  @external_resource Path.join(__DIR__, "prelude.muro")
  @source File.read!(Path.join(__DIR__, "prelude.muro"))
  @book_key {__MODULE__, :book}
  @once_name :muro_prelude_once

  @doc "The prelude source."
  def source, do: @source

  @doc """
  The parsed prelude.

  The source is parsed once in this VM, on the first call. Later calls
  return that book. A check that reaches the prelude does not parse it
  again.
  """
  def book do
    case :persistent_term.get(@book_key, :none) do
      :none -> parse_book()
      book -> book
    end
  end

  # Tests drop the cached book so a trace of one load can see the parse.
  @doc false
  def forget_book do
    :persistent_term.erase(@book_key)

    if :ets.whereis(@once_name) != :undefined do
      :ets.delete(@once_name, :parsing)
    end

    :ok
  end

  defp parse_book do
    once_table()

    if :ets.insert_new(@once_name, {:parsing, self()}) do
      try do
        case Parser.parse(@source) do
          {:ok, book} ->
            :persistent_term.put(@book_key, book)
            book

          {:error, msg} ->
            raise "prelude: #{msg}"
        end
      after
        :ets.delete(@once_name, :parsing)
      end
    else
      wait_for_book()
    end
  end

  defp wait_for_book do
    case :persistent_term.get(@book_key, :none) do
      book when book != :none ->
        book

      :none ->
        case :ets.lookup(@once_name, :parsing) do
          [{:parsing, pid}] when pid == self() ->
            raise "prelude parse re-entered"

          [{:parsing, pid}] ->
            if Process.alive?(pid) do
              ref = Process.monitor(pid)

              receive do
                {:DOWN, ^ref, :process, ^pid, _} -> :ok
              after
                100 -> Process.demonitor(ref, [:flush])
              end
            else
              :ets.delete(@once_name, :parsing)
            end

            book()

          [] ->
            book()
        end
    end
  end

  defp once_table do
    case :ets.whereis(@once_name) do
      :undefined ->
        try do
          :ets.new(@once_name, [:set, :public, :named_table])
        rescue
          ArgumentError -> @once_name
        end

      _tid ->
        @once_name
    end
  end

  @doc "The file's book, then the prelude definitions still in scope."
  def for_check(user_book) when is_list(user_book) do
    user_book ++ visible(user_book)
  end

  @doc """
  The file's book, plus prelude `run` definitions a `run` term calls.
  Those extras are `export: false` (`defp`).
  """
  def for_emit(user_book) when is_list(user_book) do
    user_book = drop_unused_quotient_raw(user_book)
    visible = visible(user_book)
    used = used_runs(user_book, visible)

    extras =
      for d <- visible, Map.get(d, :mode) == :run and d.name in used do
        Map.put(d, :export, false)
      end

    user_book ++ extras
  end

  defp drop_unused_quotient_raw(user_book) do
    if Enum.any?(user_book, &(Map.get(&1, :quotient_raw) == true)) do
      run_mentions =
        user_book
        |> Enum.filter(&(Map.get(&1, :kind, :def) != :data and Map.get(&1, :mode) == :run))
        |> Enum.reduce(MapSet.new(), fn d, acc -> MapSet.union(acc, mentions(d)) end)

      Enum.reject(user_book, fn
        %{kind: :data, quotient_raw: true, name: name, ctors: ctors} ->
          names = [name | Enum.map(ctors, & &1.name)]
          not Enum.any?(names, &MapSet.member?(run_mentions, &1))

        _ ->
          false
      end)
    else
      user_book
    end
  end

  defp visible(user_book) do
    prelude = book()
    hidden = hidden(prelude, names(user_book))

    prelude
    |> Enum.reject(&(&1.name in hidden))
    |> Enum.map(&Map.put(&1, :prelude, true))
  end

  defp names(book) do
    MapSet.new(for %{name: name} = d <- book, Map.get(d, :kind) != :doc, do: name)
  end

  # User names, plus any prelude definition that refers to one of them.
  defp hidden(prelude, user_names) do
    refs = Map.new(prelude, fn d -> {d.name, def_refs(d)} end)
    grow(user_names, refs)
  end

  defp grow(hidden, refs) do
    more =
      for {name, rs} <- refs,
          name not in hidden,
          Enum.any?(rs, &(&1 in hidden)),
          do: name

    case more do
      [] -> hidden
      _ -> grow(MapSet.union(hidden, MapSet.new(more)), refs)
    end
  end

  defp used_runs(user_book, visible) do
    runs = Map.new(for d <- visible, Map.get(d, :mode) == :run, do: {d.name, d})
    run_names = MapSet.new(Map.keys(runs))

    seeds =
      user_book
      |> Enum.filter(&(Map.get(&1, :kind, :def) != :data and Map.get(&1, :mode) == :run))
      |> Enum.reduce(MapSet.new(), fn d, acc -> MapSet.union(acc, mentions(d)) end)
      |> MapSet.intersection(run_names)

    close_runs(seeds, runs, run_names)
  end

  defp close_runs(names, runs, run_names) do
    more =
      Enum.reduce(names, names, fn n, acc ->
        MapSet.union(acc, MapSet.intersection(mentions(runs[n]), run_names))
      end)

    if MapSet.equal?(more, names), do: names, else: close_runs(more, runs, run_names)
  end

  # Definition names a def refers to, not counting itself.
  defp def_refs(d), do: MapSet.delete(mentions(d), d.name)

  defp mentions(%{type: ty, body: body}) do
    {:ok, ty1} = Ast.to_db(ty)
    {:ok, body1} = Ast.to_db(body)
    MapSet.union(collect(ty1), collect(body1))
  end

  defp mentions(_), do: MapSet.new()

  defp collect({:def, n}, acc), do: MapSet.put(acc, n)

  defp collect(t, acc) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.reduce(acc, &collect/2)
  end

  defp collect(t, acc) when is_list(t), do: Enum.reduce(t, acc, &collect/2)
  defp collect(_, acc), do: acc

  defp collect(t), do: collect(t, MapSet.new())
end
