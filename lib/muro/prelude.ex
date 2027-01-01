defmodule Muro.Prelude do
  @moduledoc """
  The book `Muro.check_file/2` puts in scope behind the file.

  A name the file defines replaces the prelude definition of that name.
  A prelude definition that refers to a replaced name is dropped too, so
  `plus_suc` is not offered as a lemma about a different `plus`.

  Prelude `run` definitions are emitted only when a `run` term in the file
  calls them, and then as `defp`.
  """

  alias Muro.{Ast, Grade, Parser}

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
      param_qtys = build_param_qtys(user_book)

      data_by_name =
        Map.new(for %{kind: :data, name: n} = d <- user_book, do: {n, d})

      ctor_to_data =
        Map.new(
          for %{kind: :data, name: n, ctors: cs} <- user_book,
              %{name: cn} <- cs,
              do: {cn, n}
        )

      live_seeds =
        Enum.reduce(user_book, MapSet.new(), fn d, acc ->
          cond do
            Map.get(d, :kind, :def) != :data and Map.get(d, :mode) == :run ->
              acc
              |> live_type_mentions(Map.get(d, :type), MapSet.new())
              |> live_body_mentions(Map.get(d, :body), param_qtys, MapSet.new())

            Map.get(d, :kind) in [:session, :talk, :choreography, :endpoint, :repr] ->
              MapSet.union(acc, collect_named_vars(d, MapSet.new()))

            true ->
              acc
          end
        end)

      needed_data =
        live_seeds
        |> to_data_names(data_by_name, ctor_to_data)
        |> close_data_deps(data_by_name, ctor_to_data)

      Enum.reject(user_book, fn
        %{kind: :data, quotient_raw: true, name: name} ->
          not MapSet.member?(needed_data, name)

        _ ->
          false
      end)
    else
      user_book
    end
  end

  defp build_param_qtys(book) do
    Enum.reduce(book, %{}, fn
      %{kind: :data, ctors: cs}, acc ->
        Enum.reduce(cs, acc, fn %{name: cn, type: ty}, inner ->
          Map.put(inner, cn, peel_pi_qtys(ty))
        end)

      %{name: name, mode: :run, type: ty} = d, acc ->
        if Map.get(d, :kind) == nil, do: Map.put(acc, name, peel_pi_qtys(ty)), else: acc

      _, acc ->
        acc
    end)
  end

  defp peel_pi_qtys({:pi, q, _a, _x, b}), do: [Grade.kernel_qty(q) | peel_pi_qtys(b)]
  defp peel_pi_qtys(_), do: []

  defp to_data_names(names, data_by_name, ctor_to_data) do
    Enum.reduce(names, MapSet.new(), fn n, acc ->
      acc = if Map.has_key?(data_by_name, n), do: MapSet.put(acc, n), else: acc

      case Map.fetch(ctor_to_data, n) do
        {:ok, dn} -> MapSet.put(acc, dn)
        :error -> acc
      end
    end)
  end

  defp close_data_deps(needed, data_by_name, ctor_to_data) do
    more =
      Enum.reduce(needed, needed, fn dn, acc ->
        case Map.fetch(data_by_name, dn) do
          {:ok, d} ->
            {param_bound, refs} =
              Enum.reduce(Map.get(d, :params, []), {MapSet.new(), MapSet.new()}, fn {q, x, a},
                                                                                    {bnd, rfs} ->
                rfs =
                  if Grade.kernel_qty(q) == :erased,
                    do: rfs,
                    else: live_type_mentions(rfs, a, bnd)

                {MapSet.put(bnd, x), rfs}
              end)

            refs =
              Enum.reduce(Map.get(d, :ctors, []), refs, fn %{type: cty}, rfs ->
                live_type_mentions(rfs, cty, param_bound)
              end)

            MapSet.union(acc, to_data_names(refs, data_by_name, ctor_to_data))

          :error ->
            acc
        end
      end)

    if MapSet.equal?(more, needed),
      do: needed,
      else: close_data_deps(more, data_by_name, ctor_to_data)
  end

  defp live_type_mentions(acc, {:var, x}, bound) do
    if MapSet.member?(bound, x), do: acc, else: MapSet.put(acc, x)
  end

  defp live_type_mentions(acc, {:def, x}, _bound), do: MapSet.put(acc, x)

  defp live_type_mentions(acc, {tag, q, a, x, b}, bound) when tag in [:pi, :lam] do
    acc = if Grade.kernel_qty(q) == :erased, do: acc, else: live_type_mentions(acc, a, bound)
    live_type_mentions(acc, b, MapSet.put(bound, x))
  end

  defp live_type_mentions(acc, {tag, _, _, _, _}, _bound) when tag in [:pathp], do: acc
  defp live_type_mentions(acc, {tag, _, _, _}, _bound) when tag in [:idt], do: acc
  defp live_type_mentions(acc, {tag, _, _}, _bound) when tag in [:quot], do: acc
  defp live_type_mentions(acc, {tag, _}, _bound) when tag in [:trunc], do: acc

  defp live_type_mentions(acc, t, bound) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.reduce(acc, &live_type_mentions(&2, &1, bound))
  end

  defp live_type_mentions(acc, t, bound) when is_list(t) do
    Enum.reduce(t, acc, &live_type_mentions(&2, &1, bound))
  end

  defp live_type_mentions(acc, _, _bound), do: acc

  defp live_body_mentions(acc, {:var, x}, _pq, bound) do
    if MapSet.member?(bound, x), do: acc, else: MapSet.put(acc, x)
  end

  defp live_body_mentions(acc, {:def, x}, _pq, _bound), do: MapSet.put(acc, x)

  defp live_body_mentions(acc, {:lam, q, a, x, body}, pq, bound) do
    acc = if Grade.kernel_qty(q) == :erased, do: acc, else: live_type_mentions(acc, a, bound)
    live_body_mentions(acc, body, pq, MapSet.put(bound, x))
  end

  defp live_body_mentions(acc, {:pi, _, _, _, _} = ty, _pq, bound) do
    live_type_mentions(acc, ty, bound)
  end

  defp live_body_mentions(acc, {:app, _, _} = term, pq, bound) do
    {head, args} = peel_app_spine(term, [])

    case head do
      {:var, name} ->
        if not MapSet.member?(bound, name) and Map.has_key?(pq, name) do
          qtys = Map.fetch!(pq, name)
          acc = MapSet.put(acc, name)
          walk_live_args(acc, args, qtys, pq, bound)
        else
          acc = live_body_mentions(acc, head, pq, bound)
          Enum.reduce(args, acc, &live_body_mentions(&2, &1, pq, bound))
        end

      {:lam, _, _, _, _} ->
        {lam_qtys, acc} = collect_lam_head(head, acc, pq, bound)
        walk_live_args(acc, args, lam_qtys, pq, bound)

      _ ->
        acc = live_body_mentions(acc, head, pq, bound)
        Enum.reduce(args, acc, &live_body_mentions(&2, &1, pq, bound))
    end
  end

  defp live_body_mentions(acc, {:ann, e, ty}, pq, bound) do
    acc
    |> live_body_mentions(e, pq, bound)
    |> live_type_mentions(ty, bound)
  end

  defp live_body_mentions(acc, {tag, e, x, p, bs}, pq, bound)
       when tag in [:mdata, :mwbool, :mopt] do
    acc =
      acc
      |> live_body_mentions(e, pq, bound)
      |> live_type_mentions(p, MapSet.put(bound, x))

    Enum.reduce(bs, acc, fn
      {_cn, vars, body}, a when is_list(vars) ->
        live_body_mentions(a, body, pq, MapSet.union(bound, MapSet.new(vars)))

      {_cn, _ar, body}, a ->
        live_body_mentions(a, body, pq, bound)
    end)
  end

  defp live_body_mentions(acc, {:mnat, e, x, p, z, y, s}, pq, bound) do
    acc
    |> live_body_mentions(e, pq, bound)
    |> live_type_mentions(p, MapSet.put(bound, x))
    |> live_body_mentions(z, pq, bound)
    |> live_body_mentions(s, pq, MapSet.put(bound, y))
  end

  defp live_body_mentions(acc, {:matom, e, x, p, bs}, pq, bound) do
    acc =
      acc
      |> live_body_mentions(e, pq, bound)
      |> live_type_mentions(p, MapSet.put(bound, x))

    Enum.reduce(bs, acc, fn {_an, body}, a -> live_body_mentions(a, body, pq, bound) end)
  end

  defp live_body_mentions(acc, {:munit, e, x, p, u}, pq, bound) do
    acc
    |> live_body_mentions(e, pq, bound)
    |> live_type_mentions(p, MapSet.put(bound, x))
    |> live_body_mentions(u, pq, bound)
  end

  defp live_body_mentions(acc, {:memp, e, x, p}, pq, bound) do
    acc
    |> live_body_mentions(e, pq, bound)
    |> live_type_mentions(p, MapSet.put(bound, x))
  end

  defp live_body_mentions(acc, {:letp, e, a, b, body}, pq, bound) do
    acc
    |> live_body_mentions(e, pq, bound)
    |> live_body_mentions(body, pq, MapSet.union(bound, MapSet.new([a, b])))
  end

  defp live_body_mentions(acc, {:rwt, _eq, _x, _p, body}, pq, bound) do
    live_body_mentions(acc, body, pq, bound)
  end

  defp live_body_mentions(acc, {tag, _, _}, _pq, _bound)
       when tag in [:plam, :pdiscr, :quot],
       do: acc

  defp live_body_mentions(acc, {tag, _}, _pq, _bound)
       when tag in [:qcls, :tinc, :trunc],
       do: acc

  defp live_body_mentions(acc, t, _pq, _bound)
       when is_tuple(t) and elem(t, 0) in [:pathp, :idt, :qeq, :qsquash, :qind, :tsquash, :trec],
       do: acc

  defp live_body_mentions(acc, t, pq, bound) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.reduce(acc, &live_body_mentions(&2, &1, pq, bound))
  end

  defp live_body_mentions(acc, t, pq, bound) when is_list(t) do
    Enum.reduce(t, acc, &live_body_mentions(&2, &1, pq, bound))
  end

  defp live_body_mentions(acc, _, _pq, _bound), do: acc

  defp peel_app_spine({:app, f, a}, acc), do: peel_app_spine(f, [a | acc])
  defp peel_app_spine(head, acc), do: {head, acc}

  defp collect_lam_head({:lam, q, a, x, body}, acc, pq, bound) do
    kq = Grade.kernel_qty(q)
    acc = if kq == :erased, do: acc, else: live_type_mentions(acc, a, bound)
    {rest_qtys, acc} = collect_lam_head(body, acc, pq, MapSet.put(bound, x))
    {[kq | rest_qtys], acc}
  end

  defp collect_lam_head(body, acc, pq, bound) do
    {[], live_body_mentions(acc, body, pq, bound)}
  end

  defp walk_live_args(acc, args, qtys, pq, bound) do
    args
    |> Enum.with_index()
    |> Enum.reduce(acc, fn {arg, idx}, a ->
      if Enum.at(qtys, idx) == :erased do
        a
      else
        live_body_mentions(a, arg, pq, bound)
      end
    end)
  end

  defp collect_named_vars({:var, x}, acc), do: MapSet.put(acc, x)
  defp collect_named_vars({:def, x}, acc), do: MapSet.put(acc, x)

  defp collect_named_vars(t, acc) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.reduce(acc, &collect_named_vars/2)
  end

  defp collect_named_vars(t, acc) when is_list(t) do
    Enum.reduce(t, acc, &collect_named_vars/2)
  end

  defp collect_named_vars(t, acc) when is_map(t) do
    Enum.reduce(Map.values(t), acc, &collect_named_vars/2)
  end

  defp collect_named_vars(_, acc), do: acc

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
