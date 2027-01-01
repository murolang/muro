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
      live = live_emit_mentions(user_book)

      Enum.reject(user_book, fn
        %{kind: :data, quotient_raw: true, name: name, ctors: ctors} ->
          names = [name | Enum.map(ctors, & &1.name)]
          not Enum.any?(names, &MapSet.member?(live, &1))

        _ ->
          false
      end)
    else
      user_book
    end
  end

  # Collect top-level names reachable from runtime-visible positions in
  # `user_book`, ignoring erased Pi/lambda domains, erased call arguments,
  # erased data constructor fields, match motives, rewrites, annotations,
  # and proof-only formers.
  defp live_emit_mentions(user_book) do
    all_decls = user_book ++ book()
    def_qtys = collect_def_qtys(all_decls)
    ctor_fields = collect_ctor_fields(all_decls)

    spec_bodies =
      for d <- user_book,
          Map.get(d, :kind, :def) == :def and Map.get(d, :mode) == :spec,
          into: %{} do
        {d.name, d.body}
      end

    raw_by_name =
      Enum.reduce(user_book, %{}, fn
        %{kind: :data, quotient_raw: true, name: name, ctors: ctors} = d, acc ->
          Enum.reduce([name | Enum.map(ctors, & &1.name)], acc, &Map.put(&2, &1, d))

        _, acc ->
          acc
      end)

    seed =
      Enum.reduce(user_book, MapSet.new(), fn d, acc ->
        case Map.get(d, :kind, :def) do
          :def ->
            if Map.get(d, :mode) == :run do
              acc = live_type_mentions(d.type, MapSet.new(), def_qtys, acc)
              live_body_mentions(d.body, %{}, def_qtys, ctor_fields, acc)
            else
              acc
            end

          :data ->
            if Map.get(d, :quotient_raw) == true do
              acc
            else
              data_live_mentions(d, def_qtys, acc)
            end

          k when k in [:repr, :session, :choreography, :talk, :family, :endpoint] ->
            collect_protocol_mentions(d, acc)

          _ ->
            acc
        end
      end)

    close_live_mentions(seed, MapSet.new(), spec_bodies, raw_by_name, def_qtys)
  end

  defp close_live_mentions(live, visited, spec_bodies, raw_by_name, def_qtys) do
    frontier = MapSet.difference(live, visited)

    if MapSet.size(frontier) == 0 do
      live
    else
      next_live =
        Enum.reduce(frontier, live, fn n, acc ->
          acc =
            case Map.fetch(spec_bodies, n) do
              {:ok, body} -> live_type_mentions(body, MapSet.new(), def_qtys, acc)
              :error -> acc
            end

          case Map.fetch(raw_by_name, n) do
            {:ok, data_decl} -> data_live_mentions(data_decl, def_qtys, acc)
            :error -> acc
          end
        end)

      close_live_mentions(
        next_live,
        MapSet.union(visited, frontier),
        spec_bodies,
        raw_by_name,
        def_qtys
      )
    end
  end

  defp data_live_mentions(%{params: params, ctors: ctors} = d, def_qtys, acc) do
    param_bound =
      Enum.reduce(params, MapSet.new(), fn {_q, x, _ty}, b -> put_bound(b, x) end)

    acc =
      Enum.reduce(Map.get(d, :indices, []), acc, fn {_q, _x, ty}, a ->
        live_type_mentions(ty, param_bound, def_qtys, a)
      end)

    Enum.reduce(ctors, acc, fn c, a ->
      live_type_mentions(c.type, param_bound, def_qtys, a)
    end)
  end

  defp collect_protocol_mentions(%{kind: :repr, name: name}, acc) when is_binary(name),
    do: MapSet.put(acc, name)

  defp collect_protocol_mentions(d, acc) when is_map(d),
    do: collect_strings(d, acc)

  defp collect_strings(s, acc) when is_binary(s), do: MapSet.put(acc, s)

  defp collect_strings(t, acc) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.reduce(acc, &collect_strings/2)

  defp collect_strings(t, acc) when is_list(t),
    do: Enum.reduce(t, acc, &collect_strings/2)

  defp collect_strings(m, acc) when is_map(m),
    do: Enum.reduce(m, acc, fn {_k, v}, a -> collect_strings(v, a) end)

  defp collect_strings(_, acc), do: acc

  defp collect_def_qtys(decls) do
    Enum.reduce(decls, %{}, fn d, acc ->
      case Map.get(d, :kind, :def) do
        :data ->
          p_qtys = Enum.map(d.params, &elem(&1, 0))
          i_qtys = Enum.map(Map.get(d, :indices, []), &elem(&1, 0))
          acc = Map.put_new(acc, d.name, p_qtys ++ i_qtys)

          Enum.reduce(d.ctors, acc, fn c, a ->
            Map.put_new(a, c.name, pi_qtys(c.type))
          end)

        k when k in [:def, :param, :axiom] ->
          if is_binary(Map.get(d, :name)) and Map.has_key?(d, :type) do
            Map.put_new(acc, d.name, pi_qtys(d.type))
          else
            acc
          end

        _ ->
          acc
      end
    end)
  end

  defp collect_ctor_fields(decls) do
    Enum.reduce(decls, %{}, fn
      %{kind: :data, ctors: ctors}, acc ->
        Enum.reduce(ctors, acc, fn c, a ->
          Map.put_new(a, c.name, pi_domain_types(c.type))
        end)

      _, acc ->
        acc
    end)
  end

  defp pi_qtys({:pi, q, _a, _x, b}), do: [q | pi_qtys(b)]
  defp pi_qtys(_), do: []

  defp pi_domain_types({:pi, _q, a, _x, b}), do: [a | pi_domain_types(b)]
  defp pi_domain_types(_), do: []

  defp lam_qtys({:lam, q, _a, _x, t}), do: [q | lam_qtys(t)]
  defp lam_qtys(_), do: []

  defp erased_qty?(q), do: Grade.kernel_qty(q) == :erased

  defp put_bound(bound, x) when is_binary(x) and x != "_", do: MapSet.put(bound, x)
  defp put_bound(bound, _), do: bound

  defp put_env(env, x, ty) when is_binary(x) and x != "_", do: Map.put(env, x, ty)
  defp put_env(env, _, _), do: env

  defp peel_apps({:app, f, a}, acc), do: peel_apps(f, [a | acc])
  defp peel_apps(head, acc), do: {head, acc}

  defp live_type_mentions({:var, x}, bound, _def_qtys, acc) do
    if MapSet.member?(bound, x), do: acc, else: MapSet.put(acc, x)
  end

  defp live_type_mentions({:def, x}, _bound, _def_qtys, acc), do: MapSet.put(acc, x)

  defp live_type_mentions({:pi, q, a, x, b}, bound, def_qtys, acc) do
    acc = if erased_qty?(q), do: acc, else: live_type_mentions(a, bound, def_qtys, acc)
    live_type_mentions(b, put_bound(bound, x), def_qtys, acc)
  end

  defp live_type_mentions({:lam, q, a, x, b}, bound, def_qtys, acc) do
    acc = if erased_qty?(q), do: acc, else: live_type_mentions(a, bound, def_qtys, acc)
    live_type_mentions(b, put_bound(bound, x), def_qtys, acc)
  end

  defp live_type_mentions({:app, _, _} = term, bound, def_qtys, acc) do
    {head, args} = peel_apps(term, [])

    head_qtys =
      case head do
        {:var, n} -> if MapSet.member?(bound, n), do: [], else: Map.get(def_qtys, n, [])
        {:def, n} -> Map.get(def_qtys, n, [])
        {:lam, _, _, _, _} -> lam_qtys(head)
        _ -> []
      end

    acc = live_type_mentions(head, bound, def_qtys, acc)
    walk_live_args(args, head_qtys, acc, &live_type_mentions(&1, bound, def_qtys, &2))
  end

  defp live_type_mentions({:ann, e, _ty}, bound, def_qtys, acc),
    do: live_type_mentions(e, bound, def_qtys, acc)

  defp live_type_mentions({:pathp, _, _, _, _}, _bound, _def_qtys, acc), do: acc
  defp live_type_mentions({:idt, _, _, _}, _bound, _def_qtys, acc), do: acc
  defp live_type_mentions({:quot, _, _}, _bound, _def_qtys, acc), do: acc
  defp live_type_mentions({:trunc, _}, _bound, _def_qtys, acc), do: acc

  defp live_type_mentions({:plam, i, t}, bound, def_qtys, acc),
    do: live_type_mentions(t, put_bound(bound, i), def_qtys, acc)

  defp live_type_mentions({:nu, x, f}, bound, def_qtys, acc),
    do: live_type_mentions(f, put_bound(bound, x), def_qtys, acc)

  defp live_type_mentions({:letp, e, a, b, t}, bound, def_qtys, acc) do
    acc = live_type_mentions(e, bound, def_qtys, acc)
    live_type_mentions(t, bound |> put_bound(a) |> put_bound(b), def_qtys, acc)
  end

  defp live_type_mentions({:coe, r, s, i, a, e}, bound, def_qtys, acc) do
    acc = live_type_mentions(r, bound, def_qtys, acc)
    acc = live_type_mentions(s, bound, def_qtys, acc)
    acc = live_type_mentions(a, put_bound(bound, i), def_qtys, acc)
    live_type_mentions(e, bound, def_qtys, acc)
  end

  defp live_type_mentions({:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}, bound, def_qtys, acc) do
    acc = live_type_mentions(r, bound, def_qtys, acc)
    acc = live_type_mentions(s, bound, def_qtys, acc)
    acc = live_type_mentions(a, put_bound(bound, j), def_qtys, acc)
    acc = live_type_mentions(x, bound, def_qtys, acc)
    acc = live_type_mentions(u0, put_bound(bound, k0), def_qtys, acc)
    acc = live_type_mentions(u1, put_bound(bound, k1), def_qtys, acc)
    live_type_mentions(c, put_bound(bound, jc), def_qtys, acc)
  end

  defp live_type_mentions({:mnat, e, x, p, z, y, s}, bound, def_qtys, acc) do
    acc = live_type_mentions(e, bound, def_qtys, acc)
    acc = live_type_mentions(p, put_bound(bound, x), def_qtys, acc)
    acc = live_type_mentions(z, bound, def_qtys, acc)
    live_type_mentions(s, put_bound(bound, y), def_qtys, acc)
  end

  defp live_type_mentions({tag, e, x, p, bs}, bound, def_qtys, acc)
       when tag in [:mdata, :mwbool, :mopt] do
    acc = live_type_mentions(e, bound, def_qtys, acc)
    acc = live_type_mentions(p, put_bound(bound, x), def_qtys, acc)

    Enum.reduce(bs, acc, fn {cname, vars, body}, a ->
      a = if tag == :mdata, do: MapSet.put(a, cname), else: a
      b1 = Enum.reduce(vars, bound, &put_bound(&2, &1))
      live_type_mentions(body, b1, def_qtys, a)
    end)
  end

  defp live_type_mentions({:matom, e, x, p, bs}, bound, def_qtys, acc) do
    acc = live_type_mentions(e, bound, def_qtys, acc)
    acc = live_type_mentions(p, put_bound(bound, x), def_qtys, acc)
    Enum.reduce(bs, acc, fn {_an, body}, a -> live_type_mentions(body, bound, def_qtys, a) end)
  end

  defp live_type_mentions({:munit, e, x, p, u}, bound, def_qtys, acc) do
    acc = live_type_mentions(e, bound, def_qtys, acc)
    acc = live_type_mentions(p, put_bound(bound, x), def_qtys, acc)
    live_type_mentions(u, bound, def_qtys, acc)
  end

  defp live_type_mentions({:memp, e, x, p}, bound, def_qtys, acc) do
    acc = live_type_mentions(e, bound, def_qtys, acc)
    live_type_mentions(p, put_bound(bound, x), def_qtys, acc)
  end

  defp live_type_mentions({:rwt, eq, x, p, t}, bound, def_qtys, acc) do
    acc = live_type_mentions(eq, bound, def_qtys, acc)
    acc = live_type_mentions(p, put_bound(bound, x), def_qtys, acc)
    live_type_mentions(t, bound, def_qtys, acc)
  end

  defp live_type_mentions(t, bound, def_qtys, acc) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.reduce(acc, &live_type_mentions(&1, bound, def_qtys, &2))
  end

  defp live_type_mentions(t, bound, def_qtys, acc) when is_list(t) do
    Enum.reduce(t, acc, &live_type_mentions(&1, bound, def_qtys, &2))
  end

  defp live_type_mentions(_, _bound, _def_qtys, acc), do: acc

  defp live_body_mentions({:var, x}, env, _def_qtys, _ctor_fields, acc) do
    if Map.has_key?(env, x), do: acc, else: MapSet.put(acc, x)
  end

  defp live_body_mentions({:def, x}, _env, _def_qtys, _ctor_fields, acc), do: MapSet.put(acc, x)

  defp live_body_mentions({:lam, q, a, x, t}, env, def_qtys, ctor_fields, acc) do
    acc =
      if erased_qty?(q) do
        acc
      else
        live_type_mentions(a, MapSet.new(Map.keys(env)), def_qtys, acc)
      end

    live_body_mentions(t, put_env(env, x, a), def_qtys, ctor_fields, acc)
  end

  defp live_body_mentions({:app, _, _} = term, env, def_qtys, ctor_fields, acc) do
    {head, args} = peel_apps(term, [])

    head_qtys =
      case head do
        {:var, n} ->
          case Map.fetch(env, n) do
            {:ok, ty} -> pi_qtys(ty)
            :error -> Map.get(def_qtys, n, [])
          end

        {:def, n} ->
          Map.get(def_qtys, n, [])

        {:lam, _, _, _, _} ->
          lam_qtys(head)

        _ ->
          []
      end

    acc = live_body_mentions(head, env, def_qtys, ctor_fields, acc)
    walk_live_args(args, head_qtys, acc, &live_body_mentions(&1, env, def_qtys, ctor_fields, &2))
  end

  defp live_body_mentions({:ann, e, _ty}, env, def_qtys, ctor_fields, acc),
    do: live_body_mentions(e, env, def_qtys, ctor_fields, acc)

  defp live_body_mentions({:rwt, _eq, _x, _p, t}, env, def_qtys, ctor_fields, acc),
    do: live_body_mentions(t, env, def_qtys, ctor_fields, acc)

  defp live_body_mentions({:mnat, e, _x, _p, z, y, s}, env, def_qtys, ctor_fields, acc) do
    acc = live_body_mentions(e, env, def_qtys, ctor_fields, acc)
    acc = live_body_mentions(z, env, def_qtys, ctor_fields, acc)
    live_body_mentions(s, put_env(env, y, :nat), def_qtys, ctor_fields, acc)
  end

  defp live_body_mentions({tag, e, _x, _p, bs}, env, def_qtys, ctor_fields, acc)
       when tag in [:mdata, :mwbool, :mopt] do
    acc = live_body_mentions(e, env, def_qtys, ctor_fields, acc)

    Enum.reduce(bs, acc, fn {cname, vars, body}, a ->
      a = if tag == :mdata, do: MapSet.put(a, cname), else: a
      ftys = if tag == :mdata, do: Map.get(ctor_fields, cname, []), else: []
      env1 = bind_vars_with_types(env, vars, ftys)
      live_body_mentions(body, env1, def_qtys, ctor_fields, a)
    end)
  end

  defp live_body_mentions({:matom, e, _x, _p, bs}, env, def_qtys, ctor_fields, acc) do
    acc = live_body_mentions(e, env, def_qtys, ctor_fields, acc)

    Enum.reduce(bs, acc, fn {_an, body}, a ->
      live_body_mentions(body, env, def_qtys, ctor_fields, a)
    end)
  end

  defp live_body_mentions({:munit, e, _x, _p, u}, env, def_qtys, ctor_fields, acc) do
    acc = live_body_mentions(e, env, def_qtys, ctor_fields, acc)
    live_body_mentions(u, env, def_qtys, ctor_fields, acc)
  end

  defp live_body_mentions({:memp, e, _x, _p}, env, def_qtys, ctor_fields, acc),
    do: live_body_mentions(e, env, def_qtys, ctor_fields, acc)

  defp live_body_mentions({:letp, e, a, b, t}, env, def_qtys, ctor_fields, acc) do
    acc = live_body_mentions(e, env, def_qtys, ctor_fields, acc)
    env1 = env |> put_env(a, nil) |> put_env(b, nil)
    live_body_mentions(t, env1, def_qtys, ctor_fields, acc)
  end

  defp live_body_mentions({tag, ty, z, f, s}, env, def_qtys, ctor_fields, acc)
       when tag in [:bfold, :afold] do
    acc = live_type_mentions(ty, MapSet.new(Map.keys(env)), def_qtys, acc)
    acc = live_body_mentions(z, env, def_qtys, ctor_fields, acc)
    acc = live_body_mentions(f, env, def_qtys, ctor_fields, acc)
    live_body_mentions(s, env, def_qtys, ctor_fields, acc)
  end

  defp live_body_mentions({:pi, _, _, _, _} = ty, env, def_qtys, _ctor_fields, acc) do
    live_type_mentions(ty, MapSet.new(Map.keys(env)), def_qtys, acc)
  end

  defp live_body_mentions(t, _env, _def_qtys, _ctor_fields, acc)
       when is_tuple(t) and
              elem(t, 0) in [
                :pathp,
                :idt,
                :plam,
                :pdiscr,
                :quot,
                :qcls,
                :qeq,
                :qsquash,
                :qind,
                :trunc,
                :tinc,
                :tsquash,
                :trec
              ],
       do: acc

  defp live_body_mentions(t, env, def_qtys, ctor_fields, acc) when is_tuple(t) do
    t
    |> Tuple.to_list()
    |> Enum.reduce(acc, &live_body_mentions(&1, env, def_qtys, ctor_fields, &2))
  end

  defp live_body_mentions(t, env, def_qtys, ctor_fields, acc) when is_list(t) do
    Enum.reduce(t, acc, &live_body_mentions(&1, env, def_qtys, ctor_fields, &2))
  end

  defp live_body_mentions(_, _env, _def_qtys, _ctor_fields, acc), do: acc

  defp bind_vars_with_types(env, [], _ftys), do: env

  defp bind_vars_with_types(env, [v | vs], [t | ts]) do
    bind_vars_with_types(put_env(env, v, t), vs, ts)
  end

  defp bind_vars_with_types(env, [v | vs], []) do
    bind_vars_with_types(put_env(env, v, nil), vs, [])
  end

  defp walk_live_args([], _qtys, acc, _walk), do: acc

  defp walk_live_args([arg | args], [q | qs], acc, walk) do
    acc = if erased_qty?(q), do: acc, else: walk.(arg, acc)
    walk_live_args(args, qs, acc, walk)
  end

  defp walk_live_args([arg | args], [], acc, walk) do
    walk_live_args(args, [], walk.(arg, acc), walk)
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
