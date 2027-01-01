defmodule Muro.Prelude do
  @moduledoc """
  The book `Muro.check_file/2` puts in scope behind the file.

  A name the file defines replaces the prelude definition of that name.
  A prelude definition that refers to a replaced name is dropped too, so
  `plus_suc` is not offered as a lemma about a different `plus`.

  Prelude `run` definitions are emitted only when a `run` term in the file
  calls them, and then as `defp`.
  """

  alias Muro.{Ast, Check, Grade, Parser, Subst}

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
      case live_emit_mentions(user_book) do
        {:ok, live} ->
          Enum.reject(user_book, fn
            %{kind: :data, quotient_raw: true, name: name, ctors: ctors} ->
              names = [name | Enum.map(ctors, & &1.name)]
              not Enum.any?(names, &MapSet.member?(live, &1))

            _ ->
              false
          end)

        :fallback ->
          user_book
      end
    else
      user_book
    end
  end

  # Collect top-level data/constructor/spec names reachable from
  # runtime-visible positions in `user_book`, aligned with the kernel's
  # de Bruijn representation, `Muro.Check.reduce/3` unfolding, and the
  # post-`Muro.Grade.erase_book/1` erasure rules shared by all backends.
  defp live_emit_mentions(user_book) do
    raw_names =
      for %{kind: :data, quotient_raw: true, name: name} <- user_book,
          into: MapSet.new(),
          do: name

    scope = for_check(user_book)
    user_count = Enum.count(user_book, &(Map.get(&1, :kind) != :doc))

    case Ast.book_to_db(scope, params: :open) do
      {:ok, db_book} ->
        user_db = Enum.take(db_book, user_count)
        ctx = build_emit_ctx(db_book, raw_names)

        raw_by_name =
          Enum.reduce(user_db, %{}, fn
            %{kind: :data, name: name, ctors: ctors} = d, acc ->
              if MapSet.member?(raw_names, name) do
                Enum.reduce([name | Enum.map(ctors, & &1.name)], acc, &Map.put(&2, &1, d))
              else
                acc
              end

            _, acc ->
              acc
          end)

        seed =
          Enum.reduce(user_db, MapSet.new(), fn d, acc ->
            seed_decl_mentions(ctx, d, acc)
          end)

        {:ok, close_live_mentions(ctx, seed, MapSet.new(), raw_by_name)}

      {:error, _} ->
        :fallback
    end
  end

  defp build_emit_ctx(db_book, raw_names) do
    {datas, ctors, defs} =
      Enum.reduce(db_book, {%{}, %{}, %{}}, fn d, {datas, ctors, defs} ->
        case Map.get(d, :kind, :def) do
          :data ->
            ctors1 =
              Enum.reduce(d.ctors, ctors, fn c, acc ->
                Map.put_new(acc, c.name, {d, c})
              end)

            {Map.put_new(datas, d.name, d), ctors1, defs}

          k when k in [:def, :param, :axiom] ->
            if is_binary(Map.get(d, :name)) do
              {datas, ctors, Map.put_new(defs, d.name, d)}
            else
              {datas, ctors, defs}
            end

          _ ->
            {datas, ctors, defs}
        end
      end)

    %{
      book: db_book,
      fuel: Check.default_fuel(),
      datas: datas,
      ctors: ctors,
      defs: defs,
      raw_names: raw_names
    }
  end

  defp seed_decl_mentions(ctx, d, acc) do
    case Map.get(d, :kind, :def) do
      :def ->
        if Map.get(d, :mode) == :run do
          acc = live_type(ctx, d.type, MapSet.new(), acc)
          {_ty, acc} = live_body(ctx, d.body, [], d.type, acc)
          acc
        else
          acc
        end

      :param ->
        if Map.get(d, :mode) == :run do
          live_type(ctx, d.type, MapSet.new(), acc)
        else
          acc
        end

      :data ->
        if MapSet.member?(ctx.raw_names, d.name) do
          acc
        else
          data_live_mentions(ctx, d, acc)
        end

      k
      when k in [
             :repr,
             :session,
             :choreography,
             :talk,
             :family,
             :endpoint,
             :meet,
             :conform,
             :read
           ] ->
        collect_protocol_mentions(ctx, d, acc)

      _ ->
        acc
    end
  end

  defp close_live_mentions(ctx, live, visited, raw_by_name) do
    frontier = MapSet.difference(live, visited)

    if MapSet.size(frontier) == 0 do
      live
    else
      next_live =
        Enum.reduce(frontier, live, fn n, acc ->
          acc =
            case Map.fetch(ctx.defs, n) do
              {:ok, %{mode: :spec, body: body}} ->
                live_type(ctx, body, MapSet.new(), acc)

              _ ->
                acc
            end

          case Map.fetch(raw_by_name, n) do
            {:ok, data_decl} -> data_live_mentions(ctx, data_decl, acc)
            :error -> acc
          end
        end)

      close_live_mentions(ctx, next_live, MapSet.union(visited, frontier), raw_by_name)
    end
  end

  # Only live (non-erased) constructor fields survive into emitted data types.
  # Data parameters are `Type`, data value indices are erased, and constructor
  # return targets carry only those parameters and erased indices.
  defp data_live_mentions(ctx, %{params: params, ctors: ctors}, acc) do
    np = length(params)

    Enum.reduce(ctors, acc, fn c, a ->
      field_tel = strip_leading_pis(c.type, np)
      walk_ctor_fields(ctx, field_tel, MapSet.new(), a)
    end)
  end

  defp strip_leading_pis({:pi, _q, _a, _x, b}, n) when n > 0, do: strip_leading_pis(b, n - 1)
  defp strip_leading_pis(ty, _n), do: ty

  defp walk_ctor_fields(ctx, ty, stuck_specs, acc) do
    case safe_reduce(ctx, ty) do
      {:pi, q, dom, _x, rest} ->
        acc =
          if emit_erased_qty?(q) do
            acc
          else
            live_type(ctx, dom, stuck_specs, acc)
          end

        walk_ctor_fields(ctx, rest, stuck_specs, acc)

      _target ->
        acc
    end
  end

  defp collect_protocol_mentions(ctx, %{kind: :repr, name: name} = d, acc) do
    acc = put_known_protocol_name(ctx, name, acc)
    collect_repr_refs(ctx, Map.get(d, :body), acc)
  end

  defp collect_protocol_mentions(ctx, d, acc) when is_map(d) do
    collect_protocol_strings(ctx, d, acc)
  end

  defp collect_repr_refs(ctx, {:ref, name}, acc) when is_binary(name),
    do: put_known_protocol_name(ctx, name, acc)

  defp collect_repr_refs(_ctx, {tag, _}, acc) when tag in [:string, :atom, :slit, :blit],
    do: acc

  defp collect_repr_refs(ctx, t, acc) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.reduce(acc, &collect_repr_refs(ctx, &1, &2))

  defp collect_repr_refs(ctx, t, acc) when is_list(t),
    do: Enum.reduce(t, acc, &collect_repr_refs(ctx, &1, &2))

  defp collect_repr_refs(ctx, m, acc) when is_map(m),
    do: Enum.reduce(m, acc, fn {_k, v}, a -> collect_repr_refs(ctx, v, a) end)

  defp collect_repr_refs(_ctx, _, acc), do: acc

  @protocol_meta_keys [:doc, :file, :text, :loc, :extent, :span, :role_at]

  defp collect_protocol_strings(ctx, s, acc) when is_binary(s),
    do: put_known_protocol_name(ctx, s, acc)

  defp collect_protocol_strings(_ctx, {tag, _}, acc) when tag in [:slit, :blit], do: acc

  defp collect_protocol_strings(ctx, t, acc) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.reduce(acc, &collect_protocol_strings(ctx, &1, &2))

  defp collect_protocol_strings(ctx, t, acc) when is_list(t),
    do: Enum.reduce(t, acc, &collect_protocol_strings(ctx, &1, &2))

  defp collect_protocol_strings(ctx, m, acc) when is_map(m) do
    Enum.reduce(m, acc, fn {k, v}, a ->
      if k in @protocol_meta_keys, do: a, else: collect_protocol_strings(ctx, v, a)
    end)
  end

  defp collect_protocol_strings(_ctx, _, acc), do: acc

  defp put_known_protocol_name(ctx, name, acc) when is_binary(name) do
    cond do
      Map.has_key?(ctx.datas, name) ->
        MapSet.put(acc, name)

      Map.has_key?(ctx.ctors, name) ->
        {d, _c} = ctx.ctors[name]
        acc |> MapSet.put(d.name) |> MapSet.put(name)

      match?({:ok, %{mode: :spec}}, Map.fetch(ctx.defs, name)) ->
        MapSet.put(acc, name)

      true ->
        acc
    end
  end

  defp put_known_protocol_name(_ctx, _name, acc), do: acc

  # Matches `Muro.Grade.erase/1`, `Muro.IR.Rep`, `Muro.Check.unboxed_fields/3`,
  # and every code backend running `Muro.Grade.erase_book/1`: only exact
  # `:erased` (`-x : T`) is dropped at emit time. Grade pairs `(c, t)`
  # (including `(0, t)` and `([0, 0], t)`) erase to `:affine` in
  # `Grade.erase_book/1` and remain live runtime binders/fields/arguments.
  defp emit_erased_qty?(q), do: Grade.erase(q) == :erased

  defp safe_reduce(_ctx, nil), do: nil

  defp safe_reduce(ctx, term) do
    case Check.reduce(ctx.book, term, ctx.fuel) do
      {:ok, reduced} -> reduced
      {:error, _} -> term
    end
  end

  defp type_sort?(ctx, dom) do
    case safe_reduce(ctx, dom) do
      :typ -> true
      _ -> false
    end
  end

  defp peel_apps({:app, f, a}, acc), do: peel_apps(f, [a | acc])
  defp peel_apps(head, acc), do: {head, acc}

  defp strip_ty_wrappers({:ann, e, _}), do: strip_ty_wrappers(e)
  defp strip_ty_wrappers({:rwt, _, _, e}), do: strip_ty_wrappers(e)
  defp strip_ty_wrappers(t), do: t

  defp live_type(_ctx, nil, _stuck_specs, acc), do: acc

  defp live_type(ctx, ty, stuck_specs, acc) do
    ty = strip_ty_wrappers(ty)
    {orig_head, orig_args} = peel_apps(ty, [])

    case orig_head do
      {:def, name} ->
        if MapSet.member?(stuck_specs, name) do
          walk_spec_type_args(ctx, name, orig_args, stuck_specs, acc)
        else
          live_type_reduced(ctx, safe_reduce(ctx, ty), orig_head, stuck_specs, acc)
        end

      _ ->
        live_type_reduced(ctx, safe_reduce(ctx, ty), orig_head, stuck_specs, acc)
    end
  end

  defp live_type_reduced(_ctx, ty, _orig_head, _stuck_specs, acc)
       when is_tuple(ty) and elem(ty, 0) in [:idt, :pathp, :quot, :trunc, :bisim],
       do: acc

  defp live_type_reduced(ctx, {:pi, q, dom, _x, cod}, _orig_head, stuck_specs, acc) do
    acc = if emit_erased_qty?(q), do: acc, else: live_type(ctx, dom, stuck_specs, acc)
    live_type(ctx, cod, stuck_specs, acc)
  end

  defp live_type_reduced(ctx, {:lam, _q, _dom, _x, body}, _orig_head, stuck_specs, acc),
    do: live_type(ctx, body, stuck_specs, acc)

  defp live_type_reduced(ctx, {:prod, a, b}, _orig_head, stuck_specs, acc) do
    acc = live_type(ctx, a, stuck_specs, acc)
    live_type(ctx, b, stuck_specs, acc)
  end

  defp live_type_reduced(ctx, {:nu, f}, _orig_head, stuck_specs, acc),
    do: live_type(ctx, f, stuck_specs, acc)

  defp live_type_reduced(ctx, {:word, :opt, [a]}, _orig_head, stuck_specs, acc),
    do: live_type(ctx, a, stuck_specs, acc)

  defp live_type_reduced(ctx, {:tensor, d, _s}, _orig_head, stuck_specs, acc),
    do: live_type(ctx, d, stuck_specs, acc)

  defp live_type_reduced(ctx, {:ann, e, _}, _orig_head, stuck_specs, acc),
    do: live_type(ctx, e, stuck_specs, acc)

  defp live_type_reduced(ctx, {:rwt, _eq, _p, e}, _orig_head, stuck_specs, acc),
    do: live_type(ctx, e, stuck_specs, acc)

  defp live_type_reduced(ctx, {:mnat, _e, _p, z, s}, orig_head, stuck_specs, acc) do
    stuck1 = put_stuck_spec(ctx, orig_head, stuck_specs)
    acc = live_type(ctx, z, stuck1, acc)
    live_type(ctx, s, stuck1, acc)
  end

  defp live_type_reduced(ctx, {tag, _e, _p, bs}, orig_head, stuck_specs, acc)
       when tag in [:mdata, :mwbool, :mopt] do
    stuck1 = put_stuck_spec(ctx, orig_head, stuck_specs)

    Enum.reduce(bs, acc, fn {_cname, _arity, body}, a ->
      live_type(ctx, body, stuck1, a)
    end)
  end

  defp live_type_reduced(ctx, {:matom, _e, _p, bs}, orig_head, stuck_specs, acc) do
    stuck1 = put_stuck_spec(ctx, orig_head, stuck_specs)

    Enum.reduce(bs, acc, fn {_an, body}, a ->
      live_type(ctx, body, stuck1, a)
    end)
  end

  defp live_type_reduced(ctx, {:munit, _e, _p, u}, orig_head, stuck_specs, acc),
    do: live_type(ctx, u, put_stuck_spec(ctx, orig_head, stuck_specs), acc)

  defp live_type_reduced(_ctx, {:memp, _e, _p}, _orig_head, _stuck_specs, acc), do: acc

  defp live_type_reduced(ctx, {:letp, _e, body}, orig_head, stuck_specs, acc),
    do: live_type(ctx, body, put_stuck_spec(ctx, orig_head, stuck_specs), acc)

  defp live_type_reduced(ctx, ty, _orig_head, stuck_specs, acc) do
    {head, args} = peel_apps(ty, [])

    case head do
      {:def, name} ->
        cond do
          Map.has_key?(ctx.datas, name) ->
            d = ctx.datas[name]
            acc = MapSet.put(acc, name)
            binders = d.params ++ Map.get(d, :indices, [])
            walk_data_type_args(ctx, args, binders, stuck_specs, acc)

          Map.has_key?(ctx.defs, name) ->
            walk_def_type_head(ctx, name, args, stuck_specs, acc)

          true ->
            acc
        end

      {:var, _i} ->
        Enum.reduce(args, acc, &live_type(ctx, &1, stuck_specs, &2))

      _ ->
        acc
    end
  end

  defp put_stuck_spec(ctx, {:def, name}, stuck_specs) do
    case Map.fetch(ctx.defs, name) do
      {:ok, %{mode: :spec}} -> MapSet.put(stuck_specs, name)
      _ -> stuck_specs
    end
  end

  defp put_stuck_spec(_ctx, _head, stuck_specs), do: stuck_specs

  # Data type arguments at `Type`-sorted positions (all data `params` regardless
  # of quantity mark such as `-A : Type`, plus any `Type`-sorted index) stay live.
  # Value-index arguments (e.g., `Nat` or `Bag-raw Nat` indices) are erased.
  defp walk_data_type_args(_ctx, [], _binders, _stuck_specs, acc), do: acc

  defp walk_data_type_args(ctx, [arg | args], [{_q, _x, bty} | binders], stuck_specs, acc) do
    acc =
      if type_sort?(ctx, bty) do
        live_type(ctx, arg, stuck_specs, acc)
      else
        acc
      end

    walk_data_type_args(ctx, args, binders, stuck_specs, acc)
  end

  defp walk_data_type_args(ctx, [arg | args], [], stuck_specs, acc) do
    acc = live_type(ctx, arg, stuck_specs, acc)
    walk_data_type_args(ctx, args, [], stuck_specs, acc)
  end

  defp walk_def_type_head(ctx, name, args, stuck_specs, acc) do
    case Map.fetch(ctx.defs, name) do
      {:ok, %{kind: :param, type: pty}} ->
        walk_pi_type_args(ctx, args, pty, stuck_specs, acc)

      {:ok, %{mode: :spec, type: sty, body: body}} ->
        acc = walk_pi_type_args(ctx, args, sty, stuck_specs, acc)

        if MapSet.member?(stuck_specs, name) do
          acc
        else
          live_type(ctx, body, MapSet.put(stuck_specs, name), acc)
        end

      _ ->
        acc
    end
  end

  defp walk_spec_type_args(ctx, name, args, stuck_specs, acc) do
    case Map.fetch(ctx.defs, name) do
      {:ok, %{type: sty}} -> walk_pi_type_args(ctx, args, sty, stuck_specs, acc)
      _ -> acc
    end
  end

  defp walk_pi_type_args(_ctx, [], _ty, _stuck_specs, acc), do: acc

  defp walk_pi_type_args(ctx, [arg | args], ty, stuck_specs, acc) do
    case safe_reduce(ctx, ty) do
      {:pi, _q, dom, _x, cod} ->
        acc = if type_sort?(ctx, dom), do: live_type(ctx, arg, stuck_specs, acc), else: acc
        walk_pi_type_args(ctx, args, Subst.inst(cod, arg), stuck_specs, acc)

      _ ->
        acc
    end
  end

  # -- live_body: kernel-type-directed de Bruijn traversal of `run` bodies ----

  defp ext_gamma(gamma, ty) do
    [safe_wk(ty) | Enum.map(gamma, &safe_wk/1)]
  end

  defp safe_wk(nil), do: nil
  defp safe_wk(t), do: Subst.wk(t)

  defp safe_wk_n(nil, _n), do: nil
  defp safe_wk_n(t, 0), do: t
  defp safe_wk_n(t, n) when n > 0, do: safe_wk_n(Subst.wk(t), n - 1)

  defp safe_inst(nil, _arg), do: nil
  defp safe_inst(t, arg), do: Subst.inst(t, arg)

  defp live_body(_ctx, {:var, i}, gamma, _expected, acc) when is_integer(i) do
    {Enum.at(gamma, i), acc}
  end

  defp live_body(ctx, {:def, name}, _gamma, expected, acc) do
    cond do
      Map.has_key?(ctx.ctors, name) ->
        {d, c} = ctx.ctors[name]
        acc = acc |> MapSet.put(d.name) |> MapSet.put(name)
        ctor_ty = instantiate_ctor_type(ctx, d, c, expected)
        {ctor_ty, acc}

      Map.has_key?(ctx.defs, name) ->
        {Map.get(ctx.defs[name], :type), acc}

      Map.has_key?(ctx.datas, name) ->
        {nil, MapSet.put(acc, name)}

      true ->
        {nil, acc}
    end
  end

  defp live_body(ctx, {:lam, q, a_ann, x, body}, gamma, expected, acc) do
    {dom_ty, exp_body} =
      case safe_reduce(ctx, expected) do
        {:pi, _q1, a1, _x1, b} -> {a1, b}
        _ -> {a_ann, nil}
      end

    acc = if emit_erased_qty?(q), do: acc, else: live_type(ctx, a_ann, MapSet.new(), acc)
    {body_ty, acc} = live_body(ctx, body, ext_gamma(gamma, dom_ty), exp_body, acc)
    res_ty = if body_ty != nil, do: {:pi, q, a_ann, x, body_ty}, else: expected
    {res_ty, acc}
  end

  defp live_body(ctx, {:app, _, _} = term, gamma, expected, acc) do
    {head, args} = peel_apps(term, [])

    case head do
      {:def, cname} ->
        if Map.has_key?(ctx.ctors, cname) do
          {d, c} = ctx.ctors[cname]
          acc = acc |> MapSet.put(d.name) |> MapSet.put(cname)
          ctor_ty = instantiate_ctor_type(ctx, d, c, expected)
          walk_call_args(ctx, args, ctor_ty, gamma, acc)
        else
          {head_ty, acc} = live_body(ctx, head, gamma, nil, acc)
          walk_call_args(ctx, args, head_ty, gamma, acc)
        end

      {:lam, q, dom, _x, body} ->
        [arg | rest] = args

        if emit_erased_qty?(q) do
          body1 = Subst.inst(body, arg)
          live_body(ctx, Subst.apps_from(body1, rest), gamma, expected, acc)
        else
          acc = live_type(ctx, dom, MapSet.new(), acc)
          {_arg_ty, acc} = live_body(ctx, arg, gamma, dom, acc)
          gamma1 = ext_gamma(gamma, dom)

          if rest == [] do
            {body_ty, acc} = live_body(ctx, body, gamma1, safe_wk(expected), acc)
            {safe_inst(body_ty, arg), acc}
          else
            rest1 = Enum.map(rest, &Subst.wk/1)

            {res_ty, acc} =
              live_body(ctx, Subst.apps_from(body, rest1), gamma1, safe_wk(expected), acc)

            {safe_inst(res_ty, arg), acc}
          end
        end

      _ ->
        {head_ty, acc} = live_body(ctx, head, gamma, nil, acc)
        walk_call_args(ctx, args, head_ty, gamma, acc)
    end
  end

  defp live_body(ctx, {:ann, e, ty}, gamma, _expected, acc) do
    {_e_ty, acc} = live_body(ctx, e, gamma, ty, acc)
    {ty, acc}
  end

  defp live_body(ctx, {:rwt, _eq, p, t}, gamma, expected, acc) do
    {t_ty, acc} = live_body(ctx, t, gamma, nil, acc)

    res_ty =
      case Subst.strengthen(p) do
        {:ok, p0} -> p0
        {:error, _} -> expected || t_ty
      end

    {res_ty, acc}
  end

  defp live_body(ctx, {:mnat, e, p, z, s}, gamma, _expected, acc) do
    {_e_ty, acc} = live_body(ctx, e, gamma, :nat, acc)
    acc = walk_motive_result_type(ctx, p, acc)
    {_z_ty, acc} = live_body(ctx, z, gamma, Subst.inst(p, :ze), acc)
    {_s_ty, acc} = live_body(ctx, s, ext_gamma(gamma, :nat), Subst.mot_suc(p), acc)
    {Subst.inst(p, e), acc}
  end

  defp live_body(ctx, {:mdata, e, p, bs}, gamma, expected, acc) do
    {e_ty, acc} = live_body(ctx, e, gamma, nil, acc)
    acc = walk_motive_result_type(ctx, p, acc)
    {d, params, idxs} = resolve_match_data(ctx, e_ty, bs)

    acc =
      if d != nil do
        acc = MapSet.put(acc, d.name)

        Enum.reduce(bs, acc, fn {cname, arity, body}, a ->
          a = MapSet.put(a, cname)
          gamma_b = push_ctor_branch_types(ctx, d, cname, params, arity, gamma)
          {_b_ty, a} = live_body(ctx, body, gamma_b, safe_wk_n(expected, arity), a)
          a
        end)
      else
        Enum.reduce(bs, acc, fn {cname, arity, body}, a ->
          a = MapSet.put(a, cname)
          gamma_b = push_unknown_binders(gamma, arity)
          {_b_ty, a} = live_body(ctx, body, gamma_b, safe_wk_n(expected, arity), a)
          a
        end)
      end

    res_ty = match_data_result_type(d, params, idxs, e, p, expected)
    {res_ty, acc}
  end

  defp live_body(ctx, {:mwbool, e, p, bs}, gamma, expected, acc) do
    {_e_ty, acc} = live_body(ctx, e, gamma, {:word, :bool, []}, acc)
    acc = walk_motive_result_type(ctx, p, acc)

    acc =
      Enum.reduce(bs, acc, fn {_cname, arity, body}, a ->
        {_b_ty, a} =
          live_body(ctx, body, push_unknown_binders(gamma, arity), safe_wk_n(expected, arity), a)

        a
      end)

    {Subst.inst(p, e), acc}
  end

  defp live_body(ctx, {:mopt, e, p, bs}, gamma, expected, acc) do
    {e_ty, acc} = live_body(ctx, e, gamma, nil, acc)
    acc = walk_motive_result_type(ctx, p, acc)
    pay_ty = opt_payload_type(ctx, e_ty)

    acc =
      Enum.reduce(bs, acc, fn
        {"wsome", 1, body}, a ->
          {_b_ty, a} = live_body(ctx, body, ext_gamma(gamma, pay_ty), safe_wk(expected), a)
          a

        {_cname, arity, body}, a ->
          {_b_ty, a} =
            live_body(
              ctx,
              body,
              push_unknown_binders(gamma, arity),
              safe_wk_n(expected, arity),
              a
            )

          a
      end)

    {Subst.inst(p, e), acc}
  end

  defp live_body(ctx, {:matom, e, p, bs}, gamma, expected, acc) do
    {_e_ty, acc} = live_body(ctx, e, gamma, :atom, acc)
    acc = walk_motive_result_type(ctx, p, acc)

    acc =
      Enum.reduce(bs, acc, fn {_an, body}, a ->
        {_b_ty, a} = live_body(ctx, body, gamma, expected, a)
        a
      end)

    {Subst.inst(p, e), acc}
  end

  defp live_body(ctx, {:munit, e, p, u}, gamma, _expected, acc) do
    {_e_ty, acc} = live_body(ctx, e, gamma, :unit, acc)
    acc = walk_motive_result_type(ctx, p, acc)
    {_u_ty, acc} = live_body(ctx, u, gamma, Subst.inst(p, :one), acc)
    {Subst.inst(p, e), acc}
  end

  defp live_body(ctx, {:memp, e, p}, gamma, _expected, acc) do
    {_e_ty, acc} = live_body(ctx, e, gamma, :empty, acc)
    acc = walk_motive_result_type(ctx, p, acc)
    {Subst.inst(p, e), acc}
  end

  defp live_body(ctx, {:pair, a, b}, gamma, expected, acc) do
    {ea, eb} =
      case safe_reduce(ctx, expected) do
        {:prod, ta, tb} -> {ta, tb}
        _ -> {nil, nil}
      end

    {ta, acc} = live_body(ctx, a, gamma, ea, acc)
    {tb, acc} = live_body(ctx, b, gamma, eb, acc)
    res_ty = if ta != nil and tb != nil, do: {:prod, ta, tb}, else: expected
    {res_ty, acc}
  end

  defp live_body(ctx, {:letp, e, body}, gamma, expected, acc) do
    {e_ty, acc} = live_body(ctx, e, gamma, nil, acc)

    {ta, tb} =
      case safe_reduce(ctx, e_ty) do
        {:prod, a_ty, b_ty} -> {a_ty, b_ty}
        _ -> {nil, nil}
      end

    gamma2 = gamma |> ext_gamma(ta) |> ext_gamma(safe_wk(tb))
    {body_ty, acc} = live_body(ctx, body, gamma2, safe_wk_n(expected, 2), acc)

    res_ty =
      if body_ty != nil do
        case Subst.strengthen2(body_ty) do
          {:ok, c} -> c
          {:error, _} -> expected
        end
      else
        expected
      end

    {res_ty, acc}
  end

  defp live_body(ctx, {:unf, seed, {:lam, _q, dom, _x, body}}, gamma, expected, acc) do
    {_s_ty, acc} = live_body(ctx, seed, gamma, dom, acc)
    acc = live_type(ctx, dom, MapSet.new(), acc)
    {_b_ty, acc} = live_body(ctx, body, ext_gamma(gamma, dom), nil, acc)
    {expected, acc}
  end

  defp live_body(ctx, {:unf, seed, f}, gamma, expected, acc) do
    {_s_ty, acc} = live_body(ctx, seed, gamma, nil, acc)
    {_f_ty, acc} = live_body(ctx, f, gamma, nil, acc)
    {expected, acc}
  end

  defp live_body(ctx, {:ucons, s}, gamma, expected, acc) do
    {s_ty, acc} = live_body(ctx, s, gamma, nil, acc)

    res_ty =
      case safe_reduce(ctx, s_ty) do
        {:nu, {:prod, elem, {:var, 0}}} ->
          {:prod, Subst.inst(elem, s_ty), s_ty}

        _ ->
          expected
      end

    {res_ty, acc}
  end

  defp live_body(ctx, {tag, ty, z, f, s}, gamma, _expected, acc) when tag in [:bfold, :afold] do
    acc = live_type(ctx, ty, MapSet.new(), acc)
    {_z_ty, acc} = live_body(ctx, z, gamma, ty, acc)
    fold_ty = fold_fun_ty(ty)
    {_f_ty, acc} = live_body(ctx, f, gamma, fold_ty, acc)
    held = if tag == :afold, do: :bytes, else: :slice
    {_s_ty, acc} = live_body(ctx, s, gamma, held, acc)
    {ty, acc}
  end

  defp live_body(ctx, {:su, t}, gamma, _expected, acc) do
    {_t_ty, acc} = live_body(ctx, t, gamma, :nat, acc)
    {:nat, acc}
  end

  defp live_body(_ctx, :ze, _gamma, _expected, acc), do: {:nat, acc}
  defp live_body(_ctx, {:nat, _}, _gamma, _expected, acc), do: {:nat, acc}
  defp live_body(_ctx, :one, _gamma, _expected, acc), do: {:unit, acc}
  defp live_body(_ctx, {:atom, _}, _gamma, _expected, acc), do: {:atom, acc}
  defp live_body(_ctx, {:slit, _}, _gamma, _expected, acc), do: {:string, acc}
  defp live_body(_ctx, {:blit, _}, _gamma, _expected, acc), do: {:bytes, acc}

  defp live_body(ctx, {:scat, a, b}, gamma, _expected, acc) do
    {_, acc} = live_body(ctx, a, gamma, :string, acc)
    {_, acc} = live_body(ctx, b, gamma, :string, acc)
    {:string, acc}
  end

  defp live_body(ctx, {:slen, a}, gamma, _expected, acc) do
    {_, acc} = live_body(ctx, a, gamma, :string, acc)
    {:nat, acc}
  end

  defp live_body(ctx, {:seq, a, b}, gamma, _expected, acc) do
    {_, acc} = live_body(ctx, a, gamma, :string, acc)
    {_, acc} = live_body(ctx, b, gamma, :string, acc)
    {{:word, :bool, []}, acc}
  end

  defp live_body(ctx, {:bcat, a, b}, gamma, _expected, acc) do
    {_, acc} = live_body(ctx, a, gamma, :bytes, acc)
    {_, acc} = live_body(ctx, b, gamma, :bytes, acc)
    {:bytes, acc}
  end

  defp live_body(ctx, {tag, a}, gamma, _expected, acc) when tag in [:blen, :xlen] do
    {_, acc} = live_body(ctx, a, gamma, if(tag == :blen, do: :bytes, else: :slice), acc)
    {{:word, {:ty, :u64}, []}, acc}
  end

  defp live_body(ctx, {tag, a, b}, gamma, _expected, acc) when tag in [:beq, :xeq] do
    ty = if tag == :beq, do: :bytes, else: :slice
    {_, acc} = live_body(ctx, a, gamma, ty, acc)
    {_, acc} = live_body(ctx, b, gamma, ty, acc)
    {{:word, :bool, []}, acc}
  end

  defp live_body(ctx, {:bsub, s, o, l}, gamma, _expected, acc) do
    {_, acc} = live_body(ctx, s, gamma, :slice, acc)
    {_, acc} = live_body(ctx, o, gamma, {:word, {:ty, :u64}, []}, acc)
    {_, acc} = live_body(ctx, l, gamma, {:word, {:ty, :u64}, []}, acc)
    {:slice, acc}
  end

  defp live_body(ctx, {tag, s, i}, gamma, _expected, acc) when tag in [:bget, :aget] do
    {_, acc} = live_body(ctx, s, gamma, if(tag == :aget, do: :bytes, else: :slice), acc)
    {_, acc} = live_body(ctx, i, gamma, {:word, {:ty, :u64}, []}, acc)
    {{:word, :opt, [{:word, {:ty, :u8}, []}]}, acc}
  end

  defp live_body(ctx, {:bunc, s}, gamma, _expected, acc) do
    {_, acc} = live_body(ctx, s, gamma, :slice, acc)
    {{:app, {:def, "Maybe"}, {:prod, {:word, {:ty, :u8}, []}, :slice}}, acc}
  end

  defp live_body(ctx, {:sbytes, s}, gamma, _expected, acc) do
    {_, acc} = live_body(ctx, s, gamma, :string, acc)
    {:bytes, acc}
  end

  defp live_body(ctx, {tag, s, b}, gamma, _expected, acc) when tag in [:btil, :baft] do
    {_, acc} = live_body(ctx, s, gamma, :slice, acc)
    {_, acc} = live_body(ctx, b, gamma, {:word, {:ty, :u8}, []}, acc)
    {:slice, acc}
  end

  defp live_body(ctx, {tag, x, y}, gamma, _expected, acc) when tag in [:addi, :muli] do
    {_, acc} = live_body(ctx, x, gamma, :i64, acc)
    {_, acc} = live_body(ctx, y, gamma, :i64, acc)
    {:i64, acc}
  end

  defp live_body(ctx, {:toi64, n}, gamma, _expected, acc) do
    {_, acc} = live_body(ctx, n, gamma, :nat, acc)
    {:i64, acc}
  end

  defp live_body(ctx, {:addt, t, u}, gamma, expected, acc) do
    {t_ty, acc} = live_body(ctx, t, gamma, expected, acc)
    {_, acc} = live_body(ctx, u, gamma, t_ty || expected, acc)
    {t_ty || expected, acc}
  end

  defp live_body(ctx, {:packi, x, y}, gamma, _expected, acc) do
    {_, acc} = live_body(ctx, x, gamma, :i64, acc)
    {_, acc} = live_body(ctx, y, gamma, :i64, acc)
    {{:tensor, :i64, {:word, {:lit, :i64, 2}, []}}, acc}
  end

  defp live_body(_ctx, {:word, op, _args}, _gamma, _expected, acc) when op in [:link, :law],
    do: {nil, acc}

  defp live_body(ctx, {:word, :some, [a]}, gamma, expected, acc) do
    pay_exp = opt_payload_type(ctx, expected)
    {a_ty, acc} = live_body(ctx, a, gamma, pay_exp, acc)
    res_ty = if a_ty != nil, do: {:word, :opt, [a_ty]}, else: expected
    {res_ty, acc}
  end

  defp live_body(ctx, {:word, op, args}, gamma, expected, acc) do
    {arg_tys, acc} =
      Enum.map_reduce(args, acc, fn a, a_acc ->
        live_body(ctx, a, gamma, nil, a_acc)
      end)

    {word_result_type(op, arg_tys, expected), acc}
  end

  defp live_body(ctx, {:f32, op, args}, gamma, _expected, acc) do
    acc =
      Enum.reduce(args, acc, fn a, a_acc ->
        {_, a_acc} = live_body(ctx, a, gamma, :f32ty, a_acc)
        a_acc
      end)

    res_ty = if op in [:flt, :fle], do: {:word, :bool, []}, else: :f32ty
    {res_ty, acc}
  end

  defp live_body(_ctx, term, _gamma, _expected, acc)
       when is_tuple(term) and
              elem(term, 0) in [
                :idt,
                :pathp,
                :plam,
                :papp,
                :coe,
                :hcom,
                :trunc,
                :tinc,
                :tsquash,
                :trec,
                :quot,
                :qcls,
                :qeq,
                :qsquash,
                :qind,
                :pdiscr,
                :bisim
              ],
       do: {nil, acc}

  defp live_body(ctx, {:pi, _, _, _, _} = ty, _gamma, _expected, acc) do
    {:typ, live_type(ctx, ty, MapSet.new(), acc)}
  end

  defp live_body(_ctx, _other, _gamma, _expected, acc), do: {nil, acc}

  defp walk_call_args(_ctx, [], fn_ty, _gamma, acc), do: {fn_ty, acc}

  defp walk_call_args(ctx, [arg | rest], fn_ty, gamma, acc) do
    case safe_reduce(ctx, fn_ty) do
      {:pi, q, dom, _x, cod} ->
        acc =
          if emit_erased_qty?(q) do
            if type_sort?(ctx, dom) do
              live_type(ctx, arg, MapSet.new(), acc)
            else
              acc
            end
          else
            {_arg_ty, acc} = live_body(ctx, arg, gamma, dom, acc)
            acc
          end

        walk_call_args(ctx, rest, Subst.inst(cod, arg), gamma, acc)

      _ ->
        {_arg_ty, acc} = live_body(ctx, arg, gamma, nil, acc)
        walk_call_args(ctx, rest, nil, gamma, acc)
    end
  end

  defp walk_motive_result_type(ctx, p, acc) do
    live_type(ctx, strip_motive_lams(p), MapSet.new(), acc)
  end

  defp strip_motive_lams({:lam, _q, _dom, _x, body}), do: strip_motive_lams(body)
  defp strip_motive_lams(t), do: t

  defp instantiate_ctor_type(ctx, d, c, expected) do
    np = length(d.params)

    params =
      case extract_data_app(ctx, expected) do
        {^d, ps, _idxs} when length(ps) == np -> ps
        _ -> List.duplicate(:typ, np)
      end

    inst_pi_params(ctx, c.type, params)
  end

  defp inst_pi_params(_ctx, ty, []), do: ty

  defp inst_pi_params(ctx, ty, [p | ps]) do
    case safe_reduce(ctx, ty) do
      {:pi, _q, _dom, _x, cod} -> inst_pi_params(ctx, Subst.inst(cod, p), ps)
      _ -> ty
    end
  end

  defp extract_data_app(_ctx, nil), do: nil

  defp extract_data_app(ctx, ty) do
    {head, args} = ctx |> safe_reduce(ty) |> peel_apps([])

    case head do
      {:def, name} ->
        case Map.fetch(ctx.datas, name) do
          {:ok, d} ->
            np = length(d.params)
            {ps, idxs} = Enum.split(args, np)
            {d, ps, idxs}

          :error ->
            nil
        end

      _ ->
        nil
    end
  end

  defp resolve_match_data(ctx, e_ty, bs) do
    case extract_data_app(ctx, e_ty) do
      {d, ps, idxs} ->
        {d, ps, idxs}

      nil ->
        case bs do
          [{cname, _, _} | _] ->
            case Map.fetch(ctx.ctors, cname) do
              {:ok, {d, _c}} -> {d, [], []}
              :error -> {nil, [], []}
            end

          _ ->
            {nil, [], []}
        end
    end
  end

  defp push_ctor_branch_types(ctx, d, cname, params, arity, gamma) do
    case Enum.find(d.ctors, &(&1.name == cname)) do
      nil ->
        push_unknown_binders(gamma, arity)

      c ->
        np = length(d.params)
        ps = if length(params) == np, do: params, else: List.duplicate(:typ, np)
        field_tel = inst_pi_params(ctx, c.type, ps)
        push_pi_fields(ctx, field_tel, arity, gamma)
    end
  end

  defp push_pi_fields(_ctx, _ty, 0, gamma), do: gamma

  defp push_pi_fields(ctx, ty, n, gamma) when n > 0 do
    case safe_reduce(ctx, ty) do
      {:pi, _q, dom, _x, rest} ->
        push_pi_fields(ctx, rest, n - 1, ext_gamma(gamma, dom))

      _ ->
        push_unknown_binders(gamma, n)
    end
  end

  defp push_unknown_binders(gamma, 0), do: gamma

  defp push_unknown_binders(gamma, n) when n > 0,
    do: push_unknown_binders(ext_gamma(gamma, nil), n - 1)

  defp match_data_result_type(nil, _params, _idxs, _e, _p, expected), do: expected

  defp match_data_result_type(d, _params, idxs, e, p, expected) do
    case Map.get(d, :indices, []) do
      [] ->
        Subst.inst(p, e)

      [{q, x, t} | _] ->
        if length(idxs) == length(d.indices) do
          mot_fun = {:lam, q, t, x, p}
          Subst.apps_from(mot_fun, idxs ++ [e])
        else
          expected
        end
    end
  end

  defp opt_payload_type(_ctx, nil), do: nil

  defp opt_payload_type(ctx, ty) do
    case safe_reduce(ctx, ty) do
      {:word, :opt, [a]} -> a
      {:word, {:optk, :i64}, []} -> :i64
      {:word, {:optk, k}, []} when k in [:u8, :u32, :u64] -> {:word, {:ty, k}, []}
      _ -> nil
    end
  end

  defp word_result_type(op, _arg_tys, _expected) when op in [:eq, :lt, :le, true, false],
    do: {:word, :bool, []}

  defp word_result_type(:ton, _arg_tys, _expected), do: :nat
  defp word_result_type({:lit, :i64, _}, _arg_tys, _expected), do: :i64
  defp word_result_type({:lit, k, _}, _arg_tys, _expected), do: {:word, {:ty, k}, []}
  defp word_result_type({:of, :i64}, _arg_tys, _expected), do: :i64
  defp word_result_type({:of, k}, _arg_tys, _expected), do: {:word, {:ty, k}, []}
  defp word_result_type({:cast, :i64}, _arg_tys, _expected), do: :i64
  defp word_result_type({:cast, k}, _arg_tys, _expected), do: {:word, {:ty, k}, []}

  defp word_result_type(op, [t0 | _], _expected) when op in [:cadd, :csub, :cmul, :div, :rem],
    do: if(t0 != nil, do: {:word, :opt, [t0]}, else: nil)

  defp word_result_type(op, [t0 | _], _expected)
       when op in [:add, :sub, :mul, :and, :or, :xor, :not, :shl, :shr],
       do: t0

  defp word_result_type(:none, _arg_tys, expected), do: expected
  defp word_result_type(_op, _arg_tys, expected), do: expected

  defp fold_fun_ty(ty) do
    u8 = {:word, {:ty, :u8}, []}
    ty1 = Subst.wk(ty)
    ty2 = Subst.wk(ty1)
    ty3 = Subst.wk(ty2)
    {:pi, :affine, u8, "_", {:pi, :affine, :slice, "_", {:pi, :affine, ty2, "_", ty3}}}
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
