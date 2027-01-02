defmodule Muro.Emit.QuotientRaw do
  @moduledoc false

  # Per-backend post-erasure reachability for Form B `quotient_raw: true`
  # data declarations.
  #
  # Backends that emit or validate `data` declarations call `prune/2` after
  # their own grade erasure and IR elaboration. A `quotient_raw` carrier is
  # kept whenever it (or one of its constructors) is reachable from:
  #
  #   1. the backend's post-erasure elaborated IR `funs` (or, when `funs` is
  #      unavailable such as open-param glossaries, live `run` bodies),
  #   2. live (non-erased) parameter and return types of `run` and `param : run`
  #      declarations (reducing only closed type subterms with `Muro.Check.reduce/3`
  #      and otherwise using simple syntactic reachability through `spec` defs),
  #   3. live constructor fields and `Type`-kinded arguments of non-`quotient_raw`
  #      `data` declarations, and
  #   4. structured protocol and `repr` declarations (`session`, `choreography`,
  #      `talk`, `family`, `repr`, `conform`, `read`, `prefix`, etc.).
  #
  # When uncertain (for example, an open stuck `spec` family or an IR fallback),
  # definitions are retained rather than dropped.

  alias Muro.{Ast, Check, Grade, IR, Prelude}

  @doc "True when `book` contains at least one Form B `quotient_raw` data declaration."
  def any_raw?(book) when is_list(book) do
    Enum.any?(book, &(Map.get(&1, :quotient_raw) == true))
  end

  @doc "True for ordinary user `data` declarations (excluding Form B `quotient_raw`)."
  def user_data?(decl) when is_map(decl) do
    Map.get(decl, :kind) == :data and Map.get(decl, :quotient_raw) != true
  end

  def user_data?(_), do: false

  @doc """
  Elaborate `book` with `ir_opts` when possible and prune unused `quotient_raw`
  data declarations. Used by callers (such as `Rust.glossary/1`) that do not
  already hold elaborated `funs`. Falls back to conservative body reachability
  when `book` has open `param`s or elaboration fails.
  """
  def prune_for_ir(book, ir_opts \\ []) when is_list(book) and is_list(ir_opts) do
    if any_raw?(book) do
      if Enum.any?(book, &(Map.get(&1, :kind) == :param)) do
        prune(book, funs: :none)
      else
        case IR.elaborate(book, ir_opts) do
          {:ok, funs} -> prune(book, funs: funs)
          {:error, _} -> prune(book, funs: :none)
        end
      end
    else
      book
    end
  end

  @doc """
  Drop `quotient_raw: true` data declarations that are unreachable from what
  the calling backend actually consumes.

  Options:
    * `:funs` - post-erasure IR functions from `Muro.IR.elaborate/2`, or `:none`
      to fall back to walking `run` bodies directly (default `:none`)
    * `:erased_qty` - `:exact` (default, matches `Grade.erase_book/1` and
      Haskell's `keep_linear/1`) or `:kernel` (matches Bend, which keeps
      `{:grade, 0, _}` binders erased)
  """
  def prune(book, opts \\ []) when is_list(book) and is_list(opts) do
    if any_raw?(book) do
      funs = Keyword.get(opts, :funs, :none)
      erased_qty = Keyword.get(opts, :erased_qty, :exact)
      retained = retained_raw_names(book, funs, erased_qty)

      Enum.reject(book, fn
        %{kind: :data, quotient_raw: true, name: name} ->
          not MapSet.member?(retained, name)

        _ ->
          false
      end)
    else
      book
    end
  end

  defp retained_raw_names(book, funs, erased_qty) do
    raw_map =
      for %{kind: :data, quotient_raw: true, name: name} = d <- book, into: %{}, do: {name, d}

    ctor_to_raw =
      for {raw_name, %{ctors: ctors}} <- raw_map,
          %{name: cname} <- ctors,
          into: %{},
          do: {cname, raw_name}

    {db_book, book_scope} = build_db_context(book)

    data_arg_kinds =
      for %{kind: :data, name: name} = d <- book, into: %{} do
        {name, data_slot_type_kinds(d)}
      end

    spec_db_bodies = build_spec_db_bodies(book, book_scope)

    ctx = %{
      db_book: db_book,
      book_scope: book_scope,
      fuel: Check.default_fuel(),
      erased_qty: erased_qty,
      data_arg_kinds: data_arg_kinds,
      spec_db_bodies: spec_db_bodies,
      raw_map: raw_map,
      ctor_to_raw: ctor_to_raw
    }

    seed =
      MapSet.new()
      |> seed_ir_or_bodies(ctx, book, funs)
      |> seed_declarations(ctx, book)

    close_reachability(ctx, seed, MapSet.new(), MapSet.new())
  end

  defp build_db_context(book) do
    scope = Prelude.for_check(book)

    case Ast.book_to_db(scope, params: :open) do
      {:ok, db_book} -> {db_book, Ast.book_scope(scope)}
      {:error, _} -> {nil, nil}
    end
  end

  defp build_spec_db_bodies(book, book_scope) do
    Enum.reduce(book, %{}, fn d, acc ->
      if Map.get(d, :kind, :def) == :def and Map.get(d, :mode) == :spec and
           is_binary(Map.get(d, :name)) and Map.has_key?(d, :body) and
           not Map.has_key?(acc, d.name) do
        case to_db_term(d.body, [], book_scope) do
          {:ok, db_body} -> Map.put(acc, d.name, db_body)
          :error -> acc
        end
      else
        acc
      end
    end)
  end

  defp data_slot_type_kinds(d) do
    slots = Map.get(d, :params, []) ++ Map.get(d, :indices, [])

    Enum.map(slots, fn
      {_q, _x, ty} -> named_type_kind?(ty)
      _ -> true
    end)
  end

  defp named_type_kind?(:typ), do: true
  defp named_type_kind?({:ann, t, _}), do: named_type_kind?(t)
  defp named_type_kind?({:pi, _q, _a, _x, cod}), do: named_type_kind?(cod)
  defp named_type_kind?(_), do: false

  # -- Seeding ---------------------------------------------------------------

  defp seed_ir_or_bodies(acc, _ctx, _book, funs) when is_list(funs) do
    collect_ir(funs, acc)
  end

  defp seed_ir_or_bodies(acc, ctx, book, :none) do
    Enum.reduce(book, acc, fn d, a ->
      if Map.get(d, :kind, :def) == :def and Map.get(d, :mode) == :run and Map.has_key?(d, :body) do
        case to_db_term(d.body, [], ctx.book_scope) do
          {:ok, db_body} -> walk_fallback_body(ctx, db_body, a)
          :error -> collect_named_conservative(d.body, a)
        end
      else
        a
      end
    end)
  end

  defp collect_ir({:con, "Atom", _cname, args}, acc) when is_list(args) do
    Enum.reduce(args, acc, &collect_ir/2)
  end

  defp collect_ir({:con, dname, cname, args}, acc)
       when is_binary(dname) and is_binary(cname) and is_list(args) do
    acc = acc |> MapSet.put(dname) |> MapSet.put(cname)
    Enum.reduce(args, acc, &collect_ir/2)
  end

  defp collect_ir({:data, name}, acc) when is_binary(name), do: MapSet.put(acc, name)

  defp collect_ir({:data, name, args}, acc) when is_binary(name) and is_list(args) do
    Enum.reduce(args, MapSet.put(acc, name), &collect_ir/2)
  end

  defp collect_ir(t, acc) when is_tuple(t),
    do: Enum.reduce(Tuple.to_list(t), acc, &collect_ir/2)

  defp collect_ir(t, acc) when is_list(t),
    do: Enum.reduce(t, acc, &collect_ir/2)

  defp collect_ir(t, acc) when is_map(t),
    do: Enum.reduce(Map.values(t), acc, &collect_ir/2)

  defp collect_ir(_other, acc), do: acc

  defp seed_declarations(acc, ctx, book) do
    Enum.reduce(book, acc, fn d, a -> seed_decl(ctx, d, a) end)
  end

  defp seed_decl(ctx, d, acc) do
    case Map.get(d, :kind, :def) do
      :def ->
        if Map.get(d, :mode) == :run and Map.has_key?(d, :type) do
          walk_named_live_type(ctx, d.type, [], acc)
        else
          acc
        end

      :param ->
        if Map.get(d, :mode) == :run and Map.has_key?(d, :type) do
          walk_named_live_type(ctx, d.type, [], acc)
        else
          acc
        end

      :data ->
        if Map.get(d, :quotient_raw) == true do
          acc
        else
          walk_data_decl(ctx, d, acc)
        end

      :repr ->
        acc = MapSet.put(acc, d.name)
        walk_repr_shape(d.body, acc)

      :session ->
        bound = MapSet.new(Map.get(d, :params, []))
        walk_session_proto(d.proto, bound, acc)

      :choreography ->
        walk_choreo(d.body, acc)

      :talk ->
        walk_talk(d.body, acc)

      :family ->
        case Map.get(d, :key) do
          key when is_binary(key) -> MapSet.put(acc, key)
          nil -> acc
        end

      k when k in [:conform, :read] ->
        walk_proc(Map.get(d, :proc), MapSet.new(), acc)

      :prefix ->
        walk_prefix_moves(Map.get(d, :moves, []), acc)

      k
      when k in [
             :axiom,
             :doc,
             :import,
             :endpoint,
             :meet,
             :temporal,
             :contract,
             :place,
             :scheme,
             :move,
             :seat,
             :link,
             :relay
           ] ->
        acc

      other ->
        raise ArgumentError,
              "Muro.Emit.QuotientRaw: unhandled declaration kind #{inspect(other)}"
    end
  end

  # -- Transitive closure ----------------------------------------------------

  defp close_reachability(ctx, reached, visited, retained) do
    frontier = MapSet.difference(reached, visited)

    if MapSet.size(frontier) == 0 do
      retained
    else
      {next_reached, next_retained} =
        Enum.reduce(frontier, {reached, retained}, fn name, {r_acc, ret_acc} ->
          r_acc =
            case Map.fetch(ctx.spec_db_bodies, name) do
              {:ok, db_body} -> walk_live_type(ctx, db_body, r_acc, 0)
              :error -> r_acc
            end

          raw_name =
            cond do
              Map.has_key?(ctx.raw_map, name) -> name
              Map.has_key?(ctx.ctor_to_raw, name) -> Map.fetch!(ctx.ctor_to_raw, name)
              true -> nil
            end

          if raw_name != nil and not MapSet.member?(ret_acc, raw_name) do
            raw_decl = Map.fetch!(ctx.raw_map, raw_name)
            r_acc = walk_data_decl(ctx, raw_decl, MapSet.put(r_acc, raw_name))
            {r_acc, MapSet.put(ret_acc, raw_name)}
          else
            {r_acc, ret_acc}
          end
        end)

      close_reachability(ctx, next_reached, MapSet.union(visited, frontier), next_retained)
    end
  end

  # -- Data declarations -----------------------------------------------------

  defp walk_data_decl(ctx, %{params: params, ctors: ctors}, acc) do
    param_env = params |> Enum.map(&elem(&1, 1)) |> Enum.reverse()

    Enum.reduce(ctors, acc, fn %{type: ty}, a ->
      case to_db_term(ty, param_env, ctx.book_scope) do
        {:ok, db_ty} -> walk_ctor_fields(ctx, db_ty, a)
        :error -> collect_named_conservative(ty, a)
      end
    end)
  end

  defp walk_ctor_fields(ctx, ty, acc), do: walk_ctor_fields(ctx, ty, acc, 32)

  defp walk_ctor_fields(ctx, ty, acc, budget) do
    {ty, budget1} = maybe_reduce_closed(ctx, ty, budget)

    case ty do
      {:pi, q, dom, _x, rest} ->
        acc = if erased?(q, ctx.erased_qty), do: acc, else: walk_live_type(ctx, dom, acc, budget1)
        walk_ctor_fields(ctx, rest, acc, budget1)

      target ->
        walk_live_type(ctx, target, acc, budget1)
    end
  end

  # -- Live-type walker (simple reachability + closed kernel WHNF) -----------

  defp walk_named_live_type(ctx, ty, env, acc) do
    case to_db_term(ty, env, ctx.book_scope) do
      {:ok, db_ty} -> walk_live_type(ctx, db_ty, acc, 32)
      :error -> collect_named_conservative(ty, acc)
    end
  end

  defp walk_live_type(ctx, term, acc, budget) do
    {term, budget1} = maybe_reduce_closed(ctx, term, budget)

    case term do
      {:pi, q, dom, _x, cod} ->
        acc = if erased?(q, ctx.erased_qty), do: acc, else: walk_live_type(ctx, dom, acc, budget1)
        walk_live_type(ctx, cod, acc, budget1)

      {:lam, _q, _dom, _x, body} ->
        walk_live_type(ctx, body, acc, 0)

      {:idt, _, _, _} ->
        acc

      {:pathp, _, _, _, _} ->
        acc

      {:quot, _, _} ->
        acc

      {:trunc, _} ->
        acc

      {:bisim, _, _} ->
        acc

      {:ann, e, _ty} ->
        walk_live_type(ctx, e, acc, budget1)

      {:rwt, _eq, _p, t} ->
        walk_live_type(ctx, t, acc, budget1)

      {:prod, a, b} ->
        acc
        |> then(&walk_live_type(ctx, a, &1, budget1))
        |> then(&walk_live_type(ctx, b, &1, budget1))

      {:word, :opt, [a]} ->
        walk_live_type(ctx, a, acc, budget1)

      {:bufty, a} ->
        walk_live_type(ctx, a, acc, budget1)

      {:app, _, _} = app ->
        {head, args} = peel_apps(app, [])

        case head do
          {:def, dname} when is_map_key(ctx.data_arg_kinds, dname) ->
            kinds = Map.fetch!(ctx.data_arg_kinds, dname)
            acc = MapSet.put(acc, dname)

            args
            |> Enum.with_index()
            |> Enum.reduce(acc, fn {arg, idx}, a ->
              if Enum.at(kinds, idx, true), do: walk_live_type(ctx, arg, a, budget1), else: a
            end)

          _ ->
            acc = walk_live_type(ctx, head, acc, 0)
            Enum.reduce(args, acc, &walk_live_type(ctx, &1, &2, 0))
        end

      {:def, name} when is_binary(name) ->
        MapSet.put(acc, name)

      {:mdata, e, _p, bs} ->
        acc = walk_live_type(ctx, e, acc, 0)

        Enum.reduce(bs, acc, fn {cname, _arity, b}, a ->
          walk_live_type(ctx, b, MapSet.put(a, cname), 0)
        end)

      {tag, e, _p, bs} when tag in [:mwbool, :mopt] ->
        acc = walk_live_type(ctx, e, acc, 0)
        Enum.reduce(bs, acc, fn {_cname, _arity, b}, a -> walk_live_type(ctx, b, a, 0) end)

      {:mnat, e, _p, z, s} ->
        acc
        |> then(&walk_live_type(ctx, e, &1, 0))
        |> then(&walk_live_type(ctx, z, &1, 0))
        |> then(&walk_live_type(ctx, s, &1, 0))

      {:munit, e, _p, u} ->
        acc
        |> then(&walk_live_type(ctx, e, &1, 0))
        |> then(&walk_live_type(ctx, u, &1, 0))

      {:memp, e, _p} ->
        walk_live_type(ctx, e, acc, 0)

      {:matom, e, _p, bs} ->
        acc = walk_live_type(ctx, e, acc, 0)
        Enum.reduce(bs, acc, fn {_name, b}, a -> walk_live_type(ctx, b, a, 0) end)

      {:letp, e, t} ->
        acc
        |> then(&walk_live_type(ctx, e, &1, 0))
        |> then(&walk_live_type(ctx, t, &1, 0))

      {:atom, _} ->
        acc

      {:slit, _} ->
        acc

      {:blit, _} ->
        acc

      {:buflit, _, _} ->
        acc

      {:hole, _} ->
        acc

      t when is_tuple(t) ->
        Enum.reduce(Tuple.to_list(t), acc, &walk_live_type(ctx, &1, &2, 0))

      t when is_list(t) ->
        Enum.reduce(t, acc, &walk_live_type(ctx, &1, &2, 0))

      _ ->
        acc
    end
  end

  # Conservative body walker used only when IR `funs` are not available.
  defp walk_fallback_body(ctx, term, acc) do
    case term do
      {:lam, _q, _dom, _x, body} ->
        walk_fallback_body(ctx, body, acc)

      {:pi, q, dom, _x, cod} ->
        acc = if erased?(q, ctx.erased_qty), do: acc, else: walk_live_type(ctx, dom, acc, 0)
        walk_live_type(ctx, cod, acc, 0)

      {:ann, e, _ty} ->
        walk_fallback_body(ctx, e, acc)

      {:rwt, _eq, _p, t} ->
        walk_fallback_body(ctx, t, acc)

      {:def, name} when is_binary(name) ->
        MapSet.put(acc, name)

      {:mdata, e, _p, bs} ->
        acc = walk_fallback_body(ctx, e, acc)

        Enum.reduce(bs, acc, fn {cname, _arity, b}, a ->
          walk_fallback_body(ctx, b, MapSet.put(a, cname))
        end)

      {tag, e, _p, bs} when tag in [:mwbool, :mopt] ->
        acc = walk_fallback_body(ctx, e, acc)
        Enum.reduce(bs, acc, fn {_cname, _arity, b}, a -> walk_fallback_body(ctx, b, a) end)

      {:mnat, e, _p, z, s} ->
        acc
        |> then(&walk_fallback_body(ctx, e, &1))
        |> then(&walk_fallback_body(ctx, z, &1))
        |> then(&walk_fallback_body(ctx, s, &1))

      {:munit, e, _p, u} ->
        acc
        |> then(&walk_fallback_body(ctx, e, &1))
        |> then(&walk_fallback_body(ctx, u, &1))

      {:memp, e, _p} ->
        walk_fallback_body(ctx, e, acc)

      {:matom, e, _p, bs} ->
        acc = walk_fallback_body(ctx, e, acc)
        Enum.reduce(bs, acc, fn {_name, b}, a -> walk_fallback_body(ctx, b, a) end)

      {:letp, e, t} ->
        acc
        |> then(&walk_fallback_body(ctx, e, &1))
        |> then(&walk_fallback_body(ctx, t, &1))

      {:atom, _} ->
        acc

      {:slit, _} ->
        acc

      {:blit, _} ->
        acc

      {:buflit, _, _} ->
        acc

      {:hole, _} ->
        acc

      t when is_tuple(t) ->
        Enum.reduce(Tuple.to_list(t), acc, &walk_fallback_body(ctx, &1, &2))

      t when is_list(t) ->
        Enum.reduce(t, acc, &walk_fallback_body(ctx, &1, &2))

      _ ->
        acc
    end
  end

  # When `Ast.to_db/3` fails on a term, keep every identifier mentioned anywhere
  # so we never drop a needed `quotient_raw`.
  defp collect_named_conservative({:var, n}, acc) when is_binary(n), do: MapSet.put(acc, n)
  defp collect_named_conservative({:def, n}, acc) when is_binary(n), do: MapSet.put(acc, n)
  defp collect_named_conservative({:atom, _}, acc), do: acc
  defp collect_named_conservative({:slit, _}, acc), do: acc
  defp collect_named_conservative({:blit, _}, acc), do: acc

  defp collect_named_conservative({:mdata, e, _x, p, bs}, acc) do
    acc = collect_named_conservative(p, collect_named_conservative(e, acc))

    Enum.reduce(bs, acc, fn {cname, _binders, b}, a ->
      collect_named_conservative(b, MapSet.put(a, cname))
    end)
  end

  defp collect_named_conservative(t, acc) when is_tuple(t),
    do: Enum.reduce(Tuple.to_list(t), acc, &collect_named_conservative/2)

  defp collect_named_conservative(t, acc) when is_list(t),
    do: Enum.reduce(t, acc, &collect_named_conservative/2)

  defp collect_named_conservative(_, acc), do: acc

  defp maybe_reduce_closed(%{db_book: nil}, term, budget), do: {term, budget}
  defp maybe_reduce_closed(_ctx, term, budget) when budget <= 0, do: {term, 0}

  defp maybe_reduce_closed(%{db_book: db_book, fuel: fuel}, term, budget) do
    if closed_db?(term, 0) do
      case Check.reduce(db_book, term, fuel) do
        {:ok, reduced} when reduced != term -> {reduced, budget - 1}
        {:ok, _same} -> {term, budget}
        {:error, _} -> {term, budget}
      end
    else
      {term, budget}
    end
  end

  # True when no de Bruijn variable in `term` escapes `depth`.
  defp closed_db?({:var, i}, depth) when is_integer(i), do: i < depth

  defp closed_db?({:pi, _q, a, _x, b}, depth),
    do: closed_db?(a, depth) and closed_db?(b, depth + 1)

  defp closed_db?({:lam, _q, a, _x, b}, depth),
    do: closed_db?(a, depth) and closed_db?(b, depth + 1)

  defp closed_db?({:plam, _x, t}, depth), do: closed_db?(t, depth + 1)

  defp closed_db?({:pathp, _x, ty, a, b}, depth),
    do: closed_db?(ty, depth + 1) and closed_db?(a, depth) and closed_db?(b, depth)

  defp closed_db?({:coe, r, s, _i, a, e}, depth),
    do:
      closed_db?(r, depth) and closed_db?(s, depth) and closed_db?(a, depth + 1) and
        closed_db?(e, depth)

  defp closed_db?({:hcom, r, s, _j, a, x, _k0, u0, _k1, u1, _jc, c}, depth) do
    closed_db?(r, depth) and closed_db?(s, depth) and closed_db?(a, depth + 1) and
      closed_db?(x, depth) and closed_db?(u0, depth + 1) and closed_db?(u1, depth + 1) and
      closed_db?(c, depth + 1)
  end

  defp closed_db?({:nu, f}, depth), do: closed_db?(f, depth + 1)
  defp closed_db?({:letp, e, t}, depth), do: closed_db?(e, depth) and closed_db?(t, depth + 2)

  defp closed_db?({:rwt, eq, p, t}, depth),
    do: closed_db?(eq, depth) and closed_db?(p, depth + 1) and closed_db?(t, depth)

  defp closed_db?({:mnat, e, p, z, s}, depth),
    do:
      closed_db?(e, depth) and closed_db?(p, depth + 1) and closed_db?(z, depth) and
        closed_db?(s, depth + 1)

  defp closed_db?({:munit, e, p, u}, depth),
    do: closed_db?(e, depth) and closed_db?(p, depth + 1) and closed_db?(u, depth)

  defp closed_db?({:memp, e, p}, depth), do: closed_db?(e, depth) and closed_db?(p, depth + 1)

  defp closed_db?({:matom, e, p, bs}, depth) do
    closed_db?(e, depth) and closed_db?(p, depth + 1) and
      Enum.all?(bs, fn {_n, b} -> closed_db?(b, depth) end)
  end

  defp closed_db?({tag, e, p, bs}, depth) when tag in [:mdata, :mwbool, :mopt] do
    closed_db?(e, depth) and closed_db?(p, depth + 1) and
      Enum.all?(bs, fn {_c, arity, b} -> closed_db?(b, depth + arity) end)
  end

  defp closed_db?(t, depth) when is_tuple(t),
    do: Enum.all?(Tuple.to_list(t), &closed_db?(&1, depth))

  defp closed_db?(t, depth) when is_list(t),
    do: Enum.all?(t, &closed_db?(&1, depth))

  defp closed_db?(_other, _depth), do: true

  defp peel_apps({:app, f, a}, args), do: peel_apps(f, [a | args])
  defp peel_apps(head, args), do: {head, args}

  defp erased?(q, :exact), do: q == :erased
  defp erased?(q, :kernel), do: Grade.kernel_qty(q) == :erased

  defp to_db_term(_term, _env, nil), do: :error

  defp to_db_term(term, env, scope) do
    case Ast.to_db(term, env, scope) do
      {:ok, db} -> {:ok, db}
      {:error, _} -> :error
    end
  end

  # -- Structured protocol and repr walkers ----------------------------------
  # Walk only type/payload/constructor AST positions, never role names,
  # message labels, host map keys, string/atom literals, or docs.

  defp walk_repr_shape({:ref, name}, acc) when is_binary(name), do: MapSet.put(acc, name)

  defp walk_repr_shape({tag, inner}, acc) when tag in [:list, :optional, :nullable, :signed],
    do: walk_repr_shape(inner, acc)

  defp walk_repr_shape({:else, inner, {:ctor, cname}}, acc) when is_binary(cname),
    do: walk_repr_shape(inner, MapSet.put(acc, cname))

  defp walk_repr_shape({:else, inner, {:numeral, _}}, acc),
    do: walk_repr_shape(inner, acc)

  defp walk_repr_shape({:tuple, shapes}, acc) when is_list(shapes),
    do: Enum.reduce(shapes, acc, &walk_repr_shape/2)

  defp walk_repr_shape({:map, _open?, entries}, acc) when is_list(entries),
    do: Enum.reduce(entries, acc, fn {_key, shape}, a -> walk_repr_shape(shape, a) end)

  defp walk_repr_shape({:map_of, k, v}, acc),
    do: walk_repr_shape(v, walk_repr_shape(k, acc))

  defp walk_repr_shape({:choice, variants}, acc) when is_list(variants),
    do: Enum.reduce(variants, acc, fn {_cname, shape}, a -> walk_repr_shape(shape, a) end)

  defp walk_repr_shape(shape, acc)
       when shape in [
              {:boolean},
              {:text},
              {:integer},
              {:integer_string},
              {:timestamp},
              {:timestamp_minutes},
              {:interned},
              {nil}
            ],
       do: acc

  defp walk_repr_shape({tag, _}, acc)
       when tag in [:integer, :integer_string, :atom, :string],
       do: acc

  defp walk_repr_shape({tag, _, _}, acc)
       when tag in [:decimal, :decimal_rounded, :decimal_string],
       do: acc

  defp walk_repr_shape(other, _acc) do
    raise ArgumentError, "Muro.Emit.QuotientRaw: unhandled repr shape #{inspect(other)}"
  end

  defp walk_session_proto(:end, _bound, acc), do: acc
  defp walk_session_proto({:dual, ref}, _bound, acc) when is_binary(ref), do: acc
  defp walk_session_proto({:dual, ref}, bound, acc), do: walk_session_proto(ref, bound, acc)
  defp walk_session_proto({:seen, _p, _q, _talk}, _bound, acc), do: acc
  defp walk_session_proto({:svar, _x}, _bound, acc), do: acc

  defp walk_session_proto({tag, pay, cont}, bound, acc) when tag in [:send, :recv],
    do: walk_session_proto(cont, bound, walk_pay(pay, acc))

  defp walk_session_proto({tag, x, pay, cont}, bound, acc) when tag in [:dsend, :drecv],
    do: walk_session_proto(cont, put_binder(bound, x), walk_pay(pay, acc))

  defp walk_session_proto({tag, x, _e, cont}, bound, acc) when tag in [:esend, :erecv],
    do: walk_session_proto(cont, put_binder(bound, x), acc)

  defp walk_session_proto({tag, x, s, t}, bound, acc) when tag in [:isend, :irecv] do
    bound1 = put_binder(bound, x)
    walk_session_proto(t, bound1, walk_session_proto(s, bound1, acc))
  end

  defp walk_session_proto({tag, s, t}, bound, acc) when tag in [:choose, :branch],
    do: walk_session_proto(t, bound, walk_session_proto(s, bound, acc))

  defp walk_session_proto({:rec, _x, body}, bound, acc),
    do: walk_session_proto(body, bound, acc)

  defp walk_session_proto({tag, _target, args}, bound, acc)
       when tag in [:sess, :sjump] and is_list(args),
       do: Enum.reduce(args, acc, &walk_sexpr(&1, bound, &2))

  defp walk_session_proto({:case, scrut, arms}, bound, acc) when is_list(arms) do
    acc = walk_case_scrut(scrut, bound, acc)

    Enum.reduce(arms, acc, fn {label, proto}, a ->
      a = if is_binary(label), do: MapSet.put(a, label), else: a
      walk_session_proto(proto, bound, a)
    end)
  end

  defp walk_session_proto(other, _bound, _acc) do
    raise ArgumentError, "Muro.Emit.QuotientRaw: unhandled session protocol #{inspect(other)}"
  end

  defp walk_case_scrut({:name, var}, bound, acc), do: walk_case_var(var, bound, acc)

  defp walk_case_scrut({:run, fname, var}, bound, acc) when is_binary(fname) do
    walk_case_var(var, bound, MapSet.put(acc, fname))
  end

  defp walk_case_scrut({:run, fname, var, extra}, bound, acc)
       when is_binary(fname) and is_list(extra) do
    acc = Enum.reduce(extra, MapSet.put(acc, fname), &walk_case_var(&1, bound, &2))
    walk_case_var(var, bound, acc)
  end

  defp walk_case_scrut(other, _bound, _acc) do
    raise ArgumentError, "Muro.Emit.QuotientRaw: unhandled case scrutinee #{inspect(other)}"
  end

  defp walk_case_var(name, bound, acc) when is_atom(name) do
    if MapSet.member?(bound, name), do: acc, else: MapSet.put(acc, Atom.to_string(name))
  end

  defp walk_case_var(name, bound, acc) when is_binary(name) do
    if MapSet.member?(bound, name), do: acc, else: MapSet.put(acc, name)
  end

  defp walk_case_var(other, _bound, _acc) do
    raise ArgumentError,
          "Muro.Emit.QuotientRaw: unhandled case scrutinee variable #{inspect(other)}"
  end

  defp walk_sexpr({:lit, _}, _bound, acc), do: acc
  defp walk_sexpr({:suc, arg}, bound, acc), do: walk_sexpr(arg, bound, acc)

  defp walk_sexpr({:var, name}, bound, acc) when is_atom(name) do
    if MapSet.member?(bound, name), do: acc, else: MapSet.put(acc, Atom.to_string(name))
  end

  defp walk_sexpr({:con, name, args}, bound, acc) when is_binary(name) and is_list(args) do
    Enum.reduce(args, MapSet.put(acc, name), &walk_sexpr(&1, bound, &2))
  end

  defp walk_sexpr(other, _bound, _acc) do
    raise ArgumentError, "Muro.Emit.QuotientRaw: unhandled session argument #{inspect(other)}"
  end

  defp walk_choreo(:end, acc), do: acc

  defp walk_choreo({:comm, _a, _b, _label, pay, cont}, acc),
    do: walk_choreo(cont, walk_pay(pay, acc))

  defp walk_choreo({:choice, _p, branches}, acc) when is_list(branches),
    do: Enum.reduce(branches, acc, fn {_label, cont}, a -> walk_choreo(cont, a) end)

  defp walk_choreo(other, _acc) do
    raise ArgumentError, "Muro.Emit.QuotientRaw: unhandled choreography node #{inspect(other)}"
  end

  defp walk_talk(:over, acc), do: acc
  defp walk_talk({:ref, _name}, acc), do: acc

  defp walk_talk({:say, _a, _b, pay, cont}, acc),
    do: walk_talk(cont, walk_pay(pay, acc))

  defp walk_talk({:offer, _a, _b, t0, t1}, acc),
    do: walk_talk(t1, walk_talk(t0, acc))

  defp walk_talk(other, _acc) do
    raise ArgumentError, "Muro.Emit.QuotientRaw: unhandled talk node #{inspect(other)}"
  end

  defp walk_pay(pay, acc) when pay in [:nat, :bit, :unit, :unknown], do: acc
  defp walk_pay({:bnat, _}, acc), do: acc
  defp walk_pay({:pair, a, b}, acc), do: walk_pay(b, walk_pay(a, acc))
  defp walk_pay({:vec, elem, _len}, acc), do: walk_pay(elem, acc)

  defp walk_pay({:rec, fields}, acc) when is_list(fields),
    do: Enum.reduce(fields, acc, fn {_fname, fty}, a -> walk_pay(fty, a) end)

  defp walk_pay({:dat, name, args}, acc) when is_binary(name) and is_list(args),
    do: Enum.reduce(args, MapSet.put(acc, name), &walk_pay/2)

  defp walk_pay(other, _acc) do
    raise ArgumentError, "Muro.Emit.QuotientRaw: unhandled payload type #{inspect(other)}"
  end

  defp walk_proc(nil, _bound, acc), do: acc
  defp walk_proc(p, _bound, acc) when p in [:done, :stop], do: acc
  defp walk_proc({:call, _name}, _bound, acc), do: acc

  defp walk_proc({:put, pay, pval, cont}, bound, acc) do
    acc = acc |> then(&walk_pay(pay, &1)) |> then(&walk_pval(pval, bound, &1))
    walk_proc(cont, bound, acc)
  end

  defp walk_proc({:get, pay, binder, cont}, bound, acc) do
    walk_proc(cont, put_binder(bound, binder), walk_pay(pay, acc))
  end

  defp walk_proc({:iget, binder, p, q}, bound, acc) do
    bound1 = put_binder(bound, binder)
    walk_proc(q, bound1, walk_proc(p, bound1, acc))
  end

  defp walk_proc({tag, p}, bound, acc) when tag in [:pick0, :pick1],
    do: walk_proc(p, bound, acc)

  defp walk_proc({:cover, p, q}, bound, acc),
    do: walk_proc(q, bound, walk_proc(p, bound, acc))

  defp walk_proc({:rec, _x, body}, bound, acc),
    do: walk_proc(body, bound, acc)

  defp walk_proc({:on_fail, recv, reason, arm}, bound, acc) do
    acc = walk_proc(recv, bound, acc)

    case reason do
      {pay, binder} -> walk_proc(arm, put_binder(bound, binder), walk_pay(pay, acc))
      nil -> walk_proc(arm, bound, acc)
    end
  end

  defp walk_proc({:match, _var, arms}, bound, acc) when is_list(arms) do
    Enum.reduce(arms, acc, fn
      {:arm, cname, binders, body}, a ->
        bound1 = Enum.reduce(binders, bound, &put_binder(&2, &1))
        a = if is_binary(cname), do: MapSet.put(a, cname), else: a
        walk_proc(body, bound1, a)

      {:prod, {:pair, bs}, body}, a ->
        bound1 = Enum.reduce(bs, bound, &put_binder(&2, &1))
        walk_proc(body, bound1, a)

      {:prod, {:rec, bs}, body}, a ->
        bound1 = Enum.reduce(bs, bound, fn {_f, x}, b -> put_binder(b, x) end)
        walk_proc(body, bound1, a)

      body, a ->
        walk_proc(body, bound, a)
    end)
  end

  defp walk_proc(other, _bound, _acc) do
    raise ArgumentError, "Muro.Emit.QuotientRaw: unhandled process node #{inspect(other)}"
  end

  defp walk_pval(v, _bound, acc) when v in [:tt, :b0, :b1], do: acc
  defp walk_pval({:nat, _}, _bound, acc), do: acc
  defp walk_pval({:tup, a, b}, bound, acc), do: walk_pval(b, bound, walk_pval(a, bound, acc))

  defp walk_pval({:rec, fields}, bound, acc) when is_list(fields),
    do: Enum.reduce(fields, acc, fn {_fname, val}, a -> walk_pval(val, bound, a) end)

  defp walk_pval({:rep, ix, elem}, bound, acc),
    do: walk_pval(elem, bound, walk_pval(ix, bound, acc))

  defp walk_pval({:con, name, args}, bound, acc) when is_binary(name) and is_list(args),
    do: Enum.reduce(args, MapSet.put(acc, name), &walk_pval(&1, bound, &2))

  defp walk_pval({:var, name}, bound, acc) when is_atom(name) do
    if MapSet.member?(bound, name), do: acc, else: MapSet.put(acc, Atom.to_string(name))
  end

  defp walk_pval(other, _bound, _acc) do
    raise ArgumentError, "Muro.Emit.QuotientRaw: unhandled process value #{inspect(other)}"
  end

  defp walk_prefix_moves(moves, acc) when is_list(moves) do
    Enum.reduce(moves, acc, fn
      {:global, :msg, {_a, _b, _label, pay}, _loc}, a ->
        walk_pay(pay, a)

      {:global, :pick, {_p, _label}, _loc}, a ->
        a

      {_dir, :pick, _b, _loc}, a ->
        a

      {_dir, :data, pval, _loc}, a ->
        walk_pval(pval, MapSet.new(), a)

      other, _a ->
        raise ArgumentError, "Muro.Emit.QuotientRaw: unhandled prefix move #{inspect(other)}"
    end)
  end

  defp put_binder(bound, b) when is_atom(b) and b != :_, do: MapSet.put(bound, b)
  defp put_binder(bound, _), do: bound
end
