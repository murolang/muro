defmodule Muro.Prelude do
  @moduledoc """
  The book `Muro.check_file/2` puts in scope behind the file.

  A name the file defines replaces the prelude definition of that name.
  A prelude definition that refers to a replaced name is dropped too, so
  `plus_suc` is not offered as a lemma about a different `plus`.

  Prelude `run` definitions are emitted only when a `run` term in the file
  calls them, and then as `defp`.
  """

  alias Muro.{Ast, Check, Grade, Parser, Subst, Word}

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
  # runtime-visible positions in `user_book`, reusing the kernel's de Bruijn
  # conversion (`Muro.Ast.book_to_db/2`), indexed lookups (`Muro.Check.lookup_*`),
  # weak-head reduction (`Muro.Check.reduce/3`), grade erasure
  # (`Muro.Grade.erase/1`, `Muro.Grade.kernel_qty/1`), substitution (`Muro.Subst`),
  # and word helpers (`Muro.Word`).
  #
  # Every declaration kind, `Ast.db` term/type constructor, word/F32 op, and
  # protocol/repr AST form is matched exhaustively so an unhandled constructor
  # raises instead of silently dropping or retaining references.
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
        ctx = %{book: db_book, fuel: Check.default_fuel(), raw_names: raw_names}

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

  defp seed_decl_mentions(ctx, d, acc) do
    case Map.get(d, :kind, :def) do
      :def ->
        case Map.get(d, :mode) do
          :run ->
            acc = live_type(ctx, d.type, [], MapSet.new(), acc)
            {_ty, acc} = live_body(ctx, d.body, [], d.type, acc)
            acc

          mode when mode in [:spec, :evidence] ->
            acc
        end

      :param ->
        case Map.get(d, :mode) do
          :run -> live_type(ctx, d.type, [], MapSet.new(), acc)
          mode when mode in [:spec, :evidence] -> acc
        end

      :axiom ->
        acc

      :data ->
        if MapSet.member?(ctx.raw_names, d.name) do
          acc
        else
          data_live_mentions(ctx, d, acc)
        end

      :repr ->
        walk_repr_decl(ctx, d, acc)

      :session ->
        bound = MapSet.new(Map.get(d, :params, []))
        walk_session_proto(ctx, d.proto, bound, acc)

      :choreography ->
        walk_choreo(ctx, d.body, acc)

      :talk ->
        walk_talk(ctx, d.body, acc)

      :family ->
        case Map.get(d, :key) do
          key when is_binary(key) -> put_known_type_name(ctx, key, acc)
          nil -> acc
        end

      k when k in [:conform, :read] ->
        walk_proc(ctx, Map.get(d, :proc), MapSet.new(), acc)

      k
      when k in [
             :endpoint,
             :meet,
             :temporal,
             :contract,
             :prefix,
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
              "Muro.Prelude: unhandled declaration kind #{inspect(other)} in Q-raw liveness"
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
            case Check.lookup_def(ctx.book, n) do
              {:ok, %{mode: :spec, body: body}} ->
                live_type(ctx, body, [], MapSet.new(), acc)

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
  # Data parameters are pushed onto `gamma` before walking the constructor's
  # field telescope so higher-kinded parameter applications retain their exact
  # kinds; value indices and return targets are erased.
  defp data_live_mentions(ctx, %{params: params, ctors: ctors}, acc) do
    np = length(params)

    Enum.reduce(ctors, acc, fn c, a ->
      {field_tel, gamma} = strip_leading_pis(ctx, c.type, np, [])
      walk_ctor_fields(ctx, field_tel, gamma, MapSet.new(), a)
    end)
  end

  defp strip_leading_pis(_ctx, ty, 0, gamma), do: {ty, gamma}

  defp strip_leading_pis(ctx, ty, n, gamma) when n > 0 do
    case safe_reduce(ctx, ty) do
      {:pi, _q, dom, _x, b} -> strip_leading_pis(ctx, b, n - 1, ext_gamma(gamma, dom))
      _ -> {ty, push_unknown_binders(gamma, n)}
    end
  end

  defp walk_ctor_fields(ctx, ty, gamma, stuck_specs, acc) do
    case safe_reduce(ctx, ty) do
      {:pi, q, dom, _x, rest} ->
        acc =
          if emit_erased_qty?(q) do
            acc
          else
            live_type(ctx, dom, gamma, stuck_specs, acc)
          end

        walk_ctor_fields(ctx, rest, ext_gamma(gamma, dom), stuck_specs, acc)

      _target ->
        acc
    end
  end

  # -- Structured protocol and repr walkers ----------------------------------
  # Walk only type/payload/constructor AST positions, never role names,
  # message labels, host map keys, string/atom literals, or docs.

  defp walk_repr_decl(ctx, %{name: name, body: body}, acc) do
    acc = put_known_type_name(ctx, name, acc)
    walk_repr_shape(ctx, body, acc)
  end

  defp walk_repr_shape(ctx, {:ref, name}, acc) when is_binary(name),
    do: put_known_type_name(ctx, name, acc)

  defp walk_repr_shape(ctx, {tag, inner}, acc)
       when tag in [:list, :optional, :nullable, :signed],
       do: walk_repr_shape(ctx, inner, acc)

  defp walk_repr_shape(ctx, {:else, inner, fallback}, acc) do
    acc = walk_repr_shape(ctx, inner, acc)

    case fallback do
      {:ctor, cname} when is_binary(cname) -> put_known_ctor_name(ctx, cname, acc)
      {:numeral, _} -> acc
    end
  end

  defp walk_repr_shape(ctx, {:tuple, shapes}, acc) when is_list(shapes),
    do: Enum.reduce(shapes, acc, &walk_repr_shape(ctx, &1, &2))

  defp walk_repr_shape(ctx, {:map, _open?, entries}, acc) when is_list(entries) do
    Enum.reduce(entries, acc, fn {_key, shape}, a -> walk_repr_shape(ctx, shape, a) end)
  end

  defp walk_repr_shape(ctx, {:map_of, key_shape, val_shape}, acc) do
    acc = walk_repr_shape(ctx, key_shape, acc)
    walk_repr_shape(ctx, val_shape, acc)
  end

  defp walk_repr_shape(ctx, {:choice, variants}, acc) when is_list(variants) do
    Enum.reduce(variants, acc, fn {_cname, shape}, a -> walk_repr_shape(ctx, shape, a) end)
  end

  defp walk_repr_shape(_ctx, shape, acc)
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

  defp walk_repr_shape(_ctx, {tag, _}, acc)
       when tag in [:integer, :integer_string, :atom, :string],
       do: acc

  defp walk_repr_shape(_ctx, {tag, _, _}, acc)
       when tag in [:decimal, :decimal_rounded, :decimal_string],
       do: acc

  defp walk_repr_shape(_ctx, other, _acc) do
    raise ArgumentError, "Muro.Prelude: unhandled repr shape #{inspect(other)}"
  end

  defp walk_session_proto(_ctx, :end, _bound, acc), do: acc
  defp walk_session_proto(_ctx, {:dual, _ref}, _bound, acc), do: acc
  defp walk_session_proto(_ctx, {:seen, _p, _q, _talk}, _bound, acc), do: acc
  defp walk_session_proto(_ctx, {:svar, _x}, _bound, acc), do: acc

  defp walk_session_proto(ctx, {tag, pay, cont}, bound, acc) when tag in [:send, :recv] do
    acc = walk_pay(ctx, pay, acc)
    walk_session_proto(ctx, cont, bound, acc)
  end

  defp walk_session_proto(ctx, {tag, x, pay, cont}, bound, acc) when tag in [:dsend, :drecv] do
    acc = walk_pay(ctx, pay, acc)
    walk_session_proto(ctx, cont, put_proc_binder(bound, x), acc)
  end

  defp walk_session_proto(ctx, {tag, x, _e, cont}, bound, acc) when tag in [:esend, :erecv] do
    walk_session_proto(ctx, cont, put_proc_binder(bound, x), acc)
  end

  defp walk_session_proto(ctx, {tag, x, s, t}, bound, acc) when tag in [:isend, :irecv] do
    bound1 = put_proc_binder(bound, x)
    acc = walk_session_proto(ctx, s, bound1, acc)
    walk_session_proto(ctx, t, bound1, acc)
  end

  defp walk_session_proto(ctx, {tag, s, t}, bound, acc) when tag in [:choose, :branch] do
    acc = walk_session_proto(ctx, s, bound, acc)
    walk_session_proto(ctx, t, bound, acc)
  end

  defp walk_session_proto(ctx, {:rec, _x, body}, bound, acc),
    do: walk_session_proto(ctx, body, bound, acc)

  defp walk_session_proto(ctx, {tag, _target, args}, bound, acc)
       when tag in [:sess, :sjump] and is_list(args) do
    Enum.reduce(args, acc, &walk_sexpr(ctx, &1, bound, &2))
  end

  defp walk_session_proto(ctx, {:case, _scrut, arms}, bound, acc) when is_list(arms) do
    Enum.reduce(arms, acc, fn {_label, proto}, a ->
      walk_session_proto(ctx, proto, bound, a)
    end)
  end

  defp walk_session_proto(_ctx, other, _bound, _acc) do
    raise ArgumentError, "Muro.Prelude: unhandled session protocol #{inspect(other)}"
  end

  defp walk_sexpr(_ctx, {:lit, _}, _bound, acc), do: acc
  defp walk_sexpr(ctx, {:suc, arg}, bound, acc), do: walk_sexpr(ctx, arg, bound, acc)

  defp walk_sexpr(ctx, {:var, name}, bound, acc) when is_atom(name) do
    if MapSet.member?(bound, name) do
      acc
    else
      put_known_ctor_name(ctx, Atom.to_string(name), acc)
    end
  end

  defp walk_sexpr(ctx, {:con, name, args}, bound, acc) when is_binary(name) and is_list(args) do
    acc = put_known_ctor_name(ctx, name, acc)
    Enum.reduce(args, acc, &walk_sexpr(ctx, &1, bound, &2))
  end

  defp walk_sexpr(_ctx, other, _bound, _acc) do
    raise ArgumentError, "Muro.Prelude: unhandled session argument #{inspect(other)}"
  end

  defp walk_choreo(_ctx, :end, acc), do: acc

  defp walk_choreo(ctx, {:comm, _a, _b, _label, pay, cont}, acc) do
    acc = walk_pay(ctx, pay, acc)
    walk_choreo(ctx, cont, acc)
  end

  defp walk_choreo(ctx, {:choice, _p, branches}, acc) when is_list(branches) do
    Enum.reduce(branches, acc, fn {_label, cont}, a -> walk_choreo(ctx, cont, a) end)
  end

  defp walk_choreo(_ctx, other, _acc) do
    raise ArgumentError, "Muro.Prelude: unhandled choreography node #{inspect(other)}"
  end

  defp walk_talk(_ctx, :over, acc), do: acc
  defp walk_talk(_ctx, {:ref, _name}, acc), do: acc

  defp walk_talk(ctx, {:say, _a, _b, pay, cont}, acc) do
    acc = walk_pay(ctx, pay, acc)
    walk_talk(ctx, cont, acc)
  end

  defp walk_talk(ctx, {:offer, _a, _b, t0, t1}, acc) do
    acc = walk_talk(ctx, t0, acc)
    walk_talk(ctx, t1, acc)
  end

  defp walk_talk(_ctx, other, _acc) do
    raise ArgumentError, "Muro.Prelude: unhandled talk node #{inspect(other)}"
  end

  defp walk_pay(_ctx, pay, acc) when pay in [:nat, :bit, :unit, :unknown], do: acc
  defp walk_pay(_ctx, {:bnat, _}, acc), do: acc

  defp walk_pay(ctx, {:pair, a, b}, acc) do
    acc = walk_pay(ctx, a, acc)
    walk_pay(ctx, b, acc)
  end

  defp walk_pay(ctx, {:vec, elem, _len}, acc), do: walk_pay(ctx, elem, acc)

  defp walk_pay(ctx, {:rec, fields}, acc) when is_list(fields) do
    Enum.reduce(fields, acc, fn {_fname, fty}, a -> walk_pay(ctx, fty, a) end)
  end

  defp walk_pay(ctx, {:dat, name, args}, acc) when is_binary(name) and is_list(args) do
    acc = put_known_type_name(ctx, name, acc)
    Enum.reduce(args, acc, &walk_pay(ctx, &1, &2))
  end

  defp walk_pay(_ctx, other, _acc) do
    raise ArgumentError, "Muro.Prelude: unhandled payload type #{inspect(other)}"
  end

  defp walk_proc(_ctx, nil, _bound, acc), do: acc
  defp walk_proc(_ctx, p, _bound, acc) when p in [:done, :stop], do: acc
  defp walk_proc(_ctx, {:call, _name}, _bound, acc), do: acc

  defp walk_proc(ctx, {:put, pay, pval, cont}, bound, acc) do
    acc = walk_pay(ctx, pay, acc)
    acc = walk_pval(ctx, pval, bound, acc)
    walk_proc(ctx, cont, bound, acc)
  end

  defp walk_proc(ctx, {:get, pay, binder, cont}, bound, acc) do
    acc = walk_pay(ctx, pay, acc)
    walk_proc(ctx, cont, put_proc_binder(bound, binder), acc)
  end

  defp walk_proc(ctx, {:iget, binder, p, q}, bound, acc) do
    bound1 = put_proc_binder(bound, binder)
    acc = walk_proc(ctx, p, bound1, acc)
    walk_proc(ctx, q, bound1, acc)
  end

  defp walk_proc(ctx, {tag, p}, bound, acc) when tag in [:pick0, :pick1],
    do: walk_proc(ctx, p, bound, acc)

  defp walk_proc(ctx, {:cover, p, q}, bound, acc) do
    acc = walk_proc(ctx, p, bound, acc)
    walk_proc(ctx, q, bound, acc)
  end

  defp walk_proc(ctx, {:rec, _x, body}, bound, acc), do: walk_proc(ctx, body, bound, acc)

  defp walk_proc(ctx, {:on_fail, recv, reason, arm}, bound, acc) do
    acc = walk_proc(ctx, recv, bound, acc)

    case reason do
      {pay, binder} ->
        acc = walk_pay(ctx, pay, acc)
        walk_proc(ctx, arm, put_proc_binder(bound, binder), acc)

      nil ->
        walk_proc(ctx, arm, bound, acc)
    end
  end

  defp walk_proc(ctx, {:match, _var, arms}, bound, acc) when is_list(arms) do
    Enum.reduce(arms, acc, fn
      {:arm, _cname, binders, body}, a ->
        bound1 = Enum.reduce(binders, bound, &put_proc_binder(&2, &1))
        walk_proc(ctx, body, bound1, a)

      {:prod, {:pair, bs}, body}, a ->
        bound1 = Enum.reduce(bs, bound, &put_proc_binder(&2, &1))
        walk_proc(ctx, body, bound1, a)

      {:prod, {:rec, bs}, body}, a ->
        bound1 = Enum.reduce(bs, bound, fn {_f, x}, b -> put_proc_binder(b, x) end)
        walk_proc(ctx, body, bound1, a)

      body, a ->
        walk_proc(ctx, body, bound, a)
    end)
  end

  defp walk_proc(_ctx, other, _bound, _acc) do
    raise ArgumentError, "Muro.Prelude: unhandled process node #{inspect(other)}"
  end

  defp walk_pval(_ctx, v, _bound, acc) when v in [:tt, :b0, :b1], do: acc
  defp walk_pval(_ctx, {:nat, _}, _bound, acc), do: acc

  defp walk_pval(ctx, {:tup, a, b}, bound, acc) do
    acc = walk_pval(ctx, a, bound, acc)
    walk_pval(ctx, b, bound, acc)
  end

  defp walk_pval(ctx, {:rec, fields}, bound, acc) when is_list(fields) do
    Enum.reduce(fields, acc, fn {_fname, val}, a -> walk_pval(ctx, val, bound, a) end)
  end

  defp walk_pval(ctx, {:rep, ix, elem}, bound, acc) do
    acc = walk_pval(ctx, ix, bound, acc)
    walk_pval(ctx, elem, bound, acc)
  end

  defp walk_pval(ctx, {:con, name, args}, bound, acc) when is_binary(name) and is_list(args) do
    acc = put_known_ctor_name(ctx, name, acc)
    Enum.reduce(args, acc, &walk_pval(ctx, &1, bound, &2))
  end

  defp walk_pval(ctx, {:var, name}, bound, acc) when is_atom(name) do
    if MapSet.member?(bound, name) do
      acc
    else
      put_known_ctor_name(ctx, Atom.to_string(name), acc)
    end
  end

  defp walk_pval(_ctx, other, _bound, _acc) do
    raise ArgumentError, "Muro.Prelude: unhandled process value #{inspect(other)}"
  end

  defp put_proc_binder(bound, b) when is_atom(b) and b != :_, do: MapSet.put(bound, b)
  defp put_proc_binder(bound, _), do: bound

  defp put_known_type_name(ctx, name, acc) when is_binary(name) do
    case Check.lookup_data(ctx.book, name) do
      {:ok, _d} ->
        MapSet.put(acc, name)

      {:error, _} ->
        case Check.lookup_def(ctx.book, name) do
          {:ok, %{mode: :spec}} -> MapSet.put(acc, name)
          _ -> acc
        end
    end
  end

  defp put_known_ctor_name(ctx, name, acc) when is_binary(name) do
    case Check.lookup_ctor(ctx.book, name) do
      {:ok, {_d, dname, _ci, _c}} -> acc |> MapSet.put(dname) |> MapSet.put(name)
      {:error, _} -> acc
    end
  end

  # -- Shared checker/grade helpers ------------------------------------------

  # Matches `Muro.Grade.erase/1`, `Muro.IR.Rep`, `Muro.Check.unboxed_fields/3`,
  # and every code backend running `Muro.Grade.erase_book/1`: only exact
  # `:erased` (`-x : T`) is dropped by all emitters. Grade pairs `(c, t)`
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

  # Mirrors `Muro.Check.check_ty/5`: a kind is `Type` or a Π ending in `Type`
  # (such as `Type → Type`, `Nat → Type`, or `Π (A : Type) → (A → Type) → Type`).
  defp type_kind?(ctx, t), do: type_kind?(ctx, t, 0)

  defp type_kind?(_ctx, nil, _depth), do: false
  defp type_kind?(_ctx, _t, depth) when depth > 64, do: false

  defp type_kind?(ctx, t, depth) do
    case safe_reduce(ctx, t) do
      :typ -> true
      {:pi, _q, _dom, _x, cod} -> type_kind?(ctx, cod, depth + 1)
      {:ann, e, _} -> type_kind?(ctx, e, depth + 1)
      {:rwt, _eq, _p, e} -> type_kind?(ctx, e, depth + 1)
      _ -> false
    end
  end

  # Proof / erased type formers whose inhabitants carry no runtime value.
  defp erased_type?(ctx, t), do: erased_type?(ctx, t, 0)

  defp erased_type?(_ctx, nil, _depth), do: false
  defp erased_type?(_ctx, _t, depth) when depth > 64, do: false

  defp erased_type?(ctx, t, depth) do
    case safe_reduce(ctx, t) do
      :ivl -> true
      {:idt, _, _, _} -> true
      {:pathp, _, _, _, _} -> true
      {:quot, _, _} -> true
      {:trunc, _} -> true
      {:bisim, _, _} -> true
      {:ann, e, _} -> erased_type?(ctx, e, depth + 1)
      {:rwt, _eq, _p, e} -> erased_type?(ctx, e, depth + 1)
      _ -> false
    end
  end

  defp peel_apps({:app, f, a}, acc), do: peel_apps(f, [a | acc])
  defp peel_apps(head, acc), do: {head, acc}

  defp strip_ty_wrappers({:ann, e, _}), do: strip_ty_wrappers(e)
  defp strip_ty_wrappers({:rwt, _, _, e}), do: strip_ty_wrappers(e)
  defp strip_ty_wrappers(t), do: t

  # Mirrors `Muro.Check.nu_kind/1`.
  defp nu_kind_of(f), do: nu_telescope(f, 0)

  defp nu_telescope({:lam, q, a, x, t}, y) do
    case drop_var(a, y) do
      {:ok, a1} -> {:pi, q, a1, x, nu_telescope(t, y + 1)}
      :error -> :typ
    end
  end

  defp nu_telescope(_other, _y), do: :typ

  defp drop_var(t, at) do
    {:ok,
     Subst.ren(
       fn
         i when i == at -> throw({__MODULE__, :nu_kind_hit})
         i when i > at -> i - 1
         i -> i
       end,
       t
     )}
  catch
    {__MODULE__, :nu_kind_hit} -> :error
  end

  @db_leaf_atoms [
    :typ,
    :nat,
    :ze,
    :unit,
    :one,
    :empty,
    :rfl,
    :ivl,
    :i0,
    :i1,
    :atom,
    :string,
    :bytes,
    :slice,
    :i64,
    :f32ty
  ]
  @db_type_leaf_atoms [
    :typ,
    :nat,
    :unit,
    :empty,
    :ivl,
    :atom,
    :string,
    :bytes,
    :slice,
    :i64,
    :f32ty
  ]
  @db_erased_type_tags [:idt, :pathp, :quot, :trunc, :bisim]
  @db_elim_tags [:mnat, :mdata, :mwbool, :mopt, :matom, :munit, :memp, :letp]
  @db_value_only_tags [
    :nat,
    :su,
    :atom,
    :slit,
    :scat,
    :slen,
    :seq,
    :blit,
    :bcat,
    :blen,
    :beq,
    :xlen,
    :xeq,
    :bsub,
    :bget,
    :aget,
    :bunc,
    :bfold,
    :afold,
    :sbytes,
    :btil,
    :baft,
    :pair,
    :unf,
    :ucons,
    :plam,
    :papp,
    :coe,
    :hcom,
    :tinc,
    :tsquash,
    :trec,
    :qcls,
    :qeq,
    :qsquash,
    :qind,
    :pdiscr,
    :addi,
    :muli,
    :addt,
    :toi64,
    :packi,
    :hole
  ]
  @db_non_app_head_tags @db_erased_type_tags ++
                          @db_value_only_tags ++ [:pi, :prod, :tensor, :word, :f32]
  @db_proof_body_tags [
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
  ]
  @word_non_opt_atom_ops [
    :ton,
    :add,
    :sub,
    :mul,
    :cadd,
    :csub,
    :cmul,
    :div,
    :rem,
    :eq,
    :lt,
    :le,
    :and,
    :or,
    :xor,
    :not,
    :shl,
    :shr,
    :bool,
    true,
    false,
    :some,
    :none,
    :link,
    :law
  ]
  @f32_unary_ops [:fneg, :frsqrt]
  @f32_binary_ops [:fadd, :fsub, :fmul, :fdiv, :fmin, :fmax]
  @f32_cmp_ops [:flt, :fle]

  # -- live_type: exhaustive de Bruijn traversal of live types and kinds -----

  defp live_type(_ctx, nil, _gamma, _stuck_specs, acc), do: acc

  defp live_type(ctx, ty, gamma, stuck_specs, acc) do
    ty = strip_ty_wrappers(ty)
    {orig_head, orig_args} = peel_apps(ty, [])

    case orig_head do
      {:def, name} ->
        if MapSet.member?(stuck_specs, name) do
          walk_spec_type_args(ctx, name, orig_args, gamma, stuck_specs, acc)
        else
          live_type_reduced(ctx, safe_reduce(ctx, ty), orig_head, gamma, stuck_specs, acc)
        end

      _ ->
        live_type_reduced(ctx, safe_reduce(ctx, ty), orig_head, gamma, stuck_specs, acc)
    end
  end

  defp live_type_reduced(ctx, {:app, _, _} = ty, orig_head, gamma, stuck_specs, acc) do
    {head, args} = peel_apps(ty, [])
    live_type_app(ctx, head, args, orig_head, gamma, stuck_specs, acc)
  end

  defp live_type_reduced(_ctx, ty, _orig_head, _gamma, _stuck_specs, acc)
       when is_tuple(ty) and elem(ty, 0) in @db_erased_type_tags,
       do: acc

  defp live_type_reduced(ctx, {:pi, q, dom, _x, cod}, _orig_head, gamma, stuck_specs, acc) do
    acc = if emit_erased_qty?(q), do: acc, else: live_type(ctx, dom, gamma, stuck_specs, acc)
    live_type(ctx, cod, ext_gamma(gamma, dom), stuck_specs, acc)
  end

  defp live_type_reduced(ctx, {:lam, _q, dom, _x, body}, _orig_head, gamma, stuck_specs, acc),
    do: live_type(ctx, body, ext_gamma(gamma, dom), stuck_specs, acc)

  defp live_type_reduced(ctx, {:prod, a, b}, _orig_head, gamma, stuck_specs, acc) do
    acc = live_type(ctx, a, gamma, stuck_specs, acc)
    live_type(ctx, b, gamma, stuck_specs, acc)
  end

  defp live_type_reduced(ctx, {:nu, f}, _orig_head, gamma, stuck_specs, acc),
    do: live_type(ctx, f, ext_gamma(gamma, nu_kind_of(f)), stuck_specs, acc)

  defp live_type_reduced(ctx, {:word, :opt, [a]}, _orig_head, gamma, stuck_specs, acc),
    do: live_type(ctx, a, gamma, stuck_specs, acc)

  defp live_type_reduced(ctx, {:tensor, d, _s}, _orig_head, gamma, stuck_specs, acc),
    do: live_type(ctx, d, gamma, stuck_specs, acc)

  defp live_type_reduced(ctx, {:ann, e, _}, _orig_head, gamma, stuck_specs, acc),
    do: live_type(ctx, e, gamma, stuck_specs, acc)

  defp live_type_reduced(ctx, {:rwt, _eq, _p, e}, _orig_head, gamma, stuck_specs, acc),
    do: live_type(ctx, e, gamma, stuck_specs, acc)

  defp live_type_reduced(ctx, elim, orig_head, gamma, stuck_specs, acc)
       when is_tuple(elim) and elem(elim, 0) in @db_elim_tags do
    live_type_elim(ctx, elim, [], orig_head, gamma, stuck_specs, acc)
  end

  defp live_type_reduced(ctx, {:def, name}, _orig_head, gamma, stuck_specs, acc),
    do: walk_def_type_head(ctx, name, [], gamma, stuck_specs, acc)

  defp live_type_reduced(_ctx, {:var, i}, _orig_head, _gamma, _stuck_specs, acc)
       when is_integer(i),
       do: acc

  defp live_type_reduced(_ctx, leaf, _orig_head, _gamma, _stuck_specs, acc)
       when leaf in @db_leaf_atoms,
       do: acc

  defp live_type_reduced(_ctx, {:word, op, _args}, _orig_head, _gamma, _stuck_specs, acc)
       when op in @word_non_opt_atom_ops or
              (is_tuple(op) and elem(op, 0) in [:ty, :lit, :of, :cast, :optk]),
       do: acc

  defp live_type_reduced(_ctx, {:f32, op, _args}, _orig_head, _gamma, _stuck_specs, acc)
       when op in @f32_unary_ops or op in @f32_binary_ops or op in @f32_cmp_ops or
              (is_tuple(op) and elem(op, 0) == :flit),
       do: acc

  defp live_type_reduced(_ctx, term, _orig_head, _gamma, _stuck_specs, acc)
       when is_tuple(term) and elem(term, 0) in @db_value_only_tags,
       do: acc

  defp live_type_reduced(_ctx, other, _orig_head, _gamma, _stuck_specs, _acc) do
    raise ArgumentError, "Muro.Prelude: unhandled term in live_type: #{inspect(other)}"
  end

  defp live_type_app(ctx, {:def, name}, args, _orig_head, gamma, stuck_specs, acc),
    do: walk_def_type_head(ctx, name, args, gamma, stuck_specs, acc)

  defp live_type_app(ctx, {:var, i}, args, _orig_head, gamma, stuck_specs, acc)
       when is_integer(i) do
    case Enum.at(gamma, i) do
      nil -> Enum.reduce(args, acc, &live_type(ctx, &1, gamma, stuck_specs, &2))
      vty -> walk_pi_type_args(ctx, args, vty, gamma, stuck_specs, acc)
    end
  end

  defp live_type_app(ctx, {:ann, e, _}, args, _orig_head, gamma, stuck_specs, acc),
    do: live_type(ctx, Subst.apps_from(e, args), gamma, stuck_specs, acc)

  defp live_type_app(ctx, {:rwt, _eq, _p, e}, args, _orig_head, gamma, stuck_specs, acc),
    do: live_type(ctx, Subst.apps_from(e, args), gamma, stuck_specs, acc)

  defp live_type_app(ctx, {:lam, _q, _dom, _x, body}, [a0 | rest], _orig_head, gamma, stuck, acc),
    do: live_type(ctx, Subst.apps_from(Subst.inst(body, a0), rest), gamma, stuck, acc)

  defp live_type_app(ctx, {:nu, f}, args, _orig_head, gamma, stuck_specs, acc) do
    args1 = wk_list(args, 1)
    live_type(ctx, Subst.apps_from(f, args1), ext_gamma(gamma, nu_kind_of(f)), stuck_specs, acc)
  end

  defp live_type_app(ctx, elim, args, orig_head, gamma, stuck_specs, acc)
       when is_tuple(elim) and elem(elim, 0) in @db_elim_tags do
    live_type_elim(ctx, elim, args, orig_head, gamma, stuck_specs, acc)
  end

  defp live_type_app(_ctx, head, _args, _orig_head, _gamma, _stuck_specs, acc)
       when head in @db_leaf_atoms or
              (is_tuple(head) and elem(head, 0) in @db_non_app_head_tags),
       do: acc

  defp live_type_app(_ctx, other, _args, _orig_head, _gamma, _stuck_specs, _acc) do
    raise ArgumentError, "Muro.Prelude: unhandled applied head in live_type: #{inspect(other)}"
  end

  # Distribute any pending type arguments `args` into every branch of a stuck
  # type-level eliminator (weakened by each branch's binder count), so both
  # branches that return `Q-raw` and branches that use or drop `args` are
  # reduced and analyzed with full precision.
  defp live_type_elim(ctx, {:mnat, _e, _p, z, s}, args, orig_head, gamma, stuck_specs, acc) do
    stuck1 = put_stuck_spec(ctx, orig_head, stuck_specs)
    acc = live_type(ctx, Subst.apps_from(z, args), gamma, stuck1, acc)
    live_type(ctx, Subst.apps_from(s, wk_list(args, 1)), ext_gamma(gamma, :nat), stuck1, acc)
  end

  defp live_type_elim(ctx, {:mdata, e, _p, bs}, args, orig_head, gamma, stuck_specs, acc) do
    stuck1 = put_stuck_spec(ctx, orig_head, stuck_specs)
    e_ty = quick_term_type(ctx, e, gamma)
    {d, params, _idxs} = resolve_match_data(ctx, e_ty, bs)

    Enum.reduce(bs, acc, fn {cname, arity, body}, a ->
      gamma_b =
        if d != nil do
          push_ctor_branch_types(ctx, d, cname, params, arity, gamma)
        else
          push_unknown_binders(gamma, arity)
        end

      live_type(ctx, Subst.apps_from(body, wk_list(args, arity)), gamma_b, stuck1, a)
    end)
  end

  defp live_type_elim(ctx, {:mwbool, _e, _p, bs}, args, orig_head, gamma, stuck_specs, acc) do
    stuck1 = put_stuck_spec(ctx, orig_head, stuck_specs)

    Enum.reduce(bs, acc, fn {_cname, arity, body}, a ->
      live_type(
        ctx,
        Subst.apps_from(body, wk_list(args, arity)),
        push_unknown_binders(gamma, arity),
        stuck1,
        a
      )
    end)
  end

  defp live_type_elim(ctx, {:mopt, e, _p, bs}, args, orig_head, gamma, stuck_specs, acc) do
    stuck1 = put_stuck_spec(ctx, orig_head, stuck_specs)
    pay_ty = opt_payload_type(ctx, quick_term_type(ctx, e, gamma))

    Enum.reduce(bs, acc, fn
      {"wsome", 1, body}, a ->
        live_type(
          ctx,
          Subst.apps_from(body, wk_list(args, 1)),
          ext_gamma(gamma, pay_ty),
          stuck1,
          a
        )

      {_cname, arity, body}, a ->
        live_type(
          ctx,
          Subst.apps_from(body, wk_list(args, arity)),
          push_unknown_binders(gamma, arity),
          stuck1,
          a
        )
    end)
  end

  defp live_type_elim(ctx, {:matom, _e, _p, bs}, args, orig_head, gamma, stuck_specs, acc) do
    stuck1 = put_stuck_spec(ctx, orig_head, stuck_specs)

    Enum.reduce(bs, acc, fn {_an, body}, a ->
      live_type(ctx, Subst.apps_from(body, args), gamma, stuck1, a)
    end)
  end

  defp live_type_elim(ctx, {:munit, _e, _p, u}, args, orig_head, gamma, stuck_specs, acc) do
    stuck1 = put_stuck_spec(ctx, orig_head, stuck_specs)
    live_type(ctx, Subst.apps_from(u, args), gamma, stuck1, acc)
  end

  defp live_type_elim(_ctx, {:memp, _e, _p}, _args, _orig_head, _gamma, _stuck_specs, acc),
    do: acc

  defp live_type_elim(ctx, {:letp, e, body}, args, orig_head, gamma, stuck_specs, acc) do
    stuck1 = put_stuck_spec(ctx, orig_head, stuck_specs)

    {ta, tb} =
      case safe_reduce(ctx, quick_term_type(ctx, e, gamma)) do
        {:prod, a_ty, b_ty} -> {a_ty, b_ty}
        _ -> {nil, nil}
      end

    gamma2 = gamma |> ext_gamma(ta) |> ext_gamma(safe_wk(tb))
    live_type(ctx, Subst.apps_from(body, wk_list(args, 2)), gamma2, stuck1, acc)
  end

  defp put_stuck_spec(ctx, {:def, name}, stuck_specs) do
    case Check.lookup_def(ctx.book, name) do
      {:ok, %{mode: :spec}} -> MapSet.put(stuck_specs, name)
      _ -> stuck_specs
    end
  end

  defp put_stuck_spec(_ctx, _head, stuck_specs), do: stuck_specs

  # Data type arguments at kind-sorted positions (`Type`, `Type → Type`, etc.,
  # regardless of quantity mark such as `-A : Type`) stay live. Value-index
  # arguments (e.g., `Nat` or `Bag-raw Nat` indices) are erased.
  defp walk_data_type_args(_ctx, [], _binders, _gamma, _stuck_specs, acc), do: acc

  defp walk_data_type_args(ctx, [arg | args], [{_q, _x, bty} | binders], gamma, stuck_specs, acc) do
    acc =
      if type_kind?(ctx, bty) do
        live_type(ctx, arg, gamma, stuck_specs, acc)
      else
        acc
      end

    walk_data_type_args(ctx, args, binders, gamma, stuck_specs, acc)
  end

  defp walk_data_type_args(ctx, [arg | args], [], gamma, stuck_specs, acc) do
    acc = live_type(ctx, arg, gamma, stuck_specs, acc)
    walk_data_type_args(ctx, args, [], gamma, stuck_specs, acc)
  end

  defp walk_def_type_head(ctx, name, args, gamma, stuck_specs, acc) do
    case Check.lookup_data(ctx.book, name) do
      {:ok, d} ->
        acc = MapSet.put(acc, name)
        binders = d.params ++ Map.get(d, :indices, [])
        walk_data_type_args(ctx, args, binders, gamma, stuck_specs, acc)

      {:error, _} ->
        case Check.lookup_def(ctx.book, name) do
          {:ok, %{kind: :param, type: pty}} ->
            walk_pi_type_args(ctx, args, pty, gamma, stuck_specs, acc)

          {:ok, %{mode: :spec, type: sty, body: body}} ->
            acc = walk_pi_type_args(ctx, args, sty, gamma, stuck_specs, acc)

            if MapSet.member?(stuck_specs, name) do
              acc
            else
              live_type(ctx, body, [], MapSet.put(stuck_specs, name), acc)
            end

          _ ->
            acc
        end
    end
  end

  defp walk_spec_type_args(ctx, name, args, gamma, stuck_specs, acc) do
    case Check.lookup_def(ctx.book, name) do
      {:ok, %{type: sty}} -> walk_pi_type_args(ctx, args, sty, gamma, stuck_specs, acc)
      _ -> acc
    end
  end

  defp walk_pi_type_args(_ctx, [], _ty, _gamma, _stuck_specs, acc), do: acc

  defp walk_pi_type_args(ctx, [arg | args], ty, gamma, stuck_specs, acc) do
    case safe_reduce(ctx, ty) do
      {:pi, _q, dom, _x, cod} ->
        acc =
          if type_kind?(ctx, dom),
            do: live_type(ctx, arg, gamma, stuck_specs, acc),
            else: acc

        walk_pi_type_args(ctx, args, Subst.inst(cod, arg), gamma, stuck_specs, acc)

      nil ->
        acc = live_type(ctx, arg, gamma, stuck_specs, acc)
        walk_pi_type_args(ctx, args, nil, gamma, stuck_specs, acc)

      _ ->
        acc
    end
  end

  # -- live_body: exhaustive bidirectional de Bruijn traversal of `run` bodies

  defp ext_gamma(gamma, ty) do
    [safe_wk(ty) | Enum.map(gamma, &safe_wk/1)]
  end

  defp safe_wk(nil), do: nil
  defp safe_wk(t), do: Subst.wk(t)

  defp safe_wk_n(nil, _n), do: nil
  defp safe_wk_n(t, 0), do: t
  defp safe_wk_n(t, n) when n > 0, do: safe_wk_n(Subst.wk(t), n - 1)

  defp wk_list(ts, 0), do: ts
  defp wk_list(ts, n) when n > 0, do: Enum.map(ts, &safe_wk_n(&1, n))

  defp safe_inst(nil, _arg), do: nil
  defp safe_inst(t, arg), do: Subst.inst(t, arg)

  defp live_body(_ctx, {:var, i}, gamma, _expected, acc) when is_integer(i) do
    {Enum.at(gamma, i), acc}
  end

  defp live_body(ctx, {:def, name}, _gamma, expected, acc) do
    case Check.lookup_ctor(ctx.book, name) do
      {:ok, {d, dname, _ci, c}} ->
        acc = acc |> MapSet.put(dname) |> MapSet.put(name)
        ctor_ty = instantiate_ctor_type(ctx, d, c, expected)
        {ctor_ty, acc}

      {:error, _} ->
        case Check.lookup_def(ctx.book, name) do
          {:ok, d} ->
            {Map.get(d, :type), acc}

          _ ->
            case Check.lookup_data(ctx.book, name) do
              {:ok, _d} -> {nil, MapSet.put(acc, name)}
              {:error, _} -> {nil, acc}
            end
        end
    end
  end

  defp live_body(ctx, {:lam, q, a_ann, x, body}, gamma, expected, acc) do
    exp_body =
      case safe_reduce(ctx, expected) do
        {:pi, _q1, _a1, _x1, b} -> b
        _ -> nil
      end

    # Every Muro λ carries an explicit domain annotation `a_ann` checked
    # convertible to the expected Π's domain; using `a_ann` prevents a stuck
    # outer expected type from overriding a concrete local binder annotation.
    acc = if emit_erased_qty?(q), do: acc, else: live_type(ctx, a_ann, gamma, MapSet.new(), acc)
    {body_ty, acc} = live_body(ctx, body, ext_gamma(gamma, a_ann), exp_body, acc)
    res_ty = if body_ty != nil, do: {:pi, q, a_ann, x, body_ty}, else: expected
    {res_ty, acc}
  end

  defp live_body(ctx, {:app, _, _} = term, gamma, expected, acc) do
    {head, args} = peel_apps(term, [])

    case head do
      {:def, cname} ->
        case Check.lookup_ctor(ctx.book, cname) do
          {:ok, {d, dname, _ci, c}} ->
            acc = acc |> MapSet.put(dname) |> MapSet.put(cname)
            ctor_ty = instantiate_ctor_type(ctx, d, c, expected)
            walk_call_args(ctx, args, ctor_ty, gamma, acc)

          {:error, _} ->
            {head_ty, acc} = live_body(ctx, head, gamma, nil, acc)
            walk_call_args(ctx, args, head_ty, gamma, acc)
        end

      {:lam, q, dom, _x, body} ->
        [arg | rest] = args

        cond do
          type_kind?(ctx, dom) ->
            acc = live_type(ctx, arg, gamma, MapSet.new(), acc)
            body1 = Subst.inst(body, arg)
            live_body(ctx, Subst.apps_from(body1, rest), gamma, expected, acc)

          emit_erased_qty?(q) ->
            body1 = Subst.inst(body, arg)
            live_body(ctx, Subst.apps_from(body1, rest), gamma, expected, acc)

          true ->
            acc = live_type(ctx, dom, gamma, MapSet.new(), acc)

            acc =
              if Grade.kernel_qty(q) == :erased and erased_type?(ctx, dom) do
                acc
              else
                {_arg_ty, acc} = live_body(ctx, arg, gamma, dom, acc)
                acc
              end

            gamma1 = ext_gamma(gamma, dom)

            if rest == [] do
              {body_ty, acc} = live_body(ctx, body, gamma1, safe_wk(expected), acc)
              {safe_inst(body_ty, arg), acc}
            else
              rest1 = wk_list(rest, 1)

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
    acc = live_type(ctx, ty, gamma, MapSet.new(), acc)
    {_e_ty, acc} = live_body(ctx, e, gamma, ty, acc)
    {ty, acc}
  end

  defp live_body(ctx, {:rwt, eq, p, t}, gamma, expected, acc) do
    {t_exp, res_ty} =
      case infer_eq_endpoints(ctx, eq, gamma) do
        {lft, rhs} ->
          {Subst.inst(p, rhs), Subst.inst(p, lft)}

        nil ->
          case Subst.strengthen(p) do
            {:ok, p0} -> {p0, p0}
            {:error, _} -> {expected, expected}
          end
      end

    {t_ty, acc} = live_body(ctx, t, gamma, t_exp, acc)
    {res_ty || t_ty, acc}
  end

  defp live_body(ctx, {:mnat, e, p, z, s}, gamma, _expected, acc) do
    {_e_ty, acc} = live_body(ctx, e, gamma, :nat, acc)
    res_ty = Subst.inst(p, e)
    acc = live_type(ctx, res_ty, gamma, MapSet.new(), acc)
    {_z_ty, acc} = live_body(ctx, z, gamma, Subst.inst(p, :ze), acc)
    {_s_ty, acc} = live_body(ctx, s, ext_gamma(gamma, :nat), Subst.mot_suc(p), acc)
    {res_ty, acc}
  end

  defp live_body(ctx, {:mdata, e, p, bs}, gamma, expected, acc) do
    {e_ty, acc} = live_body(ctx, e, gamma, nil, acc)
    {d, params, idxs} = resolve_match_data(ctx, e_ty, bs)
    res_ty = match_data_result_type(d, params, idxs, e, p, expected)
    acc = live_type(ctx, res_ty, gamma, MapSet.new(), acc)

    acc =
      if d != nil do
        acc = MapSet.put(acc, d.name)
        np = length(d.params)
        ps = if length(params) == np, do: params, else: List.duplicate(:unit, np)
        mot_fun = first_mot_lam(d, ps, p)

        Enum.reduce(bs, acc, fn {cname, arity, body}, a ->
          a = MapSet.put(a, cname)

          {gamma_b, branch_exp} =
            mdata_branch_ctx(ctx, d, cname, ps, arity, mot_fun, expected, gamma)

          {_b_ty, a} = live_body(ctx, body, gamma_b, branch_exp, a)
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

    {res_ty, acc}
  end

  defp live_body(ctx, {:mwbool, e, p, bs}, gamma, expected, acc) do
    {_e_ty, acc} = live_body(ctx, e, gamma, Word.bool_ty(), acc)
    res_ty = Subst.inst(p, e)
    acc = live_type(ctx, res_ty, gamma, MapSet.new(), acc)

    acc =
      Enum.reduce(bs, acc, fn
        {"wtrue", 0, body}, a ->
          {_b_ty, a} = live_body(ctx, body, gamma, Subst.inst(p, Word.bool_tm(true)), a)
          a

        {"wfalse", 0, body}, a ->
          {_b_ty, a} = live_body(ctx, body, gamma, Subst.inst(p, Word.bool_tm(false)), a)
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

    {res_ty, acc}
  end

  defp live_body(ctx, {:mopt, e, p, bs}, gamma, expected, acc) do
    {e_ty, acc} = live_body(ctx, e, gamma, nil, acc)
    pay_ty = opt_payload_type(ctx, e_ty)
    res_ty = Subst.inst(p, e)
    acc = live_type(ctx, res_ty, gamma, MapSet.new(), acc)

    acc =
      Enum.reduce(bs, acc, fn
        {"wsome", 1, body}, a ->
          {_b_ty, a} = live_body(ctx, body, ext_gamma(gamma, pay_ty), Subst.mot_some(p), a)
          a

        {"wnone", 0, body}, a ->
          {_b_ty, a} = live_body(ctx, body, gamma, Subst.inst(p, Word.none_tm()), a)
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

    {res_ty, acc}
  end

  defp live_body(ctx, {:matom, e, p, bs}, gamma, _expected, acc) do
    {_e_ty, acc} = live_body(ctx, e, gamma, :atom, acc)
    res_ty = Subst.inst(p, e)
    acc = live_type(ctx, res_ty, gamma, MapSet.new(), acc)

    acc =
      Enum.reduce(bs, acc, fn {aname, body}, a ->
        {_b_ty, a} = live_body(ctx, body, gamma, Subst.inst(p, {:atom, aname}), a)
        a
      end)

    {res_ty, acc}
  end

  defp live_body(ctx, {:munit, e, p, u}, gamma, _expected, acc) do
    {_e_ty, acc} = live_body(ctx, e, gamma, :unit, acc)
    res_ty = Subst.inst(p, e)
    acc = live_type(ctx, res_ty, gamma, MapSet.new(), acc)
    {_u_ty, acc} = live_body(ctx, u, gamma, Subst.inst(p, :one), acc)
    {res_ty, acc}
  end

  defp live_body(ctx, {:memp, e, p}, gamma, _expected, acc) do
    {_e_ty, acc} = live_body(ctx, e, gamma, :empty, acc)
    res_ty = Subst.inst(p, e)
    acc = live_type(ctx, res_ty, gamma, MapSet.new(), acc)
    {res_ty, acc}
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

  defp live_body(ctx, {:unf, seed, {:lam, q, a_ann, _x, body}}, gamma, expected, acc) do
    {s_ty, acc} = live_body(ctx, seed, gamma, a_ann, acc)
    acc = if emit_erased_qty?(q), do: acc, else: live_type(ctx, a_ann, gamma, MapSet.new(), acc)
    {goal, _fam?} = unf_step_ty(ctx, expected, s_ty || a_ann)
    {body_ty, acc} = live_body(ctx, body, ext_gamma(gamma, a_ann), safe_wk(goal), acc)
    res_ty = expected || infer_stream_from_body(ctx, body_ty)
    {res_ty, acc}
  end

  defp live_body(ctx, {:unf, seed, f}, gamma, expected, acc) do
    {s_ty, acc} = live_body(ctx, seed, gamma, nil, acc)
    {goal, fam?} = unf_step_ty(ctx, expected, s_ty)

    f_exp =
      cond do
        fam? and goal != nil -> goal
        s_ty != nil and goal != nil -> {:pi, :affine, s_ty, "_", Subst.wk(goal)}
        true -> nil
      end

    {f_ty, acc} = live_body(ctx, f, gamma, f_exp, acc)
    res_ty = expected || infer_stream_from_step(ctx, f_ty, seed)
    {res_ty, acc}
  end

  defp live_body(ctx, {:ucons, s}, gamma, expected, acc) do
    {s_ty, acc} = live_body(ctx, s, gamma, nil, acc)

    res_ty =
      case unf_step_ty(ctx, s_ty, s_ty) do
        {goal, _fam?} when goal != nil -> goal
        _ -> expected
      end

    {res_ty, acc}
  end

  defp live_body(ctx, {tag, ty, z, f, s}, gamma, _expected, acc) when tag in [:bfold, :afold] do
    acc = live_type(ctx, ty, gamma, MapSet.new(), acc)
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
    {Word.bool_ty(), acc}
  end

  defp live_body(ctx, {:bcat, a, b}, gamma, _expected, acc) do
    {_, acc} = live_body(ctx, a, gamma, :bytes, acc)
    {_, acc} = live_body(ctx, b, gamma, :bytes, acc)
    {:bytes, acc}
  end

  defp live_body(ctx, {tag, a}, gamma, _expected, acc) when tag in [:blen, :xlen] do
    {_, acc} = live_body(ctx, a, gamma, if(tag == :blen, do: :bytes, else: :slice), acc)
    {Word.word_ty(:u64), acc}
  end

  defp live_body(ctx, {tag, a, b}, gamma, _expected, acc) when tag in [:beq, :xeq] do
    ty = if tag == :beq, do: :bytes, else: :slice
    {_, acc} = live_body(ctx, a, gamma, ty, acc)
    {_, acc} = live_body(ctx, b, gamma, ty, acc)
    {Word.bool_ty(), acc}
  end

  defp live_body(ctx, {:bsub, s, o, l}, gamma, _expected, acc) do
    {_, acc} = live_body(ctx, s, gamma, :slice, acc)
    {_, acc} = live_body(ctx, o, gamma, Word.word_ty(:u64), acc)
    {_, acc} = live_body(ctx, l, gamma, Word.word_ty(:u64), acc)
    {:slice, acc}
  end

  defp live_body(ctx, {tag, s, i}, gamma, _expected, acc) when tag in [:bget, :aget] do
    {_, acc} = live_body(ctx, s, gamma, if(tag == :aget, do: :bytes, else: :slice), acc)
    {_, acc} = live_body(ctx, i, gamma, Word.word_ty(:u64), acc)
    {{:word, :opt, [Word.word_ty(:u8)]}, acc}
  end

  defp live_body(ctx, {:bunc, s}, gamma, _expected, acc) do
    {_, acc} = live_body(ctx, s, gamma, :slice, acc)
    {{:app, {:def, "Maybe"}, {:prod, Word.word_ty(:u8), :slice}}, acc}
  end

  defp live_body(ctx, {:sbytes, s}, gamma, _expected, acc) do
    {_, acc} = live_body(ctx, s, gamma, :string, acc)
    {:bytes, acc}
  end

  defp live_body(ctx, {tag, s, b}, gamma, _expected, acc) when tag in [:btil, :baft] do
    {_, acc} = live_body(ctx, s, gamma, :slice, acc)
    {_, acc} = live_body(ctx, b, gamma, Word.word_ty(:u8), acc)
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

  defp live_body(ctx, {:word, op, args}, gamma, expected, acc) do
    live_word_body(ctx, op, args, gamma, expected, acc)
  end

  defp live_body(ctx, {:f32, op, args}, gamma, _expected, acc) do
    live_f32_body(ctx, op, args, gamma, acc)
  end

  defp live_body(_ctx, :rfl, _gamma, expected, acc), do: {expected, acc}
  defp live_body(_ctx, :i0, _gamma, _expected, acc), do: {:ivl, acc}
  defp live_body(_ctx, :i1, _gamma, _expected, acc), do: {:ivl, acc}
  defp live_body(_ctx, {:hole, _}, _gamma, expected, acc), do: {expected, acc}

  defp live_body(_ctx, term, _gamma, _expected, acc)
       when is_tuple(term) and elem(term, 0) in @db_proof_body_tags,
       do: {nil, acc}

  defp live_body(ctx, ty, gamma, _expected, acc)
       when is_tuple(ty) and elem(ty, 0) in [:pi, :prod, :nu, :tensor] do
    {:typ, live_type(ctx, ty, gamma, MapSet.new(), acc)}
  end

  defp live_body(_ctx, ty, _gamma, _expected, acc)
       when ty in @db_type_leaf_atoms,
       do: {nil, acc}

  defp live_body(_ctx, other, _gamma, _expected, _acc) do
    raise ArgumentError, "Muro.Prelude: unhandled term in live_body: #{inspect(other)}"
  end

  defp live_word_body(_ctx, op, _args, _gamma, _expected, acc) when op in [:link, :law],
    do: {nil, acc}

  defp live_word_body(_ctx, {:ty, _k}, [], _gamma, _expected, acc), do: {:typ, acc}
  defp live_word_body(_ctx, :bool, [], _gamma, _expected, acc), do: {:typ, acc}
  defp live_word_body(_ctx, {:optk, _k}, [], _gamma, _expected, acc), do: {:typ, acc}

  defp live_word_body(ctx, :opt, [a], gamma, _expected, acc),
    do: {:typ, live_type(ctx, a, gamma, MapSet.new(), acc)}

  defp live_word_body(_ctx, op, [], _gamma, _expected, acc) when op in [true, false],
    do: {Word.bool_ty(), acc}

  defp live_word_body(_ctx, {:lit, k, _}, [], _gamma, _expected, acc),
    do: {Word.word_ty(k), acc}

  defp live_word_body(_ctx, :none, [], _gamma, expected, acc), do: {expected, acc}

  defp live_word_body(ctx, :some, [a], gamma, expected, acc) do
    pay_exp = opt_payload_type(ctx, expected)
    {a_ty, acc} = live_body(ctx, a, gamma, pay_exp, acc)
    res_ty = if a_ty != nil, do: {:word, :opt, [a_ty]}, else: expected
    {res_ty, acc}
  end

  defp live_word_body(ctx, {:of, k}, [n], gamma, _expected, acc) do
    {_, acc} = live_body(ctx, n, gamma, :nat, acc)
    {Word.word_ty(k), acc}
  end

  defp live_word_body(ctx, :ton, [w], gamma, _expected, acc) do
    {_, acc} = live_body(ctx, w, gamma, nil, acc)
    {:nat, acc}
  end

  defp live_word_body(ctx, {:cast, k}, [w], gamma, _expected, acc) do
    {_, acc} = live_body(ctx, w, gamma, nil, acc)
    {Word.word_ty(k), acc}
  end

  defp live_word_body(ctx, :not, [w], gamma, expected, acc) do
    {wt, acc} = live_body(ctx, w, gamma, expected, acc)
    {wt || expected, acc}
  end

  defp live_word_body(ctx, op, [w, n], gamma, expected, acc) when op in [:shl, :shr] do
    {wt, acc} = live_body(ctx, w, gamma, expected, acc)
    {_, acc} = live_body(ctx, n, gamma, :nat, acc)
    {wt || expected, acc}
  end

  defp live_word_body(ctx, op, [x, y], gamma, expected, acc)
       when op in [:add, :sub, :mul, :and, :or, :xor] do
    {xt, acc} = live_body(ctx, x, gamma, expected, acc)
    {_, acc} = live_body(ctx, y, gamma, xt || expected, acc)
    {xt || expected, acc}
  end

  defp live_word_body(ctx, op, [x, y], gamma, expected, acc)
       when op in [:cadd, :csub, :cmul, :div, :rem] do
    pay_exp = opt_payload_type(ctx, expected)
    {xt, acc} = live_body(ctx, x, gamma, pay_exp, acc)
    {_, acc} = live_body(ctx, y, gamma, xt || pay_exp, acc)
    res_ty = if xt != nil, do: {:word, :opt, [xt]}, else: expected
    {res_ty, acc}
  end

  defp live_word_body(ctx, op, [x, y], gamma, _expected, acc) when op in [:eq, :lt, :le] do
    {xt, acc} = live_body(ctx, x, gamma, nil, acc)
    {_, acc} = live_body(ctx, y, gamma, xt, acc)
    {Word.bool_ty(), acc}
  end

  defp live_word_body(_ctx, op, args, _gamma, _expected, _acc) do
    raise ArgumentError,
          "Muro.Prelude: unhandled word op #{inspect(op)} with #{length(args)} args"
  end

  defp live_f32_body(_ctx, {:flit, _}, [], _gamma, acc), do: {:f32ty, acc}

  defp live_f32_body(ctx, op, [a], gamma, acc) when op in @f32_unary_ops do
    {_, acc} = live_body(ctx, a, gamma, :f32ty, acc)
    {:f32ty, acc}
  end

  defp live_f32_body(ctx, op, [x, y], gamma, acc) when op in @f32_binary_ops do
    {_, acc} = live_body(ctx, x, gamma, :f32ty, acc)
    {_, acc} = live_body(ctx, y, gamma, :f32ty, acc)
    {:f32ty, acc}
  end

  defp live_f32_body(ctx, op, [x, y], gamma, acc) when op in @f32_cmp_ops do
    {_, acc} = live_body(ctx, x, gamma, :f32ty, acc)
    {_, acc} = live_body(ctx, y, gamma, :f32ty, acc)
    {Word.bool_ty(), acc}
  end

  defp live_f32_body(_ctx, op, args, _gamma, _acc) do
    raise ArgumentError,
          "Muro.Prelude: unhandled f32 op #{inspect(op)} with #{length(args)} args"
  end

  defp walk_call_args(_ctx, [], fn_ty, _gamma, acc), do: {fn_ty, acc}

  defp walk_call_args(ctx, [arg | rest], fn_ty, gamma, acc) do
    case safe_reduce(ctx, fn_ty) do
      {:pi, q, dom, _x, cod} ->
        acc =
          cond do
            # Any argument to a kind-sorted binder (`Type`, `Type → Type`, etc.)
            # is a type/type-family expression regardless of quantity mark
            # (`-A : Type`, `(0, ω) Type`, `([0, 0], ω) Type`).
            type_kind?(ctx, dom) ->
              live_type(ctx, arg, gamma, MapSet.new(), acc)

            emit_erased_qty?(q) ->
              acc

            Grade.kernel_qty(q) == :erased and erased_type?(ctx, dom) ->
              acc

            true ->
              {_arg_ty, acc} = live_body(ctx, arg, gamma, dom, acc)
              acc
          end

        walk_call_args(ctx, rest, Subst.inst(cod, arg), gamma, acc)

      _ ->
        {_arg_ty, acc} = live_body(ctx, arg, gamma, nil, acc)
        walk_call_args(ctx, rest, nil, gamma, acc)
    end
  end

  # -- Supporting type-reconstruction helpers (mirroring Muro.Check) ---------

  defp quick_term_type(_ctx, {:var, i}, gamma) when is_integer(i), do: Enum.at(gamma, i)

  defp quick_term_type(ctx, {:def, name}, _gamma) do
    case Check.lookup_def(ctx.book, name) do
      {:ok, d} -> Map.get(d, :type)
      _ -> nil
    end
  end

  defp quick_term_type(_ctx, {:ann, _e, ty}, _gamma), do: ty

  defp quick_term_type(ctx, {:app, _, _} = term, gamma) do
    {head, args} = peel_apps(term, [])

    case quick_term_type(ctx, head, gamma) do
      nil -> nil
      hty -> inst_pi_args(ctx, hty, args)
    end
  end

  defp quick_term_type(ctx, {:pair, a, b}, gamma) do
    case {quick_term_type(ctx, a, gamma), quick_term_type(ctx, b, gamma)} do
      {ta, tb} when ta != nil and tb != nil -> {:prod, ta, tb}
      _ -> nil
    end
  end

  defp quick_term_type(_ctx, {:mnat, e, p, _, _}, _gamma), do: Subst.inst(p, e)
  defp quick_term_type(_ctx, {:mwbool, e, p, _}, _gamma), do: Subst.inst(p, e)
  defp quick_term_type(_ctx, {:mopt, e, p, _}, _gamma), do: Subst.inst(p, e)
  defp quick_term_type(_ctx, {:matom, e, p, _}, _gamma), do: Subst.inst(p, e)
  defp quick_term_type(_ctx, {:munit, e, p, _}, _gamma), do: Subst.inst(p, e)
  defp quick_term_type(_ctx, {:memp, e, p}, _gamma), do: Subst.inst(p, e)

  defp quick_term_type(ctx, {:mdata, e, p, bs}, gamma) do
    {d, params, idxs} = resolve_match_data(ctx, quick_term_type(ctx, e, gamma), bs)
    match_data_result_type(d, params, idxs, e, p, nil)
  end

  defp quick_term_type(ctx, {:rwt, eq, p, _t}, gamma) do
    case infer_eq_endpoints(ctx, eq, gamma) do
      {lft, _rhs} -> Subst.inst(p, lft)
      nil -> nil
    end
  end

  defp quick_term_type(_ctx, _other, _gamma), do: nil

  defp inst_pi_args(_ctx, ty, []), do: ty

  defp inst_pi_args(ctx, ty, [a | rest]) do
    case safe_reduce(ctx, ty) do
      {:pi, _q, _dom, _x, cod} -> inst_pi_args(ctx, Subst.inst(cod, a), rest)
      _ -> nil
    end
  end

  defp infer_eq_endpoints(ctx, eq, gamma) do
    case safe_reduce(ctx, quick_term_type(ctx, eq, gamma)) do
      {:idt, _a, lft, rhs} -> {lft, rhs}
      _ -> nil
    end
  end

  # Mirrors `Muro.Check.unf_step/6` for bare `ν` and applied indexed `ν` families.
  defp unf_step_ty(_ctx, nil, _seed_ty), do: {nil, false}

  defp unf_step_ty(ctx, ty, seed_ty) do
    case safe_reduce(ctx, ty) do
      {:nu, f} when seed_ty != nil ->
        {Subst.inst(f, seed_ty), false}

      t ->
        case peel_apps(t, []) do
          {{:nu, {:lam, _, _, _, _} = f}, [_ | _] = idxs} ->
            {Subst.apps_from(Subst.inst(f, {:nu, f}), idxs), true}

          _ ->
            {nil, false}
        end
    end
  end

  defp infer_stream_from_body(ctx, body_ty) do
    case safe_reduce(ctx, body_ty) do
      {:prod, a_el, _s2} ->
        case Subst.strengthen(a_el) do
          {:ok, a0} -> {:nu, {:prod, Subst.wk(a0), {:var, 0}}}
          {:error, _} -> nil
        end

      _ ->
        nil
    end
  end

  defp infer_stream_from_step(ctx, f_ty, seed) do
    case safe_reduce(ctx, f_ty) do
      {:pi, _q, _s1, _x, cod} ->
        case safe_reduce(ctx, Subst.inst(cod, seed)) do
          {:prod, a_el, _s2} -> {:nu, {:prod, Subst.wk(a_el), {:var, 0}}}
          _ -> nil
        end

      _ ->
        nil
    end
  end

  defp instantiate_ctor_type(ctx, d, c, expected) do
    np = length(d.params)

    params =
      case extract_data_app(ctx, expected) do
        {^d, ps, _idxs} when length(ps) == np -> ps
        _ -> List.duplicate(:unit, np)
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
        case Check.lookup_data(ctx.book, name) do
          {:ok, d} ->
            np = length(d.params)
            {ps, idxs} = Enum.split(args, np)
            {d, ps, idxs}

          {:error, _} ->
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
            case Check.lookup_ctor(ctx.book, cname) do
              {:ok, {d, _dname, _ci, _c}} -> {d, [], []}
              {:error, _} -> {nil, [], []}
            end

          _ ->
            {nil, [], []}
        end
    end
  end

  # Mirrors `Muro.Check.first_mot_lam/4`.
  defp first_mot_lam(d, params, p) do
    case Map.get(d, :indices, []) do
      [] -> {:lam, :affine, Subst.apps_from({:def, d.name}, params), "x", p}
      [{q, x, t} | _] -> {:lam, q, t, x, p}
    end
  end

  # Mirrors `Muro.Check.check_br/12`: extends `gamma` with each constructor
  # field type and instantiates `mot_fun` at the constructor's target indices
  # and applied constructor term.
  defp mdata_branch_ctx(ctx, d, cname, params, arity, mot_fun, expected, gamma) do
    case Enum.find(d.ctors, &(&1.name == cname)) do
      nil ->
        {push_unknown_binders(gamma, arity), safe_wk_n(expected, arity)}

      c ->
        field_tel = inst_pi_params(ctx, c.type, params)

        case peel_ctor_branch(ctx, field_tel, arity, gamma, mot_fun, []) do
          {:ok, gamma_b, target, mot_b, ctor_args} ->
            np = length(d.params)
            ni = length(Map.get(d, :indices, []))
            {_h, targs} = ctx |> safe_reduce(target) |> peel_apps([])
            branch_idxs = Enum.drop(targs, np)

            branch_exp =
              if length(branch_idxs) == ni do
                ctor_tm = Subst.apps_from({:def, cname}, ctor_args)
                Subst.apps_from(mot_b, branch_idxs ++ [ctor_tm])
              else
                safe_wk_n(expected, arity)
              end

            {gamma_b, branch_exp}

          {:fallback, gamma_b} ->
            {gamma_b, safe_wk_n(expected, arity)}
        end
    end
  end

  defp peel_ctor_branch(_ctx, target, 0, gamma, mot, ctor_args),
    do: {:ok, gamma, target, mot, ctor_args}

  defp peel_ctor_branch(ctx, ty, n, gamma, mot, ctor_args) when n > 0 do
    case safe_reduce(ctx, ty) do
      {:pi, _q, dom, _x, rest} ->
        args1 = Enum.map(ctor_args, &Subst.wk/1) ++ [{:var, 0}]
        peel_ctor_branch(ctx, rest, n - 1, ext_gamma(gamma, dom), safe_wk(mot), args1)

      _ ->
        {:fallback, push_unknown_binders(gamma, n)}
    end
  end

  defp push_ctor_branch_types(ctx, d, cname, params, arity, gamma) do
    case Enum.find(d.ctors, &(&1.name == cname)) do
      nil ->
        push_unknown_binders(gamma, arity)

      c ->
        np = length(d.params)
        ps = if length(params) == np, do: params, else: List.duplicate(:unit, np)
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
      {:word, {:optk, k}, []} when k in [:u8, :u32, :u64, :i64] -> Word.word_ty(k)
      _ -> nil
    end
  end

  defp fold_fun_ty(ty) do
    u8 = Word.word_ty(:u8)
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
