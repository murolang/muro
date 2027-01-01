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
  # conversion (`Muro.Ast.book_to_db/2`), Kosaraju SCC cycle blocks
  # (`Muro.Check.descent_block/2`), indexed lookups (`Muro.Check.lookup_*`),
  # weak-head reduction (`Muro.Check.reduce/3`), grade erasure
  # (`Muro.Grade.erase/1`, `Muro.Grade.kernel_qty/1`), capture-avoiding
  # substitution (`Muro.Subst`), and word helpers (`Muro.Word`).
  #
  # Termination guarantee:
  # 1. `Muro.Check.descent_block/2` identifies the exact set of cyclic
  #    (self-recursive or mutually recursive) type-returning `spec` defs.
  # 2. All cyclic type-returning `spec` defs are masked as `:param` in
  #    `ctx.masked_book`, so Phase-1 reduction via `Muro.Check.reduce/3`
  #    reduces all beta-redexes, closed matches, and acyclic helpers cleanly
  #    without ever unfolding or poisoning a non-cyclic helper, stopping at
  #    the exact cyclic head `{:def, r}`.
  # 3. Along any traversal path in `live_type` or `erased_type?`, each cyclic
  #    spec `r` advances monotonically through a finite state chain
  #    (`nil -> {:calls, seen, 1..K} -> {:stuck, first_args} -> :generalized`),
  #    bounding cyclic unfoldings per path by `(K + 2) * |cyclic_type_specs|`
  #    even for wrapped, mutually recursive, or non-shrinking reductions,
  #    with purely functional per-path state that never poisons siblings or
  #    unrelated callers.
  # 4. Every declaration kind, `Ast.db` term/type constructor, word/F32 op,
  #    and protocol/repr AST form is matched exhaustively so an unhandled
  #    constructor raises instead of silently dropping or retaining references.
  @max_cyclic_unroll 8
  @max_val_nodes 256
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
        fuel = Check.default_fuel()

        {cyclic_type_specs, cyclic_spec_defs, masked_book} =
          build_cyclic_spec_mask(db_book, fuel)

        ctx = %{
          book: db_book,
          masked_book: masked_book,
          cyclic_type_specs: cyclic_type_specs,
          cyclic_spec_defs: cyclic_spec_defs,
          fuel: fuel,
          raw_names: raw_names
        }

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

  defp build_cyclic_spec_mask(db_book, fuel) do
    # First entry in book order wins, matching `Muro.Check.lookup_def/2`.
    first_defs =
      Enum.reduce(db_book, %{}, fn d, acc ->
        case Map.get(d, :kind, :def) do
          k when k in [:data, :repr, :doc] ->
            acc

          _ ->
            name = Map.get(d, :name)
            if is_binary(name), do: Map.put_new(acc, name, d), else: acc
        end
      end)

    cyclic_type_specs =
      Enum.reduce(first_defs, MapSet.new(), fn {name, d}, acc ->
        if Map.get(d, :kind, :def) == :def and Map.get(d, :mode) == :spec and
             Map.has_key?(d, :body) do
          comp = Check.descent_block(db_book, name)
          cyclic? = MapSet.size(comp) > 1 or MapSet.member?(collect(d.body), name)

          if cyclic? and may_return_type?(db_book, fuel, d.type) do
            MapSet.put(acc, name)
          else
            acc
          end
        else
          acc
        end
      end)

    if MapSet.size(cyclic_type_specs) == 0 do
      {cyclic_type_specs, %{}, db_book}
    else
      cyclic_spec_defs =
        Map.new(cyclic_type_specs, fn name -> {name, Map.fetch!(first_defs, name)} end)

      masked_book =
        Enum.map(db_book, fn d ->
          if Map.get(d, :kind, :def) == :def and Map.get(d, :mode) == :spec and
               MapSet.member?(cyclic_type_specs, d.name) do
            %{kind: :param, name: d.name, mode: :spec, type: d.type}
          else
            d
          end
        end)

      {cyclic_type_specs, cyclic_spec_defs, masked_book}
    end
  end

  defp may_return_type?(db_book, fuel, ty), do: may_return_type?(db_book, fuel, ty, 0)

  defp may_return_type?(_db_book, _fuel, nil, _depth), do: true
  defp may_return_type?(_db_book, _fuel, _ty, depth) when depth > 64, do: true

  defp may_return_type?(db_book, fuel, ty, depth) do
    reduced =
      case Check.reduce(db_book, ty, fuel) do
        {:ok, r} -> r
        {:error, _} -> ty
      end

    case strip_ty_wrappers(reduced) do
      {:pi, _q, _dom, _x, cod} ->
        may_return_type?(db_book, fuel, cod, depth + 1)

      :typ ->
        true

      leaf
      when leaf in [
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
           ] ->
        false

      {:word, op, _}
      when op in [:bool, :opt] or (is_tuple(op) and elem(op, 0) in [:ty, :optk]) ->
        false

      t when is_tuple(t) and elem(t, 0) in [:prod, :tensor, :nu] ->
        false

      t when is_tuple(t) and elem(t, 0) in [:idt, :pathp, :quot, :trunc, :bisim] ->
        false

      t ->
        case peel_apps(t, []) do
          {{:def, dname}, _args} -> not match?({:ok, _}, Check.lookup_data(db_book, dname))
          {{:nu, _}, _args} -> false
          _ -> true
        end
    end
  end

  defp lookup_orig_def(ctx, name) do
    case Map.fetch(ctx.cyclic_spec_defs, name) do
      {:ok, d} -> {:ok, d}
      :error -> Check.lookup_def(ctx.masked_book, name)
    end
  end

  defp seed_decl_mentions(ctx, d, acc) do
    case Map.get(d, :kind, :def) do
      :def ->
        case Map.get(d, :mode) do
          :run ->
            acc = live_type(ctx, d.type, [], %{}, acc)
            {_ty, acc} = walk_term(ctx, d.body, [], d.type, :live, acc)
            acc

          mode when mode in [:spec, :evidence] ->
            acc
        end

      :param ->
        case Map.get(d, :mode) do
          :run -> live_type(ctx, d.type, [], %{}, acc)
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
            case lookup_orig_def(ctx, n) do
              {:ok, %{mode: :spec, body: body}} ->
                init_active =
                  if MapSet.member?(ctx.cyclic_type_specs, n), do: %{n => :generalized}, else: %{}

                live_type(ctx, body, [], init_active, acc)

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
  # Data parameters are pushed onto `env` before walking the constructor's
  # field telescope so higher-kinded parameter applications retain their exact
  # kinds; value indices and return targets are erased.
  defp data_live_mentions(ctx, %{params: params, ctors: ctors}, acc) do
    np = length(params)

    Enum.reduce(ctors, acc, fn c, a ->
      {field_tel, env} = strip_leading_pis(ctx, c.type, np, [])
      walk_ctor_fields(ctx, field_tel, env, a)
    end)
  end

  defp strip_leading_pis(_ctx, ty, 0, env), do: {ty, env}

  defp strip_leading_pis(ctx, ty, n, env) when n > 0 do
    case reduce_ty(ctx, ty, env) do
      {:pi, _q, dom, _x, b} -> strip_leading_pis(ctx, b, n - 1, ext_env(env, dom, nil))
      _ -> {ty, push_unknown_binders(env, n)}
    end
  end

  defp walk_ctor_fields(ctx, ty, env, acc) do
    case reduce_ty(ctx, ty, env) do
      {:pi, q, dom, _x, rest} ->
        acc =
          if emit_erased_qty?(q) do
            acc
          else
            live_type(ctx, dom, env, %{}, acc)
          end

        walk_ctor_fields(ctx, rest, ext_env(env, dom, nil), acc)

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
  defp walk_session_proto(_ctx, {:dual, ref}, _bound, acc) when is_binary(ref), do: acc

  defp walk_session_proto(ctx, {:dual, ref}, bound, acc),
    do: walk_session_proto(ctx, ref, bound, acc)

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
    case Check.lookup_data(ctx.masked_book, name) do
      {:ok, _d} ->
        MapSet.put(acc, name)

      {:error, _} ->
        case lookup_orig_def(ctx, name) do
          {:ok, %{mode: :spec}} -> MapSet.put(acc, name)
          _ -> acc
        end
    end
  end

  defp put_known_ctor_name(ctx, name, acc) when is_binary(name) do
    case Check.lookup_ctor(ctx.masked_book, name) do
      {:ok, {_d, dname, _ci, _c}} -> acc |> MapSet.put(dname) |> MapSet.put(name)
      {:error, _} -> acc
    end
  end

  # -- Shared checker, environment, and cyclic-spec helpers ------------------

  # Matches `Muro.Grade.erase/1`, `Muro.IR.Rep`, `Muro.Check.unboxed_fields/3`,
  # and every code backend running `Muro.Grade.erase_book/1`: only exact
  # `:erased` (`-x : T`) is dropped by all emitters. Grade pairs `(c, t)`
  # (including `(0, t)` and `([0, 0], t)`) erase to `:affine` in
  # `Grade.erase_book/1` and remain live runtime binders/fields/arguments
  # unless their type is a proof-only `erased_type?`.
  defp emit_erased_qty?(q), do: Grade.erase(q) == :erased

  defp safe_reduce_masked(_ctx, nil), do: nil

  defp safe_reduce_masked(ctx, term) do
    case Check.reduce(ctx.masked_book, term, ctx.fuel) do
      {:ok, reduced} -> reduced
      {:error, _} -> term
    end
  end

  defp safe_reduce_full(_ctx, nil), do: nil

  defp safe_reduce_full(ctx, term) do
    case Check.reduce(ctx.book, term, ctx.fuel) do
      {:ok, reduced} -> reduced
      {:error, _} -> term
    end
  end

  # Reduce a type/scrutinee expression in `env` without thrashing
  # `Muro.Check`'s single-book index cache unless a cyclic spec is at the head.
  defp reduce_ty(_ctx, nil, _env), do: nil

  defp reduce_ty(ctx, ty, env) do
    t0 = subst_vals(ty, env)
    t1 = safe_reduce_masked(ctx, t0)

    if cyclic_spec_head?(ctx, t1) do
      safe_reduce_full(ctx, t1)
    else
      t1
    end
  end

  defp cyclic_spec_head?(ctx, term) do
    if MapSet.size(ctx.cyclic_type_specs) == 0 do
      false
    else
      case peel_apps(strip_ty_wrappers(term), []) do
        {{:def, name}, _args} -> MapSet.member?(ctx.cyclic_type_specs, name)
        _ -> false
      end
    end
  end

  defp stuck_type_term?(ctx, term, self_name) do
    case peel_apps(strip_ty_wrappers(term), []) do
      {elim, _args} when is_tuple(elim) and elem(elim, 0) in @db_elim_tags ->
        true

      {{:def, name}, _args} ->
        name == self_name or MapSet.member?(ctx.cyclic_type_specs, name)

      _ ->
        false
    end
  end

  defp try_full_whnf_nonstuck(ctx, call_term, name) do
    t_full = safe_reduce_full(ctx, call_term)
    if stuck_type_term?(ctx, t_full, name), do: :stuck, else: {:nonstuck, t_full}
  end

  defp unfold_cyclic_once(ctx, d, args) do
    safe_reduce_masked(ctx, Subst.apps_from(d.body, args))
  end

  # Whether a subsequent recursive call `new_args` could unlock a branch of a
  # stuck cyclic spec that `first_args` pruned during specialization.
  # `sty` is a closed top-level definition type, so kind inspection stays in
  # the empty environment to avoid cross-depth de Bruijn capture.
  defp args_may_unlock?(ctx, sty, first_args, new_args) do
    args_may_unlock_loop?(ctx, sty, first_args, new_args)
  end

  defp args_may_unlock_loop?(_ctx, _sty, [], _new_args), do: false

  defp args_may_unlock_loop?(ctx, sty, [fa | f_rest], new_args) do
    {dom, cod} =
      case reduce_ty(ctx, sty, []) do
        {:pi, _q, d, _x, c} ->
          inst_arg = if closed_term?(fa), do: fa, else: :unit
          {d, Subst.inst(c, inst_arg)}

        _ ->
          {nil, nil}
      end

    {na, n_rest} =
      case new_args do
        [h | t] -> {h, t}
        [] -> {nil, []}
      end

    unlock? =
      cond do
        # Type-kind slots cannot be scrutinized by `match` and are walked directly.
        dom != nil and type_kind?(ctx, dom, []) ->
          false

        # An unconstrained variable could not have pruned any `match` branch.
        match?({:var, _}, fa) ->
          false

        na == nil ->
          true

        true ->
          fa_r = safe_reduce_masked(ctx, fa)
          na_r = safe_reduce_masked(ctx, na)
          not (closed_term?(fa_r) and fa_r == na_r)
      end

    unlock? or args_may_unlock_loop?(ctx, cod, f_rest, n_rest)
  end

  defp closed_term?(t), do: not has_var?(t)

  defp has_var?({:var, i}) when is_integer(i), do: true
  defp has_var?(t) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.any?(&has_var?/1)
  defp has_var?(t) when is_list(t), do: Enum.any?(t, &has_var?/1)
  defp has_var?(_), do: false

  # De Bruijn environment: each entry is `{type_or_nil, resolved_val_or_nil}`
  # already weakened to the current scope depth (index 0 is nearest binder).
  defp ext_env(env, ty, val) do
    [
      {safe_wk(ty), safe_wk(val)}
      | Enum.map(env, fn {t, v} -> {safe_wk(t), safe_wk(v)} end)
    ]
  end

  defp env_ty(env, i) do
    case Enum.at(env, i) do
      {ty, _val} -> ty
      nil -> nil
    end
  end

  defp push_unknown_binders(env, 0), do: env

  defp push_unknown_binders(env, n) when n > 0,
    do: push_unknown_binders(ext_env(env, nil, nil), n - 1)

  # Parallel capture-avoiding substitution of known local binder values into
  # a type or small expression, reusing `Muro.Subst.sub/2`.
  defp subst_vals(nil, _env), do: nil

  defp subst_vals(term, env) do
    if Enum.any?(env, fn {_ty, val} -> val != nil end) do
      Subst.sub(
        fn i ->
          case Enum.at(env, i) do
            {_ty, val} when val != nil -> val
            _ -> {:var, i}
          end
        end,
        term
      )
    else
      term
    end
  end

  defp resolve_val(ctx, term, env) do
    if term_within_size?(term, @max_val_nodes) do
      t1 = subst_vals(term, env)
      t2 = safe_reduce_masked(ctx, t1)
      if term_within_size?(t2, @max_val_nodes), do: t2, else: nil
    else
      nil
    end
  end

  defp term_within_size?(term, limit) do
    count_nodes(term, limit) >= 0
  end

  defp count_nodes(_term, rem) when rem < 0, do: -1

  defp count_nodes(t, rem) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.reduce(rem - 1, &count_nodes/2)
  end

  defp count_nodes(t, rem) when is_list(t) do
    Enum.reduce(t, rem - 1, &count_nodes/2)
  end

  defp count_nodes(_leaf, rem), do: rem - 1

  # Mirrors `Muro.Check.check_ty/5`: a kind is `Type` or a Π ending in `Type`
  # (such as `Type → Type`, `Nat → Type`, or `Π (A : Type) → (A → Type) → Type`).
  defp type_kind?(ctx, t, env), do: type_kind?(ctx, t, env, 0)

  defp type_kind?(_ctx, nil, _env, _depth), do: false
  defp type_kind?(_ctx, _t, _env, depth) when depth > 64, do: false

  defp type_kind?(ctx, t, env, depth) do
    case reduce_ty(ctx, t, env) do
      :typ -> true
      {:pi, _q, dom, _x, cod} -> type_kind?(ctx, cod, ext_env(env, dom, nil), depth + 1)
      {:ann, e, _} -> type_kind?(ctx, e, env, depth + 1)
      {:rwt, _eq, _p, e} -> type_kind?(ctx, e, env, depth + 1)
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

  defp shift_nu_vars(nu_vars, 0), do: nu_vars

  defp shift_nu_vars(nu_vars, k) when k > 0 do
    if MapSet.size(nu_vars) == 0 do
      nu_vars
    else
      MapSet.new(nu_vars, &(&1 + k))
    end
  end

  defp push_nu_var(nu_vars), do: MapSet.put(shift_nu_vars(nu_vars, 1), 0)

  # Shared monotone cyclic-spec stepper used by both `live_type` and `erased_type?`.
  # Every cyclic spec advances strictly along:
  #   `nil -> {:calls, seen, 1..@max_cyclic_unroll} -> {:stuck, first_args} -> :generalized`
  # bounding cyclic unfoldings per path by `(@max_cyclic_unroll + 2) * |cyclic_type_specs|`.
  defp step_cyclic_spec(ctx, name, args, active) do
    d = Map.fetch!(ctx.cyclic_spec_defs, name)
    call_term = Subst.apps_from({:def, name}, args)

    case Map.get(active, name) do
      nil ->
        case try_full_whnf_nonstuck(ctx, call_term, name) do
          {:nonstuck, t_full} ->
            {:step, t_full, Map.put(active, name, {:calls, MapSet.new([args]), 1})}

          :stuck ->
            step1 = unfold_cyclic_once(ctx, d, args)

            state =
              if stuck_type_term?(ctx, step1, name),
                do: {:stuck, args},
                else: {:calls, MapSet.new([args]), 1}

            {:step, step1, Map.put(active, name, state)}
        end

      {:calls, seen, count} ->
        cond do
          MapSet.member?(seen, args) ->
            :stop

          count < @max_cyclic_unroll ->
            case try_full_whnf_nonstuck(ctx, call_term, name) do
              {:nonstuck, t_full} ->
                {:step, t_full,
                 Map.put(active, name, {:calls, MapSet.put(seen, args), count + 1})}

              :stuck ->
                {:generalize, d.body, Map.put(active, name, :generalized)}
            end

          true ->
            {:generalize, d.body, Map.put(active, name, :generalized)}
        end

      {:stuck, first_args} ->
        if args_may_unlock?(ctx, d.type, first_args, args) do
          {:generalize, d.body, Map.put(active, name, :generalized)}
        else
          :stop
        end

      :generalized ->
        :stop
    end
  end

  # -- erased_type?: terminating, exhaustive proof-only type predicate -------
  # Recognizes bare proof formers (`I`, `Id`, `PathP`, `Quot`, `Trunc`, `Bisim`),
  # functions returning proofs (`Π ... → Proof`), pairs of proofs (`Proof × Proof`),
  # coinductive proof families (`Always` / `ν` whose non-recursive components are
  # proofs), stuck eliminators whose every branch is a proof, and cyclic proof
  # type families.

  defp erased_type?(ctx, ty, env), do: erased_type?(ctx, ty, env, MapSet.new(), %{})

  defp erased_type?(_ctx, nil, _env, _nu_vars, _active), do: false

  defp erased_type?(ctx, ty, env, nu_vars, active) do
    t0 = ty |> subst_vals(env) |> strip_ty_wrappers()
    t1 = safe_reduce_masked(ctx, t0)
    erased_type_step(ctx, t1, env, nu_vars, active)
  end

  defp erased_type_step(_ctx, :ivl, _env, _nu_vars, _active), do: true

  defp erased_type_step(_ctx, ty, _env, _nu_vars, _active)
       when is_tuple(ty) and elem(ty, 0) in @db_erased_type_tags,
       do: true

  defp erased_type_step(ctx, {:pi, _q, dom, _x, cod}, env, nu_vars, active),
    do: erased_type?(ctx, cod, ext_env(env, dom, nil), shift_nu_vars(nu_vars, 1), active)

  defp erased_type_step(ctx, {:lam, _q, dom, _x, body}, env, nu_vars, active),
    do: erased_type?(ctx, body, ext_env(env, dom, nil), shift_nu_vars(nu_vars, 1), active)

  defp erased_type_step(ctx, {:prod, a, b}, env, nu_vars, active) do
    erased_type?(ctx, a, env, nu_vars, active) and erased_type?(ctx, b, env, nu_vars, active)
  end

  defp erased_type_step(ctx, {:nu, f}, env, nu_vars, active) do
    erased_type?(ctx, f, ext_env(env, nu_kind_of(f), nil), push_nu_var(nu_vars), active)
  end

  defp erased_type_step(ctx, {:ann, e, _}, env, nu_vars, active),
    do: erased_type?(ctx, e, env, nu_vars, active)

  defp erased_type_step(ctx, {:rwt, _eq, _p, e}, env, nu_vars, active),
    do: erased_type?(ctx, e, env, nu_vars, active)

  defp erased_type_step(ctx, {:app, _, _} = ty, env, nu_vars, active) do
    {head, args} = peel_apps(ty, [])
    erased_type_app(ctx, head, args, env, nu_vars, active)
  end

  defp erased_type_step(ctx, elim, env, nu_vars, active)
       when is_tuple(elim) and elem(elim, 0) in @db_elim_tags do
    erased_type_elim?(ctx, elim, [], env, nu_vars, active)
  end

  defp erased_type_step(ctx, {:def, name}, env, nu_vars, active),
    do: erased_type_def(ctx, name, [], env, nu_vars, active)

  defp erased_type_step(_ctx, {:var, i}, _env, nu_vars, _active) when is_integer(i),
    do: MapSet.member?(nu_vars, i)

  defp erased_type_step(_ctx, leaf, _env, _nu_vars, _active) when leaf in @db_leaf_atoms,
    do: false

  defp erased_type_step(_ctx, {:tensor, _, _}, _env, _nu_vars, _active), do: false

  defp erased_type_step(_ctx, {:word, op, _args}, _env, _nu_vars, _active)
       when op == :opt or op in @word_non_opt_atom_ops or
              (is_tuple(op) and elem(op, 0) in [:ty, :lit, :of, :cast, :optk]),
       do: false

  defp erased_type_step(_ctx, {:f32, op, _args}, _env, _nu_vars, _active)
       when op in @f32_unary_ops or op in @f32_binary_ops or op in @f32_cmp_ops or
              (is_tuple(op) and elem(op, 0) == :flit),
       do: false

  defp erased_type_step(_ctx, term, _env, _nu_vars, _active)
       when is_tuple(term) and elem(term, 0) in @db_value_only_tags,
       do: false

  defp erased_type_step(_ctx, other, _env, _nu_vars, _active) do
    raise ArgumentError, "Muro.Prelude: unhandled term in erased_type?: #{inspect(other)}"
  end

  defp erased_type_app(ctx, {:def, name}, args, env, nu_vars, active),
    do: erased_type_def(ctx, name, args, env, nu_vars, active)

  defp erased_type_app(_ctx, {:var, i}, _args, _env, nu_vars, _active) when is_integer(i),
    do: MapSet.member?(nu_vars, i)

  defp erased_type_app(ctx, {:nu, f}, args, env, nu_vars, active) do
    erased_type?(
      ctx,
      Subst.apps_from(f, wk_list(args, 1)),
      ext_env(env, nu_kind_of(f), nil),
      push_nu_var(nu_vars),
      active
    )
  end

  defp erased_type_app(ctx, {:ann, e, _}, args, env, nu_vars, active),
    do: erased_type?(ctx, Subst.apps_from(e, args), env, nu_vars, active)

  defp erased_type_app(ctx, {:rwt, _eq, _p, e}, args, env, nu_vars, active),
    do: erased_type?(ctx, Subst.apps_from(e, args), env, nu_vars, active)

  defp erased_type_app(ctx, elim, args, env, nu_vars, active)
       when is_tuple(elim) and elem(elim, 0) in @db_elim_tags do
    erased_type_elim?(ctx, elim, args, env, nu_vars, active)
  end

  defp erased_type_app(_ctx, {:lam, _, _, _, _}, _args, _env, _nu_vars, _active), do: false

  defp erased_type_app(_ctx, head, _args, _env, _nu_vars, _active)
       when head in @db_leaf_atoms or
              (is_tuple(head) and elem(head, 0) in @db_non_app_head_tags),
       do: false

  defp erased_type_app(_ctx, other, _args, _env, _nu_vars, _active) do
    raise ArgumentError, "Muro.Prelude: unhandled applied head in erased_type?: #{inspect(other)}"
  end

  defp erased_type_elim?(ctx, {:mnat, _e, _p, z, s}, args, env, nu_vars, active) do
    erased_type?(ctx, Subst.apps_from(z, args), env, nu_vars, active) and
      erased_type?(
        ctx,
        Subst.apps_from(s, wk_list(args, 1)),
        ext_env(env, :nat, nil),
        shift_nu_vars(nu_vars, 1),
        active
      )
  end

  defp erased_type_elim?(ctx, {:mdata, e, _p, bs}, args, env, nu_vars, active) do
    {e_ty, _} = walk_term(ctx, e, env, nil, :synth, MapSet.new())
    {d, params, _idxs} = resolve_match_data(ctx, e_ty, bs, env)

    Enum.all?(bs, fn {cname, arity, body} ->
      env_b =
        if d != nil do
          push_ctor_branch_types(ctx, d, cname, params, arity, env)
        else
          push_unknown_binders(env, arity)
        end

      erased_type?(
        ctx,
        Subst.apps_from(body, wk_list(args, arity)),
        env_b,
        shift_nu_vars(nu_vars, arity),
        active
      )
    end)
  end

  defp erased_type_elim?(ctx, {:mwbool, _e, _p, bs}, args, env, nu_vars, active) do
    Enum.all?(bs, fn {_cname, arity, body} ->
      erased_type?(
        ctx,
        Subst.apps_from(body, wk_list(args, arity)),
        push_unknown_binders(env, arity),
        shift_nu_vars(nu_vars, arity),
        active
      )
    end)
  end

  defp erased_type_elim?(ctx, {:mopt, e, _p, bs}, args, env, nu_vars, active) do
    {e_ty, _} = walk_term(ctx, e, env, nil, :synth, MapSet.new())
    pay_ty = opt_payload_type(ctx, e_ty, env)

    Enum.all?(bs, fn
      {"wsome", 1, body} ->
        erased_type?(
          ctx,
          Subst.apps_from(body, wk_list(args, 1)),
          ext_env(env, pay_ty, nil),
          shift_nu_vars(nu_vars, 1),
          active
        )

      {_cname, arity, body} ->
        erased_type?(
          ctx,
          Subst.apps_from(body, wk_list(args, arity)),
          push_unknown_binders(env, arity),
          shift_nu_vars(nu_vars, arity),
          active
        )
    end)
  end

  defp erased_type_elim?(ctx, {:matom, _e, _p, bs}, args, env, nu_vars, active) do
    Enum.all?(bs, fn {_an, body} ->
      erased_type?(ctx, Subst.apps_from(body, args), env, nu_vars, active)
    end)
  end

  defp erased_type_elim?(ctx, {:munit, _e, _p, u}, args, env, nu_vars, active),
    do: erased_type?(ctx, Subst.apps_from(u, args), env, nu_vars, active)

  defp erased_type_elim?(_ctx, {:memp, _e, _p}, _args, _env, _nu_vars, _active), do: true

  defp erased_type_elim?(ctx, {:letp, e, body}, args, env, nu_vars, active) do
    {e_ty, _} = walk_term(ctx, e, env, nil, :synth, MapSet.new())

    {ta, tb} =
      case reduce_ty(ctx, e_ty, env) do
        {:prod, a_ty, b_ty} -> {a_ty, b_ty}
        _ -> {nil, nil}
      end

    env2 = env |> ext_env(ta, nil) |> ext_env(safe_wk(tb), nil)

    erased_type?(
      ctx,
      Subst.apps_from(body, wk_list(args, 2)),
      env2,
      shift_nu_vars(nu_vars, 2),
      active
    )
  end

  defp erased_type_def(ctx, name, args, env, nu_vars, active) do
    if MapSet.member?(ctx.cyclic_type_specs, name) do
      d = Map.fetch!(ctx.cyclic_spec_defs, name)

      case step_cyclic_spec(ctx, name, args, active) do
        {:step, t_next, active1} ->
          erased_type_step(ctx, t_next, env, nu_vars, active1)

        {:generalize, body, active1} ->
          all_pi_type_args_erased?(ctx, args, d.type, env, nu_vars, active) and
            erased_type?(ctx, body, [], MapSet.new(), active1)

        :stop ->
          all_pi_type_args_erased?(ctx, args, d.type, env, nu_vars, active)
      end
    else
      false
    end
  end

  defp all_pi_type_args_erased?(_ctx, [], _ty, _env, _nu_vars, _active), do: true

  defp all_pi_type_args_erased?(ctx, [arg | args], ty, env, nu_vars, active) do
    case reduce_ty(ctx, ty, env) do
      {:pi, _q, dom, _x, cod} ->
        ok? =
          if type_kind?(ctx, dom, env),
            do: erased_type?(ctx, arg, env, nu_vars, active),
            else: true

        ok? and all_pi_type_args_erased?(ctx, args, Subst.inst(cod, arg), env, nu_vars, active)

      nil ->
        erased_type?(ctx, arg, env, nu_vars, active) and
          all_pi_type_args_erased?(ctx, args, nil, env, nu_vars, active)

      _ ->
        true
    end
  end

  # -- live_type: terminating, poison-free, exhaustive type traversal --------

  defp live_type(_ctx, nil, _env, _active, acc), do: acc

  defp live_type(ctx, ty, env, active, acc) do
    t0 = ty |> subst_vals(env) |> strip_ty_wrappers()
    t1 = safe_reduce_masked(ctx, t0)
    live_type_step(ctx, t1, env, active, acc)
  end

  defp live_type_step(ctx, {:app, _, _} = ty, env, active, acc) do
    {head, args} = peel_apps(ty, [])
    live_type_app(ctx, head, args, env, active, acc)
  end

  defp live_type_step(_ctx, ty, _env, _active, acc)
       when is_tuple(ty) and elem(ty, 0) in @db_erased_type_tags,
       do: acc

  defp live_type_step(ctx, {:pi, q, dom, _x, cod}, env, active, acc) do
    acc = if emit_erased_qty?(q), do: acc, else: live_type(ctx, dom, env, active, acc)
    live_type(ctx, cod, ext_env(env, dom, nil), active, acc)
  end

  defp live_type_step(ctx, {:lam, _q, dom, _x, body}, env, active, acc),
    do: live_type(ctx, body, ext_env(env, dom, nil), active, acc)

  defp live_type_step(ctx, {:prod, a, b}, env, active, acc) do
    acc = live_type(ctx, a, env, active, acc)
    live_type(ctx, b, env, active, acc)
  end

  defp live_type_step(ctx, {:nu, f}, env, active, acc),
    do: live_type(ctx, f, ext_env(env, nu_kind_of(f), nil), active, acc)

  defp live_type_step(ctx, {:word, :opt, [a]}, env, active, acc),
    do: live_type(ctx, a, env, active, acc)

  defp live_type_step(ctx, {:tensor, d, _s}, env, active, acc),
    do: live_type(ctx, d, env, active, acc)

  defp live_type_step(ctx, {:ann, e, _}, env, active, acc),
    do: live_type(ctx, e, env, active, acc)

  defp live_type_step(ctx, {:rwt, _eq, _p, e}, env, active, acc),
    do: live_type(ctx, e, env, active, acc)

  defp live_type_step(ctx, elim, env, active, acc)
       when is_tuple(elim) and elem(elim, 0) in @db_elim_tags do
    live_type_elim(ctx, elim, [], env, active, acc)
  end

  defp live_type_step(ctx, {:def, name}, env, active, acc),
    do: walk_def_type_head(ctx, name, [], env, active, acc)

  defp live_type_step(_ctx, {:var, i}, _env, _active, acc) when is_integer(i), do: acc
  defp live_type_step(_ctx, leaf, _env, _active, acc) when leaf in @db_leaf_atoms, do: acc

  defp live_type_step(_ctx, {:word, op, _args}, _env, _active, acc)
       when op in @word_non_opt_atom_ops or
              (is_tuple(op) and elem(op, 0) in [:ty, :lit, :of, :cast, :optk]),
       do: acc

  defp live_type_step(_ctx, {:f32, op, _args}, _env, _active, acc)
       when op in @f32_unary_ops or op in @f32_binary_ops or op in @f32_cmp_ops or
              (is_tuple(op) and elem(op, 0) == :flit),
       do: acc

  defp live_type_step(_ctx, term, _env, _active, acc)
       when is_tuple(term) and elem(term, 0) in @db_value_only_tags,
       do: acc

  defp live_type_step(_ctx, other, _env, _active, _acc) do
    raise ArgumentError, "Muro.Prelude: unhandled term in live_type: #{inspect(other)}"
  end

  defp live_type_app(ctx, {:def, name}, args, env, active, acc),
    do: walk_def_type_head(ctx, name, args, env, active, acc)

  defp live_type_app(ctx, {:var, i}, args, env, active, acc) when is_integer(i) do
    case env_ty(env, i) do
      nil -> Enum.reduce(args, acc, &live_type(ctx, &1, env, active, &2))
      vty -> walk_pi_type_args(ctx, args, vty, env, active, acc)
    end
  end

  defp live_type_app(ctx, {:ann, e, _}, args, env, active, acc),
    do: live_type(ctx, Subst.apps_from(e, args), env, active, acc)

  defp live_type_app(ctx, {:rwt, _eq, _p, e}, args, env, active, acc),
    do: live_type(ctx, Subst.apps_from(e, args), env, active, acc)

  # Only reachable if `Check.reduce` ran out of fuel on a beta-redex; stay
  # structurally smaller to preserve unconditional termination.
  defp live_type_app(ctx, {:lam, _q, dom, _x, body}, [a0 | rest], env, active, acc) do
    acc = if type_kind?(ctx, dom, env), do: live_type(ctx, a0, env, active, acc), else: acc
    acc = Enum.reduce(rest, acc, &live_type(ctx, &1, env, active, &2))
    live_type(ctx, body, ext_env(env, dom, nil), active, acc)
  end

  defp live_type_app(ctx, {:nu, f}, args, env, active, acc) do
    args1 = wk_list(args, 1)
    live_type(ctx, Subst.apps_from(f, args1), ext_env(env, nu_kind_of(f), nil), active, acc)
  end

  defp live_type_app(ctx, elim, args, env, active, acc)
       when is_tuple(elim) and elem(elim, 0) in @db_elim_tags do
    live_type_elim(ctx, elim, args, env, active, acc)
  end

  defp live_type_app(_ctx, head, _args, _env, _active, acc)
       when head in @db_leaf_atoms or
              (is_tuple(head) and elem(head, 0) in @db_non_app_head_tags),
       do: acc

  defp live_type_app(_ctx, other, _args, _env, _active, _acc) do
    raise ArgumentError, "Muro.Prelude: unhandled applied head in live_type: #{inspect(other)}"
  end

  # Distribute any pending type arguments `args` into every branch of a stuck
  # type-level eliminator (weakened by each branch's binder count), so both
  # branches that return `Q-raw` and branches that use or drop `args` are
  # reduced and analyzed with full precision.
  defp live_type_elim(ctx, {:mnat, _e, _p, z, s}, args, env, active, acc) do
    acc = live_type(ctx, Subst.apps_from(z, args), env, active, acc)
    live_type(ctx, Subst.apps_from(s, wk_list(args, 1)), ext_env(env, :nat, nil), active, acc)
  end

  defp live_type_elim(ctx, {:mdata, e, _p, bs}, args, env, active, acc) do
    {e_ty, _} = walk_term(ctx, e, env, nil, :synth, MapSet.new())
    {d, params, _idxs} = resolve_match_data(ctx, e_ty, bs, env)

    Enum.reduce(bs, acc, fn {cname, arity, body}, a ->
      env_b =
        if d != nil do
          push_ctor_branch_types(ctx, d, cname, params, arity, env)
        else
          push_unknown_binders(env, arity)
        end

      live_type(ctx, Subst.apps_from(body, wk_list(args, arity)), env_b, active, a)
    end)
  end

  defp live_type_elim(ctx, {:mwbool, _e, _p, bs}, args, env, active, acc) do
    Enum.reduce(bs, acc, fn {_cname, arity, body}, a ->
      live_type(
        ctx,
        Subst.apps_from(body, wk_list(args, arity)),
        push_unknown_binders(env, arity),
        active,
        a
      )
    end)
  end

  defp live_type_elim(ctx, {:mopt, e, _p, bs}, args, env, active, acc) do
    {e_ty, _} = walk_term(ctx, e, env, nil, :synth, MapSet.new())
    pay_ty = opt_payload_type(ctx, e_ty, env)

    Enum.reduce(bs, acc, fn
      {"wsome", 1, body}, a ->
        live_type(
          ctx,
          Subst.apps_from(body, wk_list(args, 1)),
          ext_env(env, pay_ty, nil),
          active,
          a
        )

      {_cname, arity, body}, a ->
        live_type(
          ctx,
          Subst.apps_from(body, wk_list(args, arity)),
          push_unknown_binders(env, arity),
          active,
          a
        )
    end)
  end

  defp live_type_elim(ctx, {:matom, _e, _p, bs}, args, env, active, acc) do
    Enum.reduce(bs, acc, fn {_an, body}, a ->
      live_type(ctx, Subst.apps_from(body, args), env, active, a)
    end)
  end

  defp live_type_elim(ctx, {:munit, _e, _p, u}, args, env, active, acc) do
    live_type(ctx, Subst.apps_from(u, args), env, active, acc)
  end

  defp live_type_elim(_ctx, {:memp, _e, _p}, _args, _env, _active, acc), do: acc

  defp live_type_elim(ctx, {:letp, e, body}, args, env, active, acc) do
    {e_ty, _} = walk_term(ctx, e, env, nil, :synth, MapSet.new())

    {ta, tb} =
      case reduce_ty(ctx, e_ty, env) do
        {:prod, a_ty, b_ty} -> {a_ty, b_ty}
        _ -> {nil, nil}
      end

    env2 = env |> ext_env(ta, nil) |> ext_env(safe_wk(tb), nil)
    live_type(ctx, Subst.apps_from(body, wk_list(args, 2)), env2, active, acc)
  end

  # Data type arguments at kind-sorted positions (`Type`, `Type → Type`, etc.,
  # regardless of quantity mark such as `-A : Type`) stay live. Value-index
  # arguments (e.g., `Nat` or `Bag-raw Nat` indices) are erased.
  defp walk_data_type_args(_ctx, [], _binders, _env, _active, acc), do: acc

  defp walk_data_type_args(ctx, [arg | args], [{_q, _x, bty} | binders], env, active, acc) do
    acc =
      if type_kind?(ctx, bty, env) do
        live_type(ctx, arg, env, active, acc)
      else
        acc
      end

    walk_data_type_args(ctx, args, binders, env, active, acc)
  end

  defp walk_data_type_args(ctx, [arg | args], [], env, active, acc) do
    acc = live_type(ctx, arg, env, active, acc)
    walk_data_type_args(ctx, args, [], env, active, acc)
  end

  defp walk_def_type_head(ctx, name, args, env, active, acc) do
    case Check.lookup_data(ctx.masked_book, name) do
      {:ok, d} ->
        acc = MapSet.put(acc, name)
        binders = d.params ++ Map.get(d, :indices, [])
        walk_data_type_args(ctx, args, binders, env, active, acc)

      {:error, _} ->
        if MapSet.member?(ctx.cyclic_type_specs, name) do
          live_type_cyclic(ctx, name, args, env, active, acc)
        else
          case lookup_orig_def(ctx, name) do
            {:ok, %{kind: k, type: pty}} when k in [:param, :axiom] ->
              walk_pi_type_args(ctx, args, pty, env, active, acc)

            {:ok, %{mode: :spec, type: sty, body: body}} ->
              # Only reachable if `Check.reduce` ran out of fuel on a non-cyclic spec.
              acc = walk_pi_type_args(ctx, args, sty, env, active, acc)

              if Map.has_key?(active, name) do
                acc
              else
                live_type(ctx, body, [], Map.put(active, name, :generalized), acc)
              end

            _ ->
              acc
          end
        end
    end
  end

  defp live_type_cyclic(ctx, name, args, env, active, acc) do
    d = Map.fetch!(ctx.cyclic_spec_defs, name)

    case step_cyclic_spec(ctx, name, args, active) do
      {:step, t_next, active1} ->
        live_type_step(ctx, t_next, env, active1, acc)

      {:generalize, body, active1} ->
        acc = walk_pi_type_args(ctx, args, d.type, env, active, acc)
        live_type(ctx, body, [], active1, acc)

      :stop ->
        walk_pi_type_args(ctx, args, d.type, env, active, acc)
    end
  end

  defp walk_pi_type_args(_ctx, [], _ty, _env, _active, acc), do: acc

  defp walk_pi_type_args(ctx, [arg | args], ty, env, active, acc) do
    case reduce_ty(ctx, ty, env) do
      {:pi, _q, dom, _x, cod} ->
        acc =
          if type_kind?(ctx, dom, env),
            do: live_type(ctx, arg, env, active, acc),
            else: acc

        walk_pi_type_args(ctx, args, Subst.inst(cod, arg), env, active, acc)

      nil ->
        acc = live_type(ctx, arg, env, active, acc)
        walk_pi_type_args(ctx, args, nil, env, active, acc)

      _ ->
        acc
    end
  end

  # -- walk_term: unified bidirectional de Bruijn traversal & type synthesis -
  # Modes:
  # - `:live`   collect all live `run` mentions and synthesize term type.
  # - `:grade0` inside a `(0, ω)` / `([0, 0], ω)` non-kind argument; skips any
  #             subterm whose expected type is a proof-only `erased_type?`,
  #             while retaining live value components for `Grade.erase_book/1`
  #             backends.
  # - `:synth`  pure type synthesis with zero collection (used for `rewrite`
  #             equations and stuck type-level scrutinees across all 84
  #             `Ast.db` forms).

  defp safe_wk(nil), do: nil
  defp safe_wk(t), do: Subst.wk(t)

  defp safe_wk_n(nil, _n), do: nil
  defp safe_wk_n(t, 0), do: t
  defp safe_wk_n(t, n) when n > 0, do: safe_wk_n(Subst.wk(t), n - 1)

  defp wk_list(ts, 0), do: ts
  defp wk_list(ts, n) when n > 0, do: Enum.map(ts, &safe_wk_n(&1, n))

  defp safe_inst(nil, _arg), do: nil
  defp safe_inst(t, arg), do: Subst.inst(t, arg)

  defp maybe_put(acc, true, name), do: MapSet.put(acc, name)
  defp maybe_put(acc, false, _name), do: acc

  defp maybe_live_type(ctx, ty, env, true, acc), do: live_type(ctx, ty, env, %{}, acc)
  defp maybe_live_type(_ctx, _ty, _env, false, acc), do: acc

  defp walk_term(ctx, term, env, expected, :grade0, acc) do
    if expected != nil and erased_type?(ctx, expected, env) do
      {expected, acc}
    else
      do_walk_term(ctx, term, env, expected, :grade0, acc)
    end
  end

  defp walk_term(ctx, term, env, expected, mode, acc),
    do: do_walk_term(ctx, term, env, expected, mode, acc)

  defp do_walk_term(_ctx, {:var, i}, env, _expected, _mode, acc) when is_integer(i) do
    {env_ty(env, i), acc}
  end

  defp do_walk_term(ctx, {:def, name}, env, expected, mode, acc) do
    collect? = mode != :synth

    case Check.lookup_ctor(ctx.masked_book, name) do
      {:ok, {d, dname, _ci, c}} ->
        acc = acc |> maybe_put(collect?, dname) |> maybe_put(collect?, name)
        ctor_ty = instantiate_ctor_type(ctx, d, c, expected, env)
        {ctor_ty, acc}

      {:error, _} ->
        case lookup_orig_def(ctx, name) do
          {:ok, d} ->
            d_ty = Map.get(d, :type)

            acc =
              if collect? and Map.get(d, :mode) == :spec and type_kind?(ctx, d_ty, env) do
                live_type(ctx, {:def, name}, env, %{}, acc)
              else
                acc
              end

            {d_ty, acc}

          _ ->
            case Check.lookup_data(ctx.masked_book, name) do
              {:ok, _d} -> {:typ, maybe_put(acc, collect?, name)}
              {:error, _} -> {nil, acc}
            end
        end
    end
  end

  defp do_walk_term(ctx, {:lam, q, a_ann, x, body}, env, expected, mode, acc) do
    collect? = mode != :synth

    exp_body =
      case reduce_ty(ctx, expected, env) do
        {:pi, _q1, _a1, _x1, b} -> b
        _ -> nil
      end

    # Every Muro λ carries an explicit domain annotation `a_ann` checked
    # convertible to the expected Π's domain; using `a_ann` prevents a stuck
    # outer expected type from overriding a concrete local binder annotation.
    acc =
      if emit_erased_qty?(q),
        do: acc,
        else: maybe_live_type(ctx, a_ann, env, collect?, acc)

    {body_ty, acc} = walk_term(ctx, body, ext_env(env, a_ann, nil), exp_body, mode, acc)
    res_ty = if body_ty != nil, do: {:pi, q, a_ann, x, body_ty}, else: expected
    {res_ty, acc}
  end

  defp do_walk_term(ctx, {:app, _, _} = term, env, expected, mode, acc) do
    collect? = mode != :synth
    {head, args} = peel_apps(term, [])

    case head do
      {:def, cname} ->
        case Check.lookup_ctor(ctx.masked_book, cname) do
          {:ok, {d, dname, _ci, c}} ->
            acc = acc |> maybe_put(collect?, dname) |> maybe_put(collect?, cname)
            ctor_ty = instantiate_ctor_type(ctx, d, c, expected, env)
            walk_call_args(ctx, args, ctor_ty, env, mode, acc)

          {:error, _} ->
            case Check.lookup_data(ctx.masked_book, cname) do
              {:ok, _d} ->
                acc = maybe_live_type(ctx, term, env, collect?, acc)
                {:typ, acc}

              {:error, _} ->
                case lookup_orig_def(ctx, cname) do
                  {:ok, %{mode: :spec, type: sty}} ->
                    if type_kind?(ctx, sty, env) do
                      acc = maybe_live_type(ctx, term, env, collect?, acc)
                      {inst_pi_args(ctx, sty, args, env), acc}
                    else
                      walk_call_args(ctx, args, sty, env, mode, acc)
                    end

                  {:ok, d} ->
                    walk_call_args(ctx, args, Map.get(d, :type), env, mode, acc)

                  _ ->
                    {head_ty, acc} = walk_term(ctx, head, env, nil, mode, acc)
                    walk_call_args(ctx, args, head_ty, env, mode, acc)
                end
            end
        end

      {:lam, q, dom, _x, body} ->
        [arg | rest] = args

        acc =
          cond do
            not collect? ->
              acc

            type_kind?(ctx, dom, env) ->
              live_type(ctx, arg, env, %{}, acc)

            emit_erased_qty?(q) ->
              acc

            true ->
              acc = live_type(ctx, dom, env, %{}, acc)

              arg_mode =
                if Grade.kernel_qty(q) == :erased, do: :grade0, else: mode

              {_arg_ty, acc} = walk_term(ctx, arg, env, dom, arg_mode, acc)
              acc
          end

        val = resolve_val(ctx, arg, env)
        env1 = ext_env(env, dom, val)

        if rest == [] do
          {body_ty, acc} = walk_term(ctx, body, env1, safe_wk(expected), mode, acc)
          {safe_inst(body_ty, arg), acc}
        else
          rest1 = wk_list(rest, 1)

          {res_ty, acc} =
            walk_term(ctx, Subst.apps_from(body, rest1), env1, safe_wk(expected), mode, acc)

          {safe_inst(res_ty, arg), acc}
        end

      _ ->
        {head_ty, acc} = walk_term(ctx, head, env, nil, mode, acc)
        walk_call_args(ctx, args, head_ty, env, mode, acc)
    end
  end

  defp do_walk_term(ctx, {:ann, e, ty}, env, _expected, mode, acc) do
    if mode == :synth do
      {ty, acc}
    else
      acc = live_type(ctx, ty, env, %{}, acc)
      {_e_ty, acc} = walk_term(ctx, e, env, ty, mode, acc)
      {ty, acc}
    end
  end

  defp do_walk_term(ctx, {:rwt, eq, p, t}, env, expected, mode, acc) do
    {t_exp, res_ty} =
      case infer_eq_endpoints(ctx, eq, env) do
        {lft, rhs} ->
          {Subst.inst(p, rhs), Subst.inst(p, lft)}

        nil ->
          case Subst.strengthen(p) do
            {:ok, p0} -> {p0, p0}
            {:error, _} -> {expected, expected}
          end
      end

    if mode == :synth and res_ty != nil do
      {res_ty, acc}
    else
      {t_ty, acc} = walk_term(ctx, t, env, t_exp, mode, acc)
      {res_ty || t_ty, acc}
    end
  end

  defp do_walk_term(ctx, {:mnat, e, p, z, s}, env, _expected, mode, acc) do
    res_ty = Subst.inst(p, e)

    if mode == :synth do
      {res_ty, acc}
    else
      {_e_ty, acc} = walk_term(ctx, e, env, :nat, mode, acc)
      acc = live_type(ctx, res_ty, env, %{}, acc)
      {_z_ty, acc} = walk_term(ctx, z, env, Subst.inst(p, :ze), mode, acc)
      {_s_ty, acc} = walk_term(ctx, s, ext_env(env, :nat, nil), Subst.mot_suc(p), mode, acc)
      {res_ty, acc}
    end
  end

  defp do_walk_term(ctx, {:mdata, e, p, bs}, env, expected, mode, acc) do
    {e_ty, acc} = walk_term(ctx, e, env, nil, mode, acc)
    {d, params, idxs} = resolve_match_data(ctx, e_ty, bs, env)
    res_ty = match_data_result_type(d, params, idxs, e, p, expected)

    if mode == :synth do
      {res_ty, acc}
    else
      acc = live_type(ctx, res_ty, env, %{}, acc)

      acc =
        if d != nil do
          acc = MapSet.put(acc, d.name)
          np = length(d.params)
          ps = if length(params) == np, do: params, else: List.duplicate(:unit, np)
          mot_fun = first_mot_lam(d, ps, p)

          Enum.reduce(bs, acc, fn {cname, arity, body}, a ->
            a = MapSet.put(a, cname)

            {env_b, branch_exp} =
              mdata_branch_ctx(ctx, d, cname, ps, arity, mot_fun, expected, env)

            {_b_ty, a} = walk_term(ctx, body, env_b, branch_exp, mode, a)
            a
          end)
        else
          Enum.reduce(bs, acc, fn {cname, arity, body}, a ->
            a = MapSet.put(a, cname)
            env_b = push_unknown_binders(env, arity)
            {_b_ty, a} = walk_term(ctx, body, env_b, safe_wk_n(expected, arity), mode, a)
            a
          end)
        end

      {res_ty, acc}
    end
  end

  defp do_walk_term(ctx, {:mwbool, e, p, bs}, env, expected, mode, acc) do
    res_ty = Subst.inst(p, e)

    if mode == :synth do
      {res_ty, acc}
    else
      {_e_ty, acc} = walk_term(ctx, e, env, Word.bool_ty(), mode, acc)
      acc = live_type(ctx, res_ty, env, %{}, acc)

      acc =
        Enum.reduce(bs, acc, fn
          {"wtrue", 0, body}, a ->
            {_b_ty, a} = walk_term(ctx, body, env, Subst.inst(p, Word.bool_tm(true)), mode, a)
            a

          {"wfalse", 0, body}, a ->
            {_b_ty, a} = walk_term(ctx, body, env, Subst.inst(p, Word.bool_tm(false)), mode, a)
            a

          {_cname, arity, body}, a ->
            {_b_ty, a} =
              walk_term(
                ctx,
                body,
                push_unknown_binders(env, arity),
                safe_wk_n(expected, arity),
                mode,
                a
              )

            a
        end)

      {res_ty, acc}
    end
  end

  defp do_walk_term(ctx, {:mopt, e, p, bs}, env, expected, mode, acc) do
    res_ty = Subst.inst(p, e)

    if mode == :synth do
      {res_ty, acc}
    else
      {e_ty, acc} = walk_term(ctx, e, env, nil, mode, acc)
      pay_ty = opt_payload_type(ctx, e_ty, env)
      acc = live_type(ctx, res_ty, env, %{}, acc)

      acc =
        Enum.reduce(bs, acc, fn
          {"wsome", 1, body}, a ->
            {_b_ty, a} =
              walk_term(ctx, body, ext_env(env, pay_ty, nil), Subst.mot_some(p), mode, a)

            a

          {"wnone", 0, body}, a ->
            {_b_ty, a} = walk_term(ctx, body, env, Subst.inst(p, Word.none_tm()), mode, a)
            a

          {_cname, arity, body}, a ->
            {_b_ty, a} =
              walk_term(
                ctx,
                body,
                push_unknown_binders(env, arity),
                safe_wk_n(expected, arity),
                mode,
                a
              )

            a
        end)

      {res_ty, acc}
    end
  end

  defp do_walk_term(ctx, {:matom, e, p, bs}, env, _expected, mode, acc) do
    res_ty = Subst.inst(p, e)

    if mode == :synth do
      {res_ty, acc}
    else
      {_e_ty, acc} = walk_term(ctx, e, env, :atom, mode, acc)
      acc = live_type(ctx, res_ty, env, %{}, acc)

      acc =
        Enum.reduce(bs, acc, fn {aname, body}, a ->
          {_b_ty, a} = walk_term(ctx, body, env, Subst.inst(p, {:atom, aname}), mode, a)
          a
        end)

      {res_ty, acc}
    end
  end

  defp do_walk_term(ctx, {:munit, e, p, u}, env, _expected, mode, acc) do
    res_ty = Subst.inst(p, e)

    if mode == :synth do
      {res_ty, acc}
    else
      {_e_ty, acc} = walk_term(ctx, e, env, :unit, mode, acc)
      acc = live_type(ctx, res_ty, env, %{}, acc)
      {_u_ty, acc} = walk_term(ctx, u, env, Subst.inst(p, :one), mode, acc)
      {res_ty, acc}
    end
  end

  defp do_walk_term(ctx, {:memp, e, p}, env, _expected, mode, acc) do
    res_ty = Subst.inst(p, e)

    if mode == :synth do
      {res_ty, acc}
    else
      {_e_ty, acc} = walk_term(ctx, e, env, :empty, mode, acc)
      acc = live_type(ctx, res_ty, env, %{}, acc)
      {res_ty, acc}
    end
  end

  defp do_walk_term(ctx, {:pair, a, b}, env, expected, mode, acc) do
    {ea, eb} =
      case reduce_ty(ctx, expected, env) do
        {:prod, ta, tb} -> {ta, tb}
        _ -> {nil, nil}
      end

    {ta, acc} = walk_term(ctx, a, env, ea, mode, acc)
    {tb, acc} = walk_term(ctx, b, env, eb, mode, acc)
    res_ty = if ta != nil and tb != nil, do: {:prod, ta, tb}, else: expected
    {res_ty, acc}
  end

  defp do_walk_term(ctx, {:letp, e, body}, env, expected, mode, acc) do
    {e_ty, acc} = walk_term(ctx, e, env, nil, mode, acc)

    {ta, tb} =
      case reduce_ty(ctx, e_ty, env) do
        {:prod, a_ty, b_ty} -> {a_ty, b_ty}
        _ -> {nil, nil}
      end

    {va, vb} =
      case resolve_val(ctx, e, env) do
        {:pair, v1, v2} -> {v1, v2}
        _ -> {nil, nil}
      end

    env2 = env |> ext_env(ta, va) |> ext_env(safe_wk(tb), safe_wk(vb))
    {body_ty, acc} = walk_term(ctx, body, env2, safe_wk_n(expected, 2), mode, acc)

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

  defp do_walk_term(ctx, {:unf, seed, {:lam, q, a_ann, _x, body}}, env, expected, mode, acc) do
    collect? = mode != :synth
    {s_ty, acc} = walk_term(ctx, seed, env, a_ann, mode, acc)

    acc =
      if emit_erased_qty?(q), do: acc, else: maybe_live_type(ctx, a_ann, env, collect?, acc)

    {goal, _fam?} = unf_step_ty(ctx, expected, s_ty || a_ann, env)
    {body_ty, acc} = walk_term(ctx, body, ext_env(env, a_ann, nil), safe_wk(goal), mode, acc)
    res_ty = expected || infer_stream_from_body(ctx, body_ty, ext_env(env, a_ann, nil))
    {res_ty, acc}
  end

  defp do_walk_term(ctx, {:unf, seed, f}, env, expected, mode, acc) do
    {s_ty, acc} = walk_term(ctx, seed, env, nil, mode, acc)
    {goal, fam?} = unf_step_ty(ctx, expected, s_ty, env)

    f_exp =
      cond do
        fam? and goal != nil -> goal
        s_ty != nil and goal != nil -> {:pi, :affine, s_ty, "_", Subst.wk(goal)}
        true -> nil
      end

    {f_ty, acc} = walk_term(ctx, f, env, f_exp, mode, acc)
    res_ty = expected || infer_stream_from_step(ctx, f_ty, seed, env)
    {res_ty, acc}
  end

  defp do_walk_term(ctx, {:ucons, s}, env, expected, mode, acc) do
    {s_ty, acc} = walk_term(ctx, s, env, nil, mode, acc)

    res_ty =
      case unf_step_ty(ctx, s_ty, s_ty, env) do
        {goal, _fam?} when goal != nil -> goal
        _ -> expected
      end

    {res_ty, acc}
  end

  defp do_walk_term(ctx, {tag, ty, z, f, s}, env, _expected, mode, acc)
       when tag in [:bfold, :afold] do
    if mode == :synth do
      {ty, acc}
    else
      acc = live_type(ctx, ty, env, %{}, acc)
      {_z_ty, acc} = walk_term(ctx, z, env, ty, mode, acc)
      fold_ty = fold_fun_ty(ty)
      {_f_ty, acc} = walk_term(ctx, f, env, fold_ty, mode, acc)
      held = if tag == :afold, do: :bytes, else: :slice
      {_s_ty, acc} = walk_term(ctx, s, env, held, mode, acc)
      {ty, acc}
    end
  end

  defp do_walk_term(ctx, {:su, t}, env, _expected, mode, acc) do
    if mode == :synth do
      {:nat, acc}
    else
      {_t_ty, acc} = walk_term(ctx, t, env, :nat, mode, acc)
      {:nat, acc}
    end
  end

  defp do_walk_term(_ctx, :ze, _env, _expected, _mode, acc), do: {:nat, acc}
  defp do_walk_term(_ctx, {:nat, _}, _env, _expected, _mode, acc), do: {:nat, acc}
  defp do_walk_term(_ctx, :one, _env, _expected, _mode, acc), do: {:unit, acc}
  defp do_walk_term(_ctx, {:atom, _}, _env, _expected, _mode, acc), do: {:atom, acc}
  defp do_walk_term(_ctx, {:slit, _}, _env, _expected, _mode, acc), do: {:string, acc}
  defp do_walk_term(_ctx, {:blit, _}, _env, _expected, _mode, acc), do: {:bytes, acc}

  defp do_walk_term(ctx, {:scat, a, b}, env, _expected, mode, acc) do
    if mode == :synth do
      {:string, acc}
    else
      {_, acc} = walk_term(ctx, a, env, :string, mode, acc)
      {_, acc} = walk_term(ctx, b, env, :string, mode, acc)
      {:string, acc}
    end
  end

  defp do_walk_term(ctx, {:slen, a}, env, _expected, mode, acc) do
    if mode == :synth do
      {:nat, acc}
    else
      {_, acc} = walk_term(ctx, a, env, :string, mode, acc)
      {:nat, acc}
    end
  end

  defp do_walk_term(ctx, {:seq, a, b}, env, _expected, mode, acc) do
    if mode == :synth do
      {Word.bool_ty(), acc}
    else
      {_, acc} = walk_term(ctx, a, env, :string, mode, acc)
      {_, acc} = walk_term(ctx, b, env, :string, mode, acc)
      {Word.bool_ty(), acc}
    end
  end

  defp do_walk_term(ctx, {:bcat, a, b}, env, _expected, mode, acc) do
    if mode == :synth do
      {:bytes, acc}
    else
      {_, acc} = walk_term(ctx, a, env, :bytes, mode, acc)
      {_, acc} = walk_term(ctx, b, env, :bytes, mode, acc)
      {:bytes, acc}
    end
  end

  defp do_walk_term(ctx, {tag, a}, env, _expected, mode, acc) when tag in [:blen, :xlen] do
    if mode == :synth do
      {Word.word_ty(:u64), acc}
    else
      {_, acc} = walk_term(ctx, a, env, if(tag == :blen, do: :bytes, else: :slice), mode, acc)
      {Word.word_ty(:u64), acc}
    end
  end

  defp do_walk_term(ctx, {tag, a, b}, env, _expected, mode, acc) when tag in [:beq, :xeq] do
    if mode == :synth do
      {Word.bool_ty(), acc}
    else
      ty = if tag == :beq, do: :bytes, else: :slice
      {_, acc} = walk_term(ctx, a, env, ty, mode, acc)
      {_, acc} = walk_term(ctx, b, env, ty, mode, acc)
      {Word.bool_ty(), acc}
    end
  end

  defp do_walk_term(ctx, {:bsub, s, o, l}, env, _expected, mode, acc) do
    if mode == :synth do
      {:slice, acc}
    else
      {_, acc} = walk_term(ctx, s, env, :slice, mode, acc)
      {_, acc} = walk_term(ctx, o, env, Word.word_ty(:u64), mode, acc)
      {_, acc} = walk_term(ctx, l, env, Word.word_ty(:u64), mode, acc)
      {:slice, acc}
    end
  end

  defp do_walk_term(ctx, {tag, s, i}, env, _expected, mode, acc) when tag in [:bget, :aget] do
    if mode == :synth do
      {{:word, :opt, [Word.word_ty(:u8)]}, acc}
    else
      {_, acc} = walk_term(ctx, s, env, if(tag == :aget, do: :bytes, else: :slice), mode, acc)
      {_, acc} = walk_term(ctx, i, env, Word.word_ty(:u64), mode, acc)
      {{:word, :opt, [Word.word_ty(:u8)]}, acc}
    end
  end

  defp do_walk_term(ctx, {:bunc, s}, env, _expected, mode, acc) do
    if mode == :synth do
      {{:app, {:def, "Maybe"}, {:prod, Word.word_ty(:u8), :slice}}, acc}
    else
      {_, acc} = walk_term(ctx, s, env, :slice, mode, acc)
      {{:app, {:def, "Maybe"}, {:prod, Word.word_ty(:u8), :slice}}, acc}
    end
  end

  defp do_walk_term(ctx, {:sbytes, s}, env, _expected, mode, acc) do
    if mode == :synth do
      {:bytes, acc}
    else
      {_, acc} = walk_term(ctx, s, env, :string, mode, acc)
      {:bytes, acc}
    end
  end

  defp do_walk_term(ctx, {tag, s, b}, env, _expected, mode, acc) when tag in [:btil, :baft] do
    if mode == :synth do
      {:slice, acc}
    else
      {_, acc} = walk_term(ctx, s, env, :slice, mode, acc)
      {_, acc} = walk_term(ctx, b, env, Word.word_ty(:u8), mode, acc)
      {:slice, acc}
    end
  end

  defp do_walk_term(ctx, {tag, x, y}, env, _expected, mode, acc) when tag in [:addi, :muli] do
    if mode == :synth do
      {:i64, acc}
    else
      {_, acc} = walk_term(ctx, x, env, :i64, mode, acc)
      {_, acc} = walk_term(ctx, y, env, :i64, mode, acc)
      {:i64, acc}
    end
  end

  defp do_walk_term(ctx, {:toi64, n}, env, _expected, mode, acc) do
    if mode == :synth do
      {:i64, acc}
    else
      {_, acc} = walk_term(ctx, n, env, :nat, mode, acc)
      {:i64, acc}
    end
  end

  defp do_walk_term(ctx, {:addt, t, u}, env, expected, mode, acc) do
    {t_ty, acc} = walk_term(ctx, t, env, expected, mode, acc)

    if mode == :synth do
      {t_ty || expected, acc}
    else
      {_, acc} = walk_term(ctx, u, env, t_ty || expected, mode, acc)
      {t_ty || expected, acc}
    end
  end

  defp do_walk_term(ctx, {:packi, x, y}, env, _expected, mode, acc) do
    if mode == :synth do
      {{:tensor, :i64, {:word, {:lit, :i64, 2}, []}}, acc}
    else
      {_, acc} = walk_term(ctx, x, env, :i64, mode, acc)
      {_, acc} = walk_term(ctx, y, env, :i64, mode, acc)
      {{:tensor, :i64, {:word, {:lit, :i64, 2}, []}}, acc}
    end
  end

  defp do_walk_term(ctx, {:word, op, args}, env, expected, mode, acc) do
    walk_word_term(ctx, op, args, env, expected, mode, acc)
  end

  defp do_walk_term(ctx, {:f32, op, args}, env, _expected, mode, acc) do
    walk_f32_term(ctx, op, args, env, mode, acc)
  end

  defp do_walk_term(_ctx, :rfl, _env, expected, _mode, acc), do: {expected, acc}
  defp do_walk_term(_ctx, :i0, _env, _expected, _mode, acc), do: {:ivl, acc}
  defp do_walk_term(_ctx, :i1, _env, _expected, _mode, acc), do: {:ivl, acc}
  defp do_walk_term(_ctx, {:hole, _}, _env, expected, _mode, acc), do: {expected, acc}

  # Proof / cubical terms (walled out of live `run`; synthesize exact kernel
  # types in `:synth` mode for `rewrite` equations and stuck scrutinees).
  defp do_walk_term(_ctx, ty, _env, _expected, _mode, acc)
       when is_tuple(ty) and elem(ty, 0) in @db_erased_type_tags,
       do: {:typ, acc}

  defp do_walk_term(ctx, {:papp, p, r}, env, expected, _mode, acc) do
    {pt, _} = walk_term(ctx, p, env, nil, :synth, acc)

    res_ty =
      case reduce_ty(ctx, pt, env) do
        {:pathp, _, a, _, _} -> Subst.inst(a, r)
        _ -> expected
      end

    {res_ty, acc}
  end

  defp do_walk_term(_ctx, {:coe, _r, s, _i, a, _e}, _env, _expected, _mode, acc),
    do: {Subst.inst(a, s), acc}

  defp do_walk_term(
         _ctx,
         {:hcom, _r, _s, _j, a, x, _k0, _u0, _k1, _u1, _jc, _c},
         _env,
         _expected,
         _mode,
         acc
       ),
       do: {Subst.inst(a, x), acc}

  defp do_walk_term(_ctx, {:trec, _a, b, _h, _f, _e}, _env, _expected, _mode, acc),
    do: {b, acc}

  defp do_walk_term(_ctx, {:qind, _a, _r, b, _h, _f, _resp, e}, _env, _expected, _mode, acc),
    do: {{:app, b, e}, acc}

  defp do_walk_term(_ctx, {:pdiscr, _b, _p}, _env, _expected, _mode, acc), do: {:empty, acc}

  defp do_walk_term(_ctx, term, _env, expected, _mode, acc)
       when is_tuple(term) and
              elem(term, 0) in [:plam, :tinc, :tsquash, :qcls, :qeq, :qsquash],
       do: {expected, acc}

  defp do_walk_term(ctx, ty, env, _expected, mode, acc)
       when is_tuple(ty) and elem(ty, 0) in [:pi, :prod, :nu, :tensor] do
    {:typ, maybe_live_type(ctx, ty, env, mode != :synth, acc)}
  end

  defp do_walk_term(_ctx, ty, _env, _expected, _mode, acc)
       when ty in @db_type_leaf_atoms,
       do: {:typ, acc}

  defp do_walk_term(_ctx, other, _env, _expected, _mode, _acc) do
    raise ArgumentError, "Muro.Prelude: unhandled term in live_body: #{inspect(other)}"
  end

  defp walk_word_term(_ctx, op, _args, _env, _expected, _mode, acc) when op in [:link, :law],
    do: {nil, acc}

  defp walk_word_term(_ctx, {:ty, _k}, [], _env, _expected, _mode, acc), do: {:typ, acc}
  defp walk_word_term(_ctx, :bool, [], _env, _expected, _mode, acc), do: {:typ, acc}
  defp walk_word_term(_ctx, {:optk, _k}, [], _env, _expected, _mode, acc), do: {:typ, acc}

  defp walk_word_term(ctx, :opt, [a], env, _expected, mode, acc),
    do: {:typ, maybe_live_type(ctx, a, env, mode != :synth, acc)}

  defp walk_word_term(_ctx, op, [], _env, _expected, _mode, acc) when op in [true, false],
    do: {Word.bool_ty(), acc}

  defp walk_word_term(_ctx, {:lit, k, _}, [], _env, _expected, _mode, acc),
    do: {Word.word_ty(k), acc}

  defp walk_word_term(_ctx, :none, [], _env, expected, _mode, acc), do: {expected, acc}

  defp walk_word_term(ctx, :some, [a], env, expected, mode, acc) do
    pay_exp = opt_payload_type(ctx, expected, env)
    {a_ty, acc} = walk_term(ctx, a, env, pay_exp, mode, acc)
    res_ty = if a_ty != nil, do: {:word, :opt, [a_ty]}, else: expected
    {res_ty, acc}
  end

  defp walk_word_term(ctx, {:of, k}, [n], env, _expected, mode, acc) do
    if mode == :synth do
      {Word.word_ty(k), acc}
    else
      {_, acc} = walk_term(ctx, n, env, :nat, mode, acc)
      {Word.word_ty(k), acc}
    end
  end

  defp walk_word_term(ctx, :ton, [w], env, _expected, mode, acc) do
    if mode == :synth do
      {:nat, acc}
    else
      {_, acc} = walk_term(ctx, w, env, nil, mode, acc)
      {:nat, acc}
    end
  end

  defp walk_word_term(ctx, {:cast, k}, [w], env, _expected, mode, acc) do
    if mode == :synth do
      {Word.word_ty(k), acc}
    else
      {_, acc} = walk_term(ctx, w, env, nil, mode, acc)
      {Word.word_ty(k), acc}
    end
  end

  defp walk_word_term(ctx, :not, [w], env, expected, mode, acc) do
    {wt, acc} = walk_term(ctx, w, env, expected, mode, acc)
    {wt || expected, acc}
  end

  defp walk_word_term(ctx, op, [w, n], env, expected, mode, acc) when op in [:shl, :shr] do
    {wt, acc} = walk_term(ctx, w, env, expected, mode, acc)

    if mode == :synth do
      {wt || expected, acc}
    else
      {_, acc} = walk_term(ctx, n, env, :nat, mode, acc)
      {wt || expected, acc}
    end
  end

  defp walk_word_term(ctx, op, [x, y], env, expected, mode, acc)
       when op in [:add, :sub, :mul, :and, :or, :xor] do
    {xt, acc} = walk_term(ctx, x, env, expected, mode, acc)

    if mode == :synth do
      {xt || expected, acc}
    else
      {_, acc} = walk_term(ctx, y, env, xt || expected, mode, acc)
      {xt || expected, acc}
    end
  end

  defp walk_word_term(ctx, op, [x, y], env, expected, mode, acc)
       when op in [:cadd, :csub, :cmul, :div, :rem] do
    pay_exp = opt_payload_type(ctx, expected, env)
    {xt, acc} = walk_term(ctx, x, env, pay_exp, mode, acc)

    acc =
      if mode == :synth do
        acc
      else
        {_, acc} = walk_term(ctx, y, env, xt || pay_exp, mode, acc)
        acc
      end

    res_ty = if xt != nil, do: {:word, :opt, [xt]}, else: expected
    {res_ty, acc}
  end

  defp walk_word_term(ctx, op, [x, y], env, _expected, mode, acc) when op in [:eq, :lt, :le] do
    if mode == :synth do
      {Word.bool_ty(), acc}
    else
      {xt, acc} = walk_term(ctx, x, env, nil, mode, acc)
      {_, acc} = walk_term(ctx, y, env, xt, mode, acc)
      {Word.bool_ty(), acc}
    end
  end

  defp walk_word_term(_ctx, op, args, _env, _expected, _mode, _acc) do
    raise ArgumentError,
          "Muro.Prelude: unhandled word op #{inspect(op)} with #{length(args)} args"
  end

  defp walk_f32_term(_ctx, {:flit, _}, [], _env, _mode, acc), do: {:f32ty, acc}

  defp walk_f32_term(ctx, op, [a], env, mode, acc) when op in @f32_unary_ops do
    if mode == :synth do
      {:f32ty, acc}
    else
      {_, acc} = walk_term(ctx, a, env, :f32ty, mode, acc)
      {:f32ty, acc}
    end
  end

  defp walk_f32_term(ctx, op, [x, y], env, mode, acc) when op in @f32_binary_ops do
    if mode == :synth do
      {:f32ty, acc}
    else
      {_, acc} = walk_term(ctx, x, env, :f32ty, mode, acc)
      {_, acc} = walk_term(ctx, y, env, :f32ty, mode, acc)
      {:f32ty, acc}
    end
  end

  defp walk_f32_term(ctx, op, [x, y], env, mode, acc) when op in @f32_cmp_ops do
    if mode == :synth do
      {Word.bool_ty(), acc}
    else
      {_, acc} = walk_term(ctx, x, env, :f32ty, mode, acc)
      {_, acc} = walk_term(ctx, y, env, :f32ty, mode, acc)
      {Word.bool_ty(), acc}
    end
  end

  defp walk_f32_term(_ctx, op, args, _env, _mode, _acc) do
    raise ArgumentError,
          "Muro.Prelude: unhandled f32 op #{inspect(op)} with #{length(args)} args"
  end

  defp walk_call_args(_ctx, [], fn_ty, _env, _mode, acc), do: {fn_ty, acc}

  defp walk_call_args(ctx, [arg | rest], fn_ty, env, mode, acc) do
    case reduce_ty(ctx, fn_ty, env) do
      {:pi, q, dom, _x, cod} ->
        acc =
          cond do
            mode == :synth ->
              acc

            # Any argument to a kind-sorted binder (`Type`, `Type → Type`, etc.)
            # is a type/type-family expression regardless of quantity mark
            # (`-A : Type`, `(0, ω) Type`, `([0, 0], ω) Type`).
            type_kind?(ctx, dom, env) ->
              live_type(ctx, arg, env, %{}, acc)

            emit_erased_qty?(q) ->
              acc

            Grade.kernel_qty(q) == :erased ->
              {_arg_ty, acc} = walk_term(ctx, arg, env, dom, :grade0, acc)
              acc

            true ->
              {_arg_ty, acc} = walk_term(ctx, arg, env, dom, mode, acc)
              acc
          end

        walk_call_args(ctx, rest, Subst.inst(cod, arg), env, mode, acc)

      _ ->
        acc =
          if mode == :synth do
            acc
          else
            {_arg_ty, acc} = walk_term(ctx, arg, env, nil, mode, acc)
            acc
          end

        walk_call_args(ctx, rest, nil, env, mode, acc)
    end
  end

  # -- Supporting type-reconstruction helpers (mirroring Muro.Check) ---------

  defp inst_pi_args(_ctx, ty, [], _env), do: ty

  defp inst_pi_args(ctx, ty, [a | rest], env) do
    case reduce_ty(ctx, ty, env) do
      {:pi, _q, _dom, _x, cod} -> inst_pi_args(ctx, Subst.inst(cod, a), rest, env)
      _ -> nil
    end
  end

  defp infer_eq_endpoints(ctx, eq, env) do
    {eq_ty, _} = walk_term(ctx, eq, env, nil, :synth, MapSet.new())

    case reduce_ty(ctx, eq_ty, env) do
      {:idt, _a, lft, rhs} -> {lft, rhs}
      _ -> nil
    end
  end

  # Mirrors `Muro.Check.unf_step/6` for bare `ν` and applied indexed `ν` families.
  defp unf_step_ty(_ctx, nil, _seed_ty, _env), do: {nil, false}

  defp unf_step_ty(ctx, ty, seed_ty, env) do
    case reduce_ty(ctx, ty, env) do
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

  defp infer_stream_from_body(ctx, body_ty, env) do
    case reduce_ty(ctx, body_ty, env) do
      {:prod, a_el, _s2} ->
        case Subst.strengthen(a_el) do
          {:ok, a0} -> {:nu, {:prod, Subst.wk(a0), {:var, 0}}}
          {:error, _} -> nil
        end

      _ ->
        nil
    end
  end

  defp infer_stream_from_step(ctx, f_ty, seed, env) do
    case reduce_ty(ctx, f_ty, env) do
      {:pi, _q, _s1, _x, cod} ->
        case reduce_ty(ctx, Subst.inst(cod, seed), env) do
          {:prod, a_el, _s2} -> {:nu, {:prod, Subst.wk(a_el), {:var, 0}}}
          _ -> nil
        end

      _ ->
        nil
    end
  end

  defp instantiate_ctor_type(ctx, d, c, expected, env) do
    np = length(d.params)

    params =
      case extract_data_app(ctx, expected, env) do
        {^d, ps, _idxs} when length(ps) == np -> ps
        _ -> List.duplicate(:unit, np)
      end

    inst_pi_params(ctx, c.type, params, env)
  end

  defp inst_pi_params(_ctx, ty, [], _env), do: ty

  defp inst_pi_params(ctx, ty, [p | ps], env) do
    case reduce_ty(ctx, ty, env) do
      {:pi, _q, _dom, _x, cod} -> inst_pi_params(ctx, Subst.inst(cod, p), ps, env)
      _ -> ty
    end
  end

  defp extract_data_app(_ctx, nil, _env), do: nil

  defp extract_data_app(ctx, ty, env) do
    {head, args} = ctx |> reduce_ty(ty, env) |> peel_apps([])

    case head do
      {:def, name} ->
        case Check.lookup_data(ctx.masked_book, name) do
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

  defp resolve_match_data(ctx, e_ty, bs, env) do
    case extract_data_app(ctx, e_ty, env) do
      {d, ps, idxs} ->
        {d, ps, idxs}

      nil ->
        case bs do
          [{cname, _, _} | _] ->
            case Check.lookup_ctor(ctx.masked_book, cname) do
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

  # Mirrors `Muro.Check.check_br/12`: extends `env` with each constructor
  # field type and instantiates `mot_fun` at the constructor's target indices
  # and applied constructor term.
  defp mdata_branch_ctx(ctx, d, cname, params, arity, mot_fun, expected, env) do
    case Enum.find(d.ctors, &(&1.name == cname)) do
      nil ->
        {push_unknown_binders(env, arity), safe_wk_n(expected, arity)}

      c ->
        field_tel = inst_pi_params(ctx, c.type, params, env)

        case peel_ctor_branch(ctx, field_tel, arity, env, mot_fun, []) do
          {:ok, env_b, target, mot_b, ctor_args} ->
            np = length(d.params)
            ni = length(Map.get(d, :indices, []))
            {_h, targs} = ctx |> reduce_ty(target, env_b) |> peel_apps([])
            branch_idxs = Enum.drop(targs, np)

            branch_exp =
              if length(branch_idxs) == ni do
                ctor_tm = Subst.apps_from({:def, cname}, ctor_args)
                Subst.apps_from(mot_b, branch_idxs ++ [ctor_tm])
              else
                safe_wk_n(expected, arity)
              end

            {env_b, branch_exp}

          {:fallback, env_b} ->
            {env_b, safe_wk_n(expected, arity)}
        end
    end
  end

  defp peel_ctor_branch(_ctx, target, 0, env, mot, ctor_args),
    do: {:ok, env, target, mot, ctor_args}

  defp peel_ctor_branch(ctx, ty, n, env, mot, ctor_args) when n > 0 do
    case reduce_ty(ctx, ty, env) do
      {:pi, _q, dom, _x, rest} ->
        args1 = Enum.map(ctor_args, &Subst.wk/1) ++ [{:var, 0}]
        peel_ctor_branch(ctx, rest, n - 1, ext_env(env, dom, nil), safe_wk(mot), args1)

      _ ->
        {:fallback, push_unknown_binders(env, n)}
    end
  end

  defp push_ctor_branch_types(ctx, d, cname, params, arity, env) do
    case Enum.find(d.ctors, &(&1.name == cname)) do
      nil ->
        push_unknown_binders(env, arity)

      c ->
        np = length(d.params)
        ps = if length(params) == np, do: params, else: List.duplicate(:unit, np)
        field_tel = inst_pi_params(ctx, c.type, ps, env)
        push_pi_fields(ctx, field_tel, arity, env)
    end
  end

  defp push_pi_fields(_ctx, _ty, 0, env), do: env

  defp push_pi_fields(ctx, ty, n, env) when n > 0 do
    case reduce_ty(ctx, ty, env) do
      {:pi, _q, dom, _x, rest} ->
        push_pi_fields(ctx, rest, n - 1, ext_env(env, dom, nil))

      _ ->
        push_unknown_binders(env, n)
    end
  end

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

  defp opt_payload_type(_ctx, nil, _env), do: nil

  defp opt_payload_type(ctx, ty, env) do
    case reduce_ty(ctx, ty, env) do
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
