defmodule Muro.Ast.Visibility do
  @moduledoc false

  # Central, exhaustive cross-file visibility enforcement for quotient-internal
  # declarations (`quotient_internal: true` and `quotient_raw: true`).
  #
  # Every declaration kind and every AST form produced by `Muro.Parser` is
  # matched explicitly. Any unknown or unhandled declaration kind or AST form
  # raises `ArgumentError` rather than silently bypassing the check.

  alias Muro.{Ast, Print}

  @doc """
  Check every declaration in `book` against quotient-internal names declared
  in other files. Returns `:ok` or `{:error, message}` for the first violation.
  """
  def check_book(book) when is_list(book) do
    internals = Ast.internal_files(book)

    if internals == %{} do
      :ok
    else
      Enum.reduce_while(book, :ok, fn d, :ok ->
        hidden = Ast.hidden_internal_names(internals, Map.get(d, :file))

        if MapSet.size(hidden) == 0 do
          {:cont, :ok}
        else
          case check_decl(d, hidden) do
            :ok ->
              {:cont, :ok}

            {:error, name} ->
              prefix = Print.loc_prefix(Map.get(d, :loc))
              label = decl_label(d)

              {:halt,
               {:error,
                "#{prefix}#{label}#{name} is internal to the file that declares its quotient"}}
          end
        end
      end)
    end
  end

  @doc """
  Collect per-entry cross-file visibility errors across a stripped book (`:doc`
  clauses already removed), keyed by 0-based book index:
  `%{idx => "<name> is internal to the file that declares its quotient"}`.
  """
  def collect_book(book) when is_list(book) do
    internals = Ast.internal_files(book)

    if internals == %{} do
      %{}
    else
      book
      |> Enum.with_index()
      |> Enum.reduce(%{}, fn {d, idx}, acc ->
        hidden = Ast.hidden_internal_names(internals, Map.get(d, :file))

        if MapSet.size(hidden) == 0 do
          acc
        else
          case check_decl(d, hidden) do
            :ok ->
              acc

            {:error, name} ->
              Map.put(acc, idx, "#{name} is internal to the file that declares its quotient")
          end
        end
      end)
    end
  end

  @doc false
  def decl_label(%{kind: :repr, name: name}) when is_binary(name), do: "repr #{name}: "
  def decl_label(%{kind: :contract, family: fam}) when is_binary(fam), do: "contract #{fam}: "
  def decl_label(%{kind: :doc, name: name}) when is_binary(name), do: "doc #{name}: "
  def decl_label(%{name: name}) when is_binary(name), do: "#{name}: "
  def decl_label(_), do: ""

  @doc """
  Check a single declaration `d` against the `hidden` set of quotient-internal
  names from other files. Returns `:ok` or `{:error, offending_name}`.
  """
  def check_decl(d, hidden) when is_map(d) do
    case Map.get(d, :kind, :def) do
      :def ->
        with :ok <- check_term(d.type, [], hidden) do
          check_term(d.body, [], hidden)
        end

      :data ->
        with {:ok, param_env} <- check_telescope(Map.get(d, :params, []), [], hidden),
             {:ok, _idx_env} <- check_telescope(Map.get(d, :indices, []), param_env, hidden) do
          check_all(Map.get(d, :ctors, []), fn %{type: ty} ->
            check_term(ty, param_env, hidden)
          end)
        end

      k when k in [:axiom, :param] ->
        check_term(d.type, [], hidden)

      :doc ->
        check_ref(Map.get(d, :name), hidden)

      :import ->
        :ok

      :repr ->
        with :ok <- check_ref(Map.get(d, :name), hidden) do
          check_repr_shape(Map.get(d, :body), hidden)
        end

      :family ->
        with :ok <- check_ref(Map.get(d, :meeting), hidden),
             :ok <- check_opt_ref(Map.get(d, :key), hidden) do
          check_all(Map.get(d, :rules, []), &check_family_rule(&1, hidden))
        end

      :session ->
        bound = MapSet.new(Map.get(d, :params, []))
        check_session_proto(Map.get(d, :proto), bound, hidden)

      :choreography ->
        check_choreo(Map.get(d, :body), hidden)

      :talk ->
        check_talk(Map.get(d, :body), hidden)

      :conform ->
        with :ok <- check_session_use(Map.get(d, :session), hidden) do
          check_proc(Map.get(d, :proc), MapSet.new(), hidden)
        end

      :read ->
        with :ok <- check_ref(Map.get(d, :endpoint), hidden),
             :ok <- check_ref(Map.get(d, :place), hidden) do
          check_proc(Map.get(d, :proc), MapSet.new(), hidden)
        end

      :prefix ->
        with :ok <- check_session_use(Map.get(d, :session), hidden) do
          check_all(Map.get(d, :moves, []), &check_prefix_move(&1, hidden))
        end

      :temporal ->
        with :ok <- check_ref(Map.get(d, :meeting), hidden) do
          check_formula(Map.get(d, :formula), MapSet.new(), hidden)
        end

      :endpoint ->
        with :ok <- check_session_use(Map.get(d, :session), hidden) do
          check_ref(Map.get(d, :scheme), hidden)
        end

      :meet ->
        with :ok <- check_ref(Map.get(d, :left), hidden) do
          check_ref(Map.get(d, :right), hidden)
        end

      :contract ->
        check_ref(Map.get(d, :family), hidden)

      :place ->
        check_place_rhs(Map.get(d, :place), hidden)

      :scheme ->
        check_scheme_rhs(Map.get(d, :scheme), hidden)

      :move ->
        with :ok <- check_ref(Map.get(d, :scheme), hidden) do
          check_ref(Map.get(d, :place), hidden)
        end

      :seat ->
        with :ok <- check_ref(Map.get(d, :place), hidden) do
          check_ref(Map.get(d, :talk), hidden)
        end

      :link ->
        with :ok <- check_ref(Map.get(d, :left), hidden),
             :ok <- check_ref(Map.get(d, :right), hidden) do
          check_ref(Map.get(d, :talk), hidden)
        end

      :relay ->
        with :ok <- check_etype(Map.get(d, :type), hidden) do
          check_eterm(Map.get(d, :body), MapSet.new(), hidden)
        end

      other ->
        raise ArgumentError,
              "Muro.Ast.Visibility: unhandled declaration kind #{inspect(other)}"
    end
  end

  def check_decl(other, _hidden) do
    raise ArgumentError, "Muro.Ast.Visibility: unhandled declaration #{inspect(other)}"
  end

  # -- Named terms and types -------------------------------------------------

  defp check_telescope(binders, env, hidden) do
    Enum.reduce_while(binders, {:ok, env}, fn
      {_q, x, ty}, {:ok, acc_env} ->
        case check_term(ty, acc_env, hidden) do
          :ok -> {:cont, {:ok, [x | acc_env]}}
          {:error, _} = err -> {:halt, err}
        end

      other, _acc ->
        raise ArgumentError, "Muro.Ast.Visibility: unhandled binder #{inspect(other)}"
    end)
  end

  defp check_term({:var, x}, env, hidden) when is_binary(x) do
    if x in env, do: :ok, else: check_ref(x, hidden)
  end

  defp check_term({:def, x}, _env, hidden) when is_binary(x), do: check_ref(x, hidden)

  defp check_term(atom, _env, _hidden)
       when atom in [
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
            ],
       do: :ok

  defp check_term({:nat, n}, _env, _hidden) when is_integer(n) and n >= 0, do: :ok
  defp check_term({:atom, n}, _env, _hidden) when is_binary(n), do: :ok
  defp check_term({:slit, bin}, _env, _hidden) when is_binary(bin), do: :ok
  defp check_term({:blit, bin}, _env, _hidden) when is_binary(bin), do: :ok
  defp check_term({:hole, _loc}, _env, _hidden), do: :ok

  defp check_term({tag, a}, env, hidden)
       when tag in [
              :su,
              :trunc,
              :tinc,
              :qcls,
              :stream,
              :ucons,
              :slen,
              :blen,
              :xlen,
              :bunc,
              :sbytes,
              :bufty,
              :buflen,
              :toi64
            ] do
    check_term(a, env, hidden)
  end

  defp check_term({tag, a, b}, env, hidden)
       when tag in [
              :app,
              :papp,
              :quot,
              :pdiscr,
              :ann,
              :prod,
              :pair,
              :bisim,
              :scat,
              :seq,
              :bcat,
              :beq,
              :xeq,
              :bget,
              :aget,
              :btil,
              :baft,
              :bufget,
              :tensor,
              :addi,
              :muli,
              :addt,
              :packi,
              :unf
            ] do
    with :ok <- check_term(a, env, hidden), do: check_term(b, env, hidden)
  end

  defp check_term({tag, a, b, c}, env, hidden)
       when tag in [:idt, :tsquash, :qsquash, :always, :bsub, :bufset, :bufswap] do
    with :ok <- check_term(a, env, hidden),
         :ok <- check_term(b, env, hidden),
         do: check_term(c, env, hidden)
  end

  defp check_term({tag, a, b, c, d}, env, hidden) when tag in [:qeq, :bfold, :afold] do
    with :ok <- check_term(a, env, hidden),
         :ok <- check_term(b, env, hidden),
         :ok <- check_term(c, env, hidden),
         do: check_term(d, env, hidden)
  end

  defp check_term({:withbuf, e, n, init, r, f}, env, hidden) do
    check_all([e, n, init, r, f], &check_term(&1, env, hidden))
  end

  defp check_term({:trec, a, b, h, f, e}, env, hidden) do
    check_all([a, b, h, f, e], &check_term(&1, env, hidden))
  end

  defp check_term({:qind, a, r, b, h, f, resp, e}, env, hidden) do
    check_all([a, r, b, h, f, resp, e], &check_term(&1, env, hidden))
  end

  defp check_term({:pi, _q, a, x, b}, env, hidden) do
    with :ok <- check_term(a, env, hidden), do: check_term(b, [x | env], hidden)
  end

  defp check_term({:lam, _q, a, x, t}, env, hidden) do
    with :ok <- check_term(a, env, hidden), do: check_term(t, [x | env], hidden)
  end

  defp check_term({:plam, x, t}, env, hidden), do: check_term(t, [x | env], hidden)

  defp check_term({:pathp, x, ty, a, b}, env, hidden) do
    with :ok <- check_term(ty, [x | env], hidden),
         :ok <- check_term(a, env, hidden),
         do: check_term(b, env, hidden)
  end

  defp check_term({:coe, r, s, i, a, e}, env, hidden) do
    with :ok <- check_term(r, env, hidden),
         :ok <- check_term(s, env, hidden),
         :ok <- check_term(a, [i | env], hidden),
         do: check_term(e, env, hidden)
  end

  defp check_term({:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}, env, hidden) do
    with :ok <- check_term(r, env, hidden),
         :ok <- check_term(s, env, hidden),
         :ok <- check_term(a, [j | env], hidden),
         :ok <- check_term(x, env, hidden),
         :ok <- check_term(u0, [k0 | env], hidden),
         :ok <- check_term(u1, [k1 | env], hidden),
         do: check_term(c, [jc | env], hidden)
  end

  defp check_term({:nu, x, f}, env, hidden), do: check_term(f, [x | env], hidden)

  defp check_term({:rwt, eq, x, p, t}, env, hidden) do
    with :ok <- check_term(eq, env, hidden),
         :ok <- check_term(p, [x | env], hidden),
         do: check_term(t, env, hidden)
  end

  defp check_term({:letp, e, a, b, t}, env, hidden) do
    with :ok <- check_term(e, env, hidden),
         do: check_term(t, [b, a | env], hidden)
  end

  defp check_term({:mnat, e, x, p, z, y, s}, env, hidden) do
    with :ok <- check_term(e, env, hidden),
         :ok <- check_term(p, [x | env], hidden),
         :ok <- check_term(z, env, hidden),
         do: check_term(s, [y | env], hidden)
  end

  defp check_term({:memp, e, x, p}, env, hidden) do
    with :ok <- check_term(e, env, hidden), do: check_term(p, [x | env], hidden)
  end

  defp check_term({:munit, e, x, p, u}, env, hidden) do
    with :ok <- check_term(e, env, hidden),
         :ok <- check_term(p, [x | env], hidden),
         do: check_term(u, env, hidden)
  end

  defp check_term({:matom, e, x, p, bs}, env, hidden) when is_list(bs) do
    with :ok <- check_term(e, env, hidden),
         :ok <- check_term(p, [x | env], hidden) do
      check_all(bs, fn {_name, b} -> check_term(b, env, hidden) end)
    end
  end

  defp check_term({tag, e, x, p, branches}, env, hidden)
       when tag in [:mdata, :mwbool, :mopt] and is_list(branches) do
    with :ok <- check_term(e, env, hidden),
         :ok <- check_term(p, [x | env], hidden) do
      check_all(branches, fn {cname, binders, body} ->
        with :ok <- check_ref(cname, hidden) do
          check_term(body, Enum.reverse(binders) ++ env, hidden)
        end
      end)
    end
  end

  defp check_term({tag, _op, args}, env, hidden) when tag in [:word, :f32] and is_list(args) do
    check_all(args, &check_term(&1, env, hidden))
  end

  defp check_term(other, _env, _hidden) do
    raise ArgumentError, "Muro.Ast.Visibility: unhandled term #{inspect(other)}"
  end

  # -- Repr ------------------------------------------------------------------

  defp check_repr_shape({:ref, name}, hidden) when is_binary(name), do: check_ref(name, hidden)

  defp check_repr_shape({tag, inner}, hidden) when tag in [:list, :optional, :nullable, :signed],
    do: check_repr_shape(inner, hidden)

  defp check_repr_shape({:else, inner, {:ctor, cname}}, hidden) when is_binary(cname) do
    with :ok <- check_repr_shape(inner, hidden), do: check_ref(cname, hidden)
  end

  defp check_repr_shape({:else, inner, {:numeral, _}}, hidden),
    do: check_repr_shape(inner, hidden)

  defp check_repr_shape({:tuple, shapes}, hidden) when is_list(shapes),
    do: check_all(shapes, &check_repr_shape(&1, hidden))

  defp check_repr_shape({:map, _open?, entries}, hidden) when is_list(entries),
    do: check_all(entries, fn {_key, shape} -> check_repr_shape(shape, hidden) end)

  defp check_repr_shape({:map_of, k, v}, hidden) do
    with :ok <- check_repr_shape(k, hidden), do: check_repr_shape(v, hidden)
  end

  defp check_repr_shape({:choice, variants}, hidden) when is_list(variants) do
    check_all(variants, fn {cname, shape} ->
      with :ok <- check_ref(cname, hidden), do: check_repr_shape(shape, hidden)
    end)
  end

  defp check_repr_shape(shape, _hidden)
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
       do: :ok

  defp check_repr_shape({tag, _}, _hidden)
       when tag in [:integer, :integer_string, :atom, :string],
       do: :ok

  defp check_repr_shape({tag, _, _}, _hidden)
       when tag in [:decimal, :decimal_rounded, :decimal_string],
       do: :ok

  defp check_repr_shape(other, _hidden) do
    raise ArgumentError, "Muro.Ast.Visibility: unhandled repr shape #{inspect(other)}"
  end

  # -- Family ----------------------------------------------------------------

  defp check_family_rule(%{ctor: ctor, hold: hold}, hidden) do
    with :ok <- check_ref(ctor, hidden) do
      case hold do
        h when h in [:never, :earlier, :any] ->
          :ok

        {:once, %{until: u}} ->
          check_opt_ref(u, hidden)

        {:named, %{while: ws, until: us}} when is_list(ws) and is_list(us) ->
          with :ok <- check_all(ws, &check_ref(&1, hidden)) do
            check_all(us, &check_ref(&1, hidden))
          end

        other ->
          raise ArgumentError, "Muro.Ast.Visibility: unhandled family hold #{inspect(other)}"
      end
    end
  end

  defp check_family_rule(other, _hidden) do
    raise ArgumentError, "Muro.Ast.Visibility: unhandled family rule #{inspect(other)}"
  end

  # -- Sessions, choreographies, talks, processes, prefixes ------------------

  defp check_session_use(name, hidden) when is_binary(name), do: check_ref(name, hidden)
  defp check_session_use({:dual, ref}, hidden), do: check_session_use(ref, hidden)

  defp check_session_use({:sess, target, args}, hidden)
       when is_binary(target) and is_list(args) do
    with :ok <- check_ref(target, hidden) do
      check_all(args, &check_sexpr(&1, MapSet.new(), hidden))
    end
  end

  defp check_session_use(other, _hidden) do
    raise ArgumentError, "Muro.Ast.Visibility: unhandled session use #{inspect(other)}"
  end

  defp check_session_proto(:end, _bound, _hidden), do: :ok
  defp check_session_proto({:svar, _x}, _bound, _hidden), do: :ok

  defp check_session_proto({:dual, ref}, _bound, hidden) when is_binary(ref),
    do: check_ref(ref, hidden)

  defp check_session_proto({:dual, ref}, bound, hidden),
    do: check_session_proto(ref, bound, hidden)

  defp check_session_proto({:seen, _p, _q, talk}, _bound, hidden), do: check_ref(talk, hidden)

  defp check_session_proto({tag, pay, cont}, bound, hidden) when tag in [:send, :recv] do
    with :ok <- check_pay(pay, hidden), do: check_session_proto(cont, bound, hidden)
  end

  defp check_session_proto({tag, x, pay, cont}, bound, hidden) when tag in [:dsend, :drecv] do
    with :ok <- check_pay(pay, hidden),
         do: check_session_proto(cont, put_bound(bound, x), hidden)
  end

  defp check_session_proto({tag, x, e, cont}, bound, hidden) when tag in [:esend, :erecv] do
    with :ok <- check_bexp(e, bound, hidden),
         do: check_session_proto(cont, put_bound(bound, x), hidden)
  end

  defp check_session_proto({tag, x, s, t}, bound, hidden) when tag in [:isend, :irecv] do
    bound1 = put_bound(bound, x)
    with :ok <- check_session_proto(s, bound1, hidden), do: check_session_proto(t, bound1, hidden)
  end

  defp check_session_proto({tag, s, t}, bound, hidden) when tag in [:choose, :branch] do
    with :ok <- check_session_proto(s, bound, hidden), do: check_session_proto(t, bound, hidden)
  end

  defp check_session_proto({:rec, _x, body}, bound, hidden),
    do: check_session_proto(body, bound, hidden)

  defp check_session_proto({tag, target, args}, bound, hidden)
       when tag in [:sess, :sjump] and is_binary(target) and is_list(args) do
    with :ok <- check_ref(target, hidden) do
      check_all(args, &check_sexpr(&1, bound, hidden))
    end
  end

  defp check_session_proto({:case, scrut, arms}, bound, hidden) when is_list(arms) do
    with :ok <- check_case_scrut(scrut, bound, hidden) do
      check_all(arms, fn {label, proto} ->
        with :ok <- check_opt_ref(label, hidden) do
          check_session_proto(proto, bound, hidden)
        end
      end)
    end
  end

  defp check_session_proto(other, _bound, _hidden) do
    raise ArgumentError, "Muro.Ast.Visibility: unhandled session protocol #{inspect(other)}"
  end

  defp check_case_scrut({:name, var}, bound, hidden) do
    check_case_var(var, bound, hidden)
  end

  defp check_case_scrut({:run, fname, var}, bound, hidden) do
    with :ok <- check_ref(fname, hidden) do
      check_case_var(var, bound, hidden)
    end
  end

  defp check_case_scrut({:run, fname, var, extra}, bound, hidden) when is_list(extra) do
    with :ok <- check_ref(fname, hidden),
         :ok <- check_all(extra, &check_case_var(&1, bound, hidden)) do
      check_case_var(var, bound, hidden)
    end
  end

  defp check_case_scrut(other, _bound, _hidden) do
    raise ArgumentError, "Muro.Ast.Visibility: unhandled case scrutinee #{inspect(other)}"
  end

  defp check_case_var(name, bound, hidden) when is_atom(name) do
    if MapSet.member?(bound, name), do: :ok, else: check_ref(Atom.to_string(name), hidden)
  end

  defp check_case_var(name, bound, hidden) when is_binary(name) do
    if MapSet.member?(bound, name), do: :ok, else: check_ref(name, hidden)
  end

  defp check_case_var(other, _bound, _hidden) do
    raise ArgumentError,
          "Muro.Ast.Visibility: unhandled case scrutinee variable #{inspect(other)}"
  end

  defp check_bexp({:lit, _}, _bound, _hidden), do: :ok

  defp check_bexp({:var, name}, bound, hidden) when is_atom(name) do
    if MapSet.member?(bound, name), do: :ok, else: check_ref(Atom.to_string(name), hidden)
  end

  defp check_bexp(other, _bound, _hidden) do
    raise ArgumentError, "Muro.Ast.Visibility: unhandled bound expression #{inspect(other)}"
  end

  defp check_sexpr({:lit, _}, _bound, _hidden), do: :ok
  defp check_sexpr({:suc, arg}, bound, hidden), do: check_sexpr(arg, bound, hidden)

  defp check_sexpr({:var, name}, bound, hidden) when is_atom(name) do
    if MapSet.member?(bound, name), do: :ok, else: check_ref(Atom.to_string(name), hidden)
  end

  defp check_sexpr({:con, name, args}, bound, hidden) when is_binary(name) and is_list(args) do
    with :ok <- check_ref(name, hidden), do: check_all(args, &check_sexpr(&1, bound, hidden))
  end

  defp check_sexpr(other, _bound, _hidden) do
    raise ArgumentError, "Muro.Ast.Visibility: unhandled session expression #{inspect(other)}"
  end

  defp check_choreo(:end, _hidden), do: :ok

  defp check_choreo({:comm, _a, _b, _label, pay, cont}, hidden) do
    with :ok <- check_pay(pay, hidden), do: check_choreo(cont, hidden)
  end

  defp check_choreo({:choice, _p, branches}, hidden) when is_list(branches) do
    check_all(branches, fn {_label, cont} -> check_choreo(cont, hidden) end)
  end

  defp check_choreo(other, _hidden) do
    raise ArgumentError, "Muro.Ast.Visibility: unhandled choreography node #{inspect(other)}"
  end

  defp check_talk(:over, _hidden), do: :ok
  defp check_talk({:ref, name}, hidden), do: check_ref(name, hidden)

  defp check_talk({:say, _a, _b, pay, cont}, hidden) do
    with :ok <- check_pay(pay, hidden), do: check_talk(cont, hidden)
  end

  defp check_talk({:offer, _a, _b, t0, t1}, hidden) do
    with :ok <- check_talk(t0, hidden), do: check_talk(t1, hidden)
  end

  defp check_talk(other, _hidden) do
    raise ArgumentError, "Muro.Ast.Visibility: unhandled talk node #{inspect(other)}"
  end

  defp check_pay(pay, _hidden) when pay in [:nat, :bit, :unit, :unknown], do: :ok
  defp check_pay({:bnat, _}, _hidden), do: :ok

  defp check_pay({:pair, a, b}, hidden) do
    with :ok <- check_pay(a, hidden), do: check_pay(b, hidden)
  end

  defp check_pay({:vec, elem, _len}, hidden), do: check_pay(elem, hidden)

  defp check_pay({:rec, fields}, hidden) when is_list(fields) do
    check_all(fields, fn {_fname, fty} -> check_pay(fty, hidden) end)
  end

  defp check_pay({:dat, name, args}, hidden) when is_binary(name) and is_list(args) do
    with :ok <- check_ref(name, hidden), do: check_all(args, &check_pay(&1, hidden))
  end

  defp check_pay(other, _hidden) do
    raise ArgumentError, "Muro.Ast.Visibility: unhandled payload type #{inspect(other)}"
  end

  defp check_proc(nil, _bound, _hidden), do: :ok
  defp check_proc(p, _bound, _hidden) when p in [:done, :stop], do: :ok
  defp check_proc({:call, name}, _bound, hidden), do: check_ref(name, hidden)

  defp check_proc({:put, pay, pval, cont}, bound, hidden) do
    with :ok <- check_pay(pay, hidden),
         :ok <- check_pval(pval, bound, hidden),
         do: check_proc(cont, bound, hidden)
  end

  defp check_proc({:get, pay, binder, cont}, bound, hidden) do
    with :ok <- check_pay(pay, hidden),
         do: check_proc(cont, put_bound(bound, binder), hidden)
  end

  defp check_proc({:iget, binder, p, q}, bound, hidden) do
    bound1 = put_bound(bound, binder)
    with :ok <- check_proc(p, bound1, hidden), do: check_proc(q, bound1, hidden)
  end

  defp check_proc({tag, p}, bound, hidden) when tag in [:pick0, :pick1],
    do: check_proc(p, bound, hidden)

  defp check_proc({:cover, p, q}, bound, hidden) do
    with :ok <- check_proc(p, bound, hidden), do: check_proc(q, bound, hidden)
  end

  defp check_proc({:rec, _x, body}, bound, hidden), do: check_proc(body, bound, hidden)

  defp check_proc({:on_fail, recv, reason, arm}, bound, hidden) do
    with :ok <- check_proc(recv, bound, hidden) do
      case reason do
        {pay, binder} ->
          with :ok <- check_pay(pay, hidden),
               do: check_proc(arm, put_bound(bound, binder), hidden)

        nil ->
          check_proc(arm, bound, hidden)

        other ->
          raise ArgumentError, "Muro.Ast.Visibility: unhandled on_fail reason #{inspect(other)}"
      end
    end
  end

  defp check_proc({:match, var, arms}, bound, hidden) when is_list(arms) do
    with :ok <- check_case_var(var, bound, hidden) do
      check_all(arms, fn
        {:arm, cname, binders, body} ->
          with :ok <- check_opt_ref(cname, hidden) do
            bound1 = Enum.reduce(binders, bound, &put_bound(&2, &1))
            check_proc(body, bound1, hidden)
          end

        {:prod, {:pair, bs}, body} ->
          bound1 = Enum.reduce(bs, bound, &put_bound(&2, &1))
          check_proc(body, bound1, hidden)

        {:prod, {:rec, bs}, body} ->
          bound1 = Enum.reduce(bs, bound, fn {_f, x}, b -> put_bound(b, x) end)
          check_proc(body, bound1, hidden)

        body ->
          check_proc(body, bound, hidden)
      end)
    end
  end

  defp check_proc(other, _bound, _hidden) do
    raise ArgumentError, "Muro.Ast.Visibility: unhandled process node #{inspect(other)}"
  end

  defp check_pval(v, _bound, _hidden) when v in [:tt, :b0, :b1], do: :ok
  defp check_pval({:nat, _}, _bound, _hidden), do: :ok

  defp check_pval({:tup, a, b}, bound, hidden) do
    with :ok <- check_pval(a, bound, hidden), do: check_pval(b, bound, hidden)
  end

  defp check_pval({:rec, fields}, bound, hidden) when is_list(fields) do
    check_all(fields, fn {_fname, val} -> check_pval(val, bound, hidden) end)
  end

  defp check_pval({:rep, ix, elem}, bound, hidden) do
    with :ok <- check_pval(ix, bound, hidden), do: check_pval(elem, bound, hidden)
  end

  defp check_pval({:con, name, args}, bound, hidden) when is_binary(name) and is_list(args) do
    with :ok <- check_ref(name, hidden), do: check_all(args, &check_pval(&1, bound, hidden))
  end

  defp check_pval({:var, name}, bound, hidden) when is_atom(name) do
    if MapSet.member?(bound, name), do: :ok, else: check_ref(Atom.to_string(name), hidden)
  end

  defp check_pval(other, _bound, _hidden) do
    raise ArgumentError, "Muro.Ast.Visibility: unhandled process value #{inspect(other)}"
  end

  defp check_prefix_move({:global, :msg, {_a, _b, _label, pay}, _loc}, hidden),
    do: check_pay(pay, hidden)

  defp check_prefix_move({:global, :pick, {_p, _label}, _loc}, _hidden), do: :ok
  defp check_prefix_move({dir, :pick, _b, _loc}, _hidden) when dir in [:send, :recv], do: :ok

  defp check_prefix_move({dir, :data, pval, _loc}, hidden) when dir in [:send, :recv],
    do: check_pval(pval, MapSet.new(), hidden)

  defp check_prefix_move(other, _hidden) do
    raise ArgumentError, "Muro.Ast.Visibility: unhandled prefix move #{inspect(other)}"
  end

  # -- Temporal formulas -----------------------------------------------------

  defp check_formula({:forall, name, ty, inner}, bound, hidden) do
    with :ok <- check_pay(ty, hidden) do
      check_formula(inner, MapSet.put(bound, name), hidden)
    end
  end

  defp check_formula({tag, p}, bound, hidden) when tag in [:always, :eventually, :not] do
    check_formula(p, bound, hidden)
  end

  defp check_formula({tag, p, q}, bound, hidden) when tag in [:leads_to, :imp, :or, :and] do
    with :ok <- check_formula(p, bound, hidden), do: check_formula(q, bound, hidden)
  end

  defp check_formula(b, _bound, _hidden) when is_boolean(b), do: :ok

  defp check_formula({tag, _role}, _bound, _hidden)
       when tag in [:empty, :full, :done, :stopped, :dead],
       do: :ok

  defp check_formula({:member, key}, bound, hidden),
    do: check_tkey(key, bound, hidden)

  defp check_formula({tag, step}, _bound, hidden) when tag in [:opened_once, :resolved_once],
    do: check_ref(step, hidden)

  defp check_formula({tag, key, kind}, bound, hidden)
       when tag in [:opened, :held, :resolved, :some_resolved, :earlier_resolved] do
    with :ok <- check_tkey(key, bound, hidden), do: check_ref(kind, hidden)
  end

  defp check_formula({:head, _role, tval}, bound, hidden), do: check_tval(tval, bound, hidden)

  defp check_formula({:did, key, {:msg, _a, _b, _label, pay}}, bound, hidden) do
    with :ok <- check_tkey(key, bound, hidden), do: check_pay(pay, hidden)
  end

  defp check_formula({:did, key, {:pick, _p, _label}}, bound, hidden),
    do: check_tkey(key, bound, hidden)

  defp check_formula({:at, _role, _n, _verb}, _bound, _hidden), do: :ok
  defp check_formula({:bound, _role, _name}, _bound, _hidden), do: :ok
  defp check_formula({tag, _role, _name, _n}, _bound, _hidden) when tag in [:le, :lt], do: :ok
  defp check_formula({:is, _role, _name, ctor}, _bound, hidden), do: check_ref(ctor, hidden)

  defp check_formula({:eq, _role, _name, tval}, bound, hidden),
    do: check_tval(tval, bound, hidden)

  defp check_formula({:eq2, _r1, _n1, _r2, _n2}, _bound, _hidden), do: :ok

  defp check_formula(other, _bound, _hidden) do
    raise ArgumentError, "Muro.Ast.Visibility: unhandled temporal formula #{inspect(other)}"
  end

  defp check_tkey(name, bound, hidden) when is_binary(name) do
    if MapSet.member?(bound, name), do: :ok, else: check_ref(name, hidden)
  end

  defp check_tkey(other, _bound, _hidden) do
    raise ArgumentError, "Muro.Ast.Visibility: unhandled temporal key #{inspect(other)}"
  end

  defp check_tval({:nat, _}, _bound, _hidden), do: :ok
  defp check_tval(v, _bound, _hidden) when v in [:b0, :b1, :pick0, :pick1], do: :ok

  defp check_tval({:var, name}, bound, hidden) when is_binary(name) do
    if MapSet.member?(bound, name), do: :ok, else: check_ref(name, hidden)
  end

  defp check_tval(other, _bound, _hidden) do
    raise ArgumentError, "Muro.Ast.Visibility: unhandled temporal value #{inspect(other)}"
  end

  # -- Place, scheme, relay --------------------------------------------------

  defp check_place_rhs(:ambient, _hidden), do: :ok
  defp check_place_rhs({:node, name}, hidden), do: check_ref(name, hidden)

  defp check_place_rhs(other, _hidden) do
    raise ArgumentError, "Muro.Ast.Visibility: unhandled place rhs #{inspect(other)}"
  end

  defp check_scheme_rhs(:any, _hidden), do: :ok
  defp check_scheme_rhs({:fixed, name}, hidden), do: check_ref(name, hidden)

  defp check_scheme_rhs(other, _hidden) do
    raise ArgumentError, "Muro.Ast.Visibility: unhandled scheme rhs #{inspect(other)}"
  end

  defp check_etype({:done}, _hidden), do: :ok
  defp check_etype({:sess, _q, name}, hidden), do: check_ref(name, hidden)

  defp check_etype({:arr, _q, dom, cod}, hidden) do
    with :ok <- check_etype(dom, hidden), do: check_etype(cod, hidden)
  end

  defp check_etype(other, _hidden) do
    raise ArgumentError, "Muro.Ast.Visibility: unhandled relay type #{inspect(other)}"
  end

  defp check_eterm({:var, name}, bound, hidden) when is_binary(name) do
    if MapSet.member?(bound, name), do: :ok, else: check_ref(name, hidden)
  end

  defp check_eterm({:lam, _q, name, dom, body}, bound, hidden) do
    with :ok <- check_etype(dom, hidden) do
      check_eterm(body, MapSet.put(bound, name), hidden)
    end
  end

  defp check_eterm({:app, a, b}, bound, hidden) do
    with :ok <- check_eterm(a, bound, hidden), do: check_eterm(b, bound, hidden)
  end

  defp check_eterm({:dual, t}, bound, hidden), do: check_eterm(t, bound, hidden)

  defp check_eterm({:meet, a, b}, bound, hidden) do
    with :ok <- check_eterm(a, bound, hidden), do: check_eterm(b, bound, hidden)
  end

  defp check_eterm(other, _bound, _hidden) do
    raise ArgumentError, "Muro.Ast.Visibility: unhandled relay term #{inspect(other)}"
  end

  # -- Helpers ---------------------------------------------------------------

  defp check_ref(name, hidden) when is_binary(name) do
    if MapSet.member?(hidden, name), do: {:error, name}, else: :ok
  end

  defp check_ref(name, hidden) when is_atom(name) and not is_nil(name) do
    check_ref(Atom.to_string(name), hidden)
  end

  defp check_ref(_other, _hidden), do: :ok

  defp check_opt_ref(nil, _hidden), do: :ok
  defp check_opt_ref(name, hidden), do: check_ref(name, hidden)

  defp check_all(items, fun) when is_list(items) do
    Enum.reduce_while(items, :ok, fn item, :ok ->
      case fun.(item) do
        :ok -> {:cont, :ok}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp put_bound(bound, b) when is_atom(b) and b != :_, do: MapSet.put(bound, b)
  defp put_bound(bound, _), do: bound
end
