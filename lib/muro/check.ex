defmodule Muro.Check do
  @moduledoc """
  Bidirectional checker. Each clause is tagged with its Agda ⊢ constructor
  from `Muro.Check` (`⇒-var-run`, `⇐-refl`, …). There is no promotion.
  """

  alias Muro.{Ast, Grade, Place, Print, Repr, Subst, Word, WordLaw, WordLink}

  # Default fuel. Fuel bounds reduction (whnf, conversion, isData, the
  # index-clash test) and the positivity cover, which spends one unit
  # each time it unfolds a definition. Everything else is structural
  # recursion on the term, as in Agda's Muro.Check.
  # Running out is reported as an error, never as a silently unreduced term.
  @fuel 2000
  @out_of_fuel "out of fuel (the checker gave up reducing; raise the fuel)"

  @doc "The default fuel of `check_sig/2` and `check_def/3`."
  def default_fuel, do: @fuel

  @doc """
  Whether `msg` is the checker's out-of-fuel error.

  Running out of fuel is not a type error and not a failed conversion.
  """
  def out_of_fuel?(msg) when is_binary(msg), do: String.contains?(msg, "out of fuel")

  @doc """
  Weak-head normal form, with the same fuelled reduction as checking.

  `:all` unfolds every definition. `{:error, msg}` is out of fuel.
  A stuck term is `{:ok, term}`.
  """
  def reduce(book, term, fuel \\ @fuel) when is_list(book) and is_integer(fuel) do
    reduce(book, term, fuel, :all)
  end

  @doc false
  def reduce(book, term, fuel, unfold)
      when is_list(book) and is_integer(fuel) and unfold in [:all, :run] do
    whnf(fuel, book, term, unfold)
  end

  @doc """
  The checker's conversion on two de Bruijn terms.

  `:ok` means they convert within `fuel`. `{:error, msg}` means they do
  not, or the checker ran out of fuel. `out_of_fuel?/1` tells those apart.

  A definition applied to arguments is unfolded when that unfolding
  makes progress. While the same application is already being unfolded
  and the match it reduces to does not fire, it is neutral: the
  arguments are compared, and a difference the one unfolding does not
  erase is a conversion failure. Fuel is one budget for that comparison
  and the unfolding that follows it.
  """
  def conv(book, u, v, fuel \\ @fuel) when is_list(book) and is_integer(fuel) do
    conv(fuel, book, [], u, v)
  end

  @doc false
  def with_conv_steps(fun) when is_function(fun, 0) do
    Process.put(:muro_conv_steps, 0)

    try do
      {fun.(), Process.get(:muro_conv_steps)}
    after
      Process.delete(:muro_conv_steps)
    end
  end

  # -- lookup ----------------------------------------------------------------

  # The three lookups read an index of the book, built once per book.
  # Each index keeps the first entry in book order, which is the entry
  # `Enum.find` over the list returned, so a name declared twice
  # resolves as before. The index is kept for the process that is
  # checking and is rebuilt when the book it was built from is not the
  # book asked about (compared structurally, so a stale index is never
  # read).
  @index_key {__MODULE__, :book_index}
  @err_term_key {__MODULE__, :err_term}

  defp book_index(book) do
    case Process.get(@index_key) do
      {:for, ^book, index} ->
        index

      _ ->
        index = build_index(book)
        Process.put(@index_key, {:for, book, index})
        index
    end
  end

  defp build_index(book) do
    # One pass over the book. `op_table/1` indexes the pin targets once,
    # so a book of unrelated definitions stays linear in its length.
    nat_ops = Muro.Emit.NatPrim.op_table(book)

    Enum.reduce(
      book,
      %{defs: %{}, datas: %{}, ctors: %{}, nat_ops: nat_ops, spec_ops: %{}},
      fn d, %{defs: defs} = acc ->
        name = Map.get(d, :name)

        if Map.get(d, :kind, :def) == :data do
          %{acc | ctors: index_ctors(acc.ctors, d), datas: Map.put_new(acc.datas, name, d)}
        else
          spec_ops =
            if not is_map_key(defs, name) and le_spec_def?(d) do
              Map.put(acc.spec_ops, name, :le)
            else
              acc.spec_ops
            end

          %{acc | defs: Map.put_new(defs, name, d), spec_ops: spec_ops}
        end
      end
    )
  end

  # Exact structural match against `std:le.muro`'s `Le` (ignoring binder
  # names). Only the first definition of `name` in book order is checked,
  # and it must be a `spec` def whose body refers only to itself, so a
  # user-defined `Le` with a different body stays on ordinary unfolding.
  defp le_spec_def?(
         %{
           name: name,
           mode: :spec,
           type: {:pi, :affine, :nat, _, {:pi, :affine, :nat, _, :typ}},
           body:
             {:lam, :affine, :nat, _,
              {:lam, :affine, :nat, _,
               {:mnat, {:var, 1}, :typ, :unit,
                {:mnat, {:var, 1}, :typ, :empty,
                 {:app, {:app, {:def, name}, {:var, 1}}, {:var, 0}}}}}}
         } = d
       )
       when is_binary(name) and not is_map_key(d, :kind),
       do: true

  defp le_spec_def?(_), do: false

  # `lookup_ctor` takes the first data type, in book order, that has a
  # constructor of that name, and the first constructor of that name in it.
  defp index_ctors(ctors, %{kind: :data, name: dname, ctors: cs} = d) do
    cs
    |> Enum.with_index()
    |> Enum.reduce(ctors, fn {c, i}, acc -> Map.put_new(acc, c.name, {d, dname, i, c}) end)
  end

  defp index_ctors(ctors, _d), do: ctors

  @doc false
  def lookup_def(book, name) do
    case Map.get(book_index(book).defs, name) do
      nil ->
        {:error, "unknown definition #{name}"}

      # A session shares the book name space and is not a term.
      %{kind: :session} ->
        {:skip, "#{name} is a session, not a definition"}

      %{kind: :conform} ->
        {:skip, "#{name} is a conformance, not a definition"}

      %{kind: :place} ->
        {:skip, "#{name} is a place, not a definition"}

      %{kind: :scheme} ->
        {:skip, "#{name} is a scheme, not a definition"}

      %{kind: :endpoint} ->
        {:skip, "#{name} is an endpoint, not a definition"}

      %{kind: :read} ->
        {:skip, "#{name} is a reading, not a definition"}

      %{kind: :meet} ->
        {:skip, "#{name} is a meeting, not a definition"}

      %{kind: :temporal} ->
        {:skip, "#{name} is a temporal declaration, not a definition"}

      %{kind: :family} ->
        {:skip, "#{name} is a family, not a definition"}

      %{kind: :talk} ->
        {:skip, "#{name} is a talk, not a definition"}

      %{kind: :choreography} ->
        {:skip, "#{name} is a choreography, not a definition"}

      # The data type of the same name is the term. `:skip` would hide it.
      %{kind: :repr} ->
        {:error, "unknown definition #{name}"}

      %{kind: :seat} ->
        {:skip, "#{name} is a seat, not a definition"}

      %{kind: :link} ->
        {:skip, "#{name} is a link, not a definition"}

      %{kind: :relay} ->
        {:skip, "#{name} is an endpoint function, not a definition"}

      %{kind: :prefix} ->
        {:skip, "#{name} is a prefix, not a definition"}

      d ->
        {:ok, d}
    end
  end

  @doc false
  def lookup_data(book, name) do
    case Map.get(book_index(book).datas, name) do
      nil -> {:error, "unknown data type #{name}"}
      d -> {:ok, d}
    end
  end

  @doc false
  def lookup_ctor(book, name) do
    case Map.get(book_index(book).ctors, name) do
      nil -> {:error, "unknown constructor #{name}"}
      found -> {:ok, found}
    end
  end

  defp data_name?(book, name), do: match?({:ok, _}, lookup_data(book, name))
  defp ctor_name?(book, name), do: match?({:ok, _}, lookup_ctor(book, name))

  # A session value may be this application when the definition is `run`.
  # Evidence and spec stay out of the payload.
  defp run_def?(book, name) do
    Enum.any?(book, fn d ->
      Map.get(d, :name) == name and Map.get(d, :mode) == :run and term_def?(d)
    end)
  end

  defp term_def?(book, name) do
    Enum.any?(book, fn d ->
      Map.get(d, :name) == name and Map.get(d, :mode) in [:run, :spec, :evidence] and
        term_def?(d)
    end)
  end

  defp term_def?(%{kind: kind})
       when kind in [
              :data,
              :session,
              :conform,
              :place,
              :scheme,
              :move,
              :endpoint,
              :read,
              :meet,
              :temporal,
              :family,
              :contract,
              :talk,
              :choreography,
              :repr,
              :seat,
              :link,
              :relay,
              :import,
              :param,
              :doc,
              :prefix
            ],
       do: false

  defp term_def?(_), do: true

  # -- context: newest at index 0 -------------------------------------------

  defp ext(gamma, q, a) do
    [{q, Subst.wk(a)} | Enum.map(gamma, fn {q1, a1} -> {q1, Subst.wk(a1)} end)]
  end

  defp bound(gamma, x) do
    case Enum.at(gamma, x) do
      nil -> {:error, "unbound variable"}
      {q, ty} -> {:ok, {q, ty}}
    end
  end

  # The quantity of the predecessor bound by a match on Nat (Agda:
  # Env.predQty): reusable under a reusable variable, affine otherwise.
  # Grade 1 is the `%1` mark, so an unused predecessor is linear.
  defp pred_qty(gamma, {:var, x}) do
    case Enum.at(gamma, x) do
      {q, _} ->
        case Grade.kernel_qty(q) do
          :reuse -> :reuse
          :linear -> :linear
          _ -> :affine
        end

      _ ->
        :affine
    end
  end

  defp pred_qty(_gamma, _e), do: :affine

  # -- rec state -------------------------------------------------------------
  # Each member of a recursive block descends on an argument position of
  # its own (`poss`, name to position). The variable bound by the leading
  # λ at the position of the definition being checked is rec_ok; a field
  # of a match on a rec_ok or smaller variable is smaller (structurally
  # below that argument). A call to a member must be the head of a maximal
  # application spine whose argument at the callee's position is a smaller
  # variable, or the rec_ok argument itself when the callee comes earlier
  # in the book (`order`). check_def tries each assignment of non-erased
  # positions (Agda: RecSt, checkBody).

  defp empty_rec,
    do: %{
      self: nil,
      poss: %{},
      order: %{},
      next_arg: nil,
      smaller: [],
      rec_ok: [],
      names: [],
      guard: false,
      block: MapSet.new()
    }

  defp def_rec(name, poss, block, order) do
    %{
      self: name,
      poss: poss,
      order: order,
      next_arg: Map.get(poss, name),
      smaller: [],
      rec_ok: [],
      names: [],
      guard: false,
      block: block
    }
  end

  defp block_of(%{block: %MapSet{} = block}), do: block

  defp block_of(%{self: name}) when is_binary(name), do: MapSet.new([name])
  defp block_of(_), do: MapSet.new()

  defp in_block?(rs, name), do: MapSet.member?(block_of(rs), name)

  defp push_name(rs, x), do: %{rs | names: [x | Map.get(rs, :names, [])]}

  defp names_of(rs, gamma) do
    names = Map.get(rs, :names, [])
    n = length(gamma)

    cond do
      length(names) >= n -> Enum.take(names, n)
      true -> names ++ Enum.map(length(names)..(n - 1)//1, fn i -> "x#{i}" end)
    end
  end

  defp shown(rs, gamma, t), do: Print.term(t, names_of(rs, gamma))

  defp clear_next(rs), do: %{rs | next_arg: nil}

  defp ext_rec(rs, new_small, new_ok) do
    %{
      rs
      | smaller: [new_small | rs.smaller],
        rec_ok: [new_ok | rs.rec_ok],
        next_arg: nil
    }
  end

  # A leading λ of a definition body binds argument pos when next_arg is 0;
  # erased binders count as positions too (Agda: lamRec).
  defp lam_rec(rs) do
    %{ext_rec(rs, false, rs.next_arg == 0) | next_arg: step_arg(rs.next_arg)}
  end

  defp step_arg(k) when is_integer(k) and k > 0, do: k - 1
  defp step_arg(_), do: nil

  defp at(list, i), do: Enum.at(list, i) == true

  defp scrut_ok(rs, {:var, x}), do: at(rs.rec_ok, x) or at(rs.smaller, x)
  defp scrut_ok(_, _), do: false

  defp smaller_var?(rs, {:var, x}), do: at(rs.smaller, x)
  defp smaller_var?(_, _), do: false

  # The argument the definition being checked descends on, unchanged.
  defp arg_var?(rs, {:var, x}), do: at(rs.rec_ok, x) and not at(rs.smaller, x)
  defp arg_var?(_, _), do: false

  defp earlier?(rs, name) do
    case {Map.fetch(rs.order, name), Map.fetch(rs.order, rs.self)} do
      {{:ok, i}, {:ok, s}} -> i < s
      _ -> false
    end
  end

  # -- uses ------------------------------------------------------------------

  defp u0s(n), do: List.duplicate(:u0, n)
  defp one_hot(n, x, u), do: List.replace_at(u0s(n), x, u)

  defp add_use(:u0, u), do: {:ok, u}
  defp add_use(u, :u0), do: {:ok, u}
  defp add_use(:u1, :u1), do: {:error, "affine variable used twice"}
  defp add_use(:uw, _), do: {:ok, :uw}
  defp add_use(_, :uw), do: {:ok, :uw}

  defp add_uses(us, vs) do
    Enum.zip(us, vs)
    |> Enum.reduce_while({:ok, []}, fn {u, v}, {:ok, acc} ->
      case add_use(u, v) do
        {:ok, w} -> {:cont, {:ok, acc ++ [w]}}
        err -> {:halt, err}
      end
    end)
  end

  defp max_use(:uw, _), do: :uw
  defp max_use(_, :uw), do: :uw
  defp max_use(:u1, _), do: :u1
  defp max_use(_, :u1), do: :u1
  defp max_use(_, _), do: :u0

  defp max_uses(us, vs), do: Enum.zip_with(us, vs, &max_use/2)

  defp combine(m, u, v) when m in [:run, :evidence], do: add_uses(u, v)
  defp combine(:spec, u, _), do: {:ok, List.duplicate(:u0, length(u))}

  defp combine_alt(m, u, v) when m in [:run, :evidence], do: max_uses(u, v)
  defp combine_alt(:spec, u, _), do: List.duplicate(:u0, length(u))

  defp check_bound(m, {:grade, _, _} = q, u), do: check_bound(m, Grade.kernel_qty(q), u)

  defp check_bound(m, :erased, u) when m in [:run, :evidence] and u in [:u1, :uw],
    do: {:error, "erased variable used computationally"}

  defp check_bound(m, :affine, :uw) when m in [:run, :evidence],
    do: {:error, "affine variable used as reusable"}

  # checkArrow (agda/Muro/Arrow.agda). :linear is Mark m1. Its
  # quantity is affine, so a reusable use fails checkBound first.
  # checkMark then refuses a drop in run and evidence.
  defp check_bound(m, :linear, :uw) when m in [:run, :evidence],
    do: {:error, "affine variable used as reusable"}

  defp check_bound(m, :linear, :u0) when m in [:run, :evidence],
    do: {:error, "linear variable unused"}

  defp check_bound(_, _, _), do: :ok

  # The λ mark and the Π mark are the same mark. :linear is m1;
  # :affine is m0, whether the binder was written %0 or left unmarked.
  defp qty_agree(:linear, q) when q != :linear, do: {:error, "λ/Π multiplicity mismatch"}
  defp qty_agree(q, :linear) when q != :linear, do: {:error, "λ/Π multiplicity mismatch"}
  defp qty_agree(q, q), do: :ok
  defp qty_agree(_, _), do: {:error, "λ/Π quantity mismatch"}

  # Using a definition of `from` while checking in `to`.
  # spec ↛ evidence, evidence ↛ run, spec ↛ run.
  defp allowed_def?(from, to) do
    cond do
      from == to -> true
      from == :run -> true
      from == :evidence and to == :spec -> true
      true -> false
    end
  end

  defp infer_var_tax(k, book, gamma, n, x, mode) do
    case bound(gamma, x) do
      {:error, _} = err ->
        err

      {:ok, {:erased, _}} ->
        {:error, "no promotion: erased variable in #{mode} mode"}

      {:ok, {q, ty}} ->
        case Grade.kernel_qty(q) do
          :erased ->
            {:error, "no promotion: erased variable in #{mode} mode"}

          kq ->
            var_tax(k, book, n, x, mode, ty, kq)
        end
    end
  end

  defp var_tax(k, book, n, x, mode, ty, kq) do
    u = if kq == :reuse, do: :uw, else: :u1

    if mode == :run do
      case run_ty(k, book, ty) do
        {:ok, true} -> {:ok, {ty, one_hot(n, x, u)}}
        {:ok, false} -> {:error, "no promotion: variable has a spec type"}
        err -> err
      end
    else
      {:ok, {ty, one_hot(n, x, u)}}
    end
  end

  defp nctx(gamma), do: length(gamma)

  # -- apps / rec ------------------------------------------------------------

  defp apps(t), do: apps(t, [])
  defp apps({:app, f, a}, acc), do: apps(f, [a | acc])
  defp apps(f, acc), do: {f, acc}

  @no_descent "recursive call does not descend on a smaller argument"

  # A maximal application spine headed by a member of the block: the
  # argument at the callee's position must be a smaller variable, or the
  # descended-on argument itself for a callee earlier in the book. A
  # shorter spine has no such argument. head? is infer's: an inner
  # application (the head of a larger spine) is not the maximal spine and
  # is not checked (Agda: checkRec). Spec descends the same way. An
  # evidence self-call under the ν guard is the coinductive step.
  defp check_rec(_mode, true, _rs, _t), do: :ok
  defp check_rec(:evidence, false, %{guard: true}, _t), do: :ok

  defp check_rec(mode, false, rs, t) when mode in [:run, :evidence, :spec] do
    case apps(t) do
      {{:def, name}, args} ->
        if in_block?(rs, name) do
          a = Enum.at(args, Map.get(rs.poss, name, length(args)))

          if a != nil and (smaller_var?(rs, a) or (arg_var?(rs, a) and earlier?(rs, name))),
            do: :ok,
            else: {:error, @no_descent}
        else
          :ok
        end

      _ ->
        :ok
    end
  end

  # The definition being checked may not occur unapplied: passed along, it
  # could be applied to anything. head? is infer's: at the head of a spine
  # it is applied (Agda: selfApplied). Evidence under the ν guard may name
  # itself; that occurrence is the coinductive step. Spec has no such step.
  defp self_applied(_mode, true, _rs, _name), do: :ok

  defp self_applied(mode, false, rs, name) do
    cond do
      not in_block?(rs, name) ->
        :ok

      # The step of an indexed ν. The self-call is the coinductive step.
      mode == :evidence and rs.guard ->
        :ok

      true ->
        {:error, "recursive definition must be applied to its arguments"}
    end
  end

  # The non-erased argument positions of a definition's type, read
  # syntactically: the candidates for the position a self-call descends on.
  defp arg_positions({:pi, q, _, _, b}, j) do
    if(Grade.kernel_qty(q) == :erased, do: [], else: [j]) ++ arg_positions(b, j + 1)
  end

  defp arg_positions(_, _), do: []

  defp whnf_call(k, book, {:app, f, a}, unfold) do
    case whnf(k - 1, book, f, unfold) do
      {:ok, {:lam, q, _, _, t}} -> whnf_app(k - 1, book, q, t, a, unfold)
      {:ok, f1} -> {:ok, {:app, f1, a}}
      err -> err
    end
  end

  # A saturated library Nat run on values this walk can close is the
  # integer `agda/Muro/NatPrim.agda` equates with that run. The run is
  # in `nat_ops` only when it is a `run` and every global it reaches is
  # pinned in this book. `times`, `quot`, and `rem` of a closed zero do
  # not force the other argument.
  #
  # Two misses stay apart. `:miss` means the head is not a pinned Nat
  # run, so the `Le` walk may take one weak-head step. `:pinned_miss`
  # means the head is in `nat_ops` and an argument did not close, or the
  # fuel inside that run ran out. Callers do not step a `:pinned_miss`.
  # Ordinary unfolding then keeps the fuel it was given. Stepping `plus`
  # of a numeral and an open term would walk the successor chain and
  # miss again on every peel.
  defp nat_fast(k, book, t, unfold) do
    case nat_spine(t, []) do
      {:ok, name, args} ->
        idx = book_index(book)

        case Map.get(idx.nat_ops, name) do
          nil ->
            if unfold == :all and Map.get(idx.spec_ops, name) == :le do
              eval_le(k, book, args, unfold)
            else
              :miss
            end

          op ->
            case nat_apply(k, book, op, args, unfold) do
              :miss -> :pinned_miss
              other -> other
            end
        end

      :error ->
        :miss
    end
  end

  defp eval_le(k, book, [m, n], unfold) do
    case close_le(k, book, m, unfold) do
      {:ok, 0} ->
        {:ok, :unit}

      {:ok, mv} ->
        case close_le(k, book, n, unfold) do
          {:ok, nv} -> {:ok, if(mv <= nv, do: :unit, else: :empty)}
          _ -> :miss
        end

      _ ->
        :miss
    end
  end

  defp eval_le(_k, _book, _args, _unfold), do: :miss

  defp nat_spine({:app, f, a}, args), do: nat_spine(f, [a | args])
  defp nat_spine({:def, name}, args) when is_binary(name), do: {:ok, name, args}
  defp nat_spine(_, _), do: :error

  defp nat_apply(k, book, :pred, [n], unfold), do: eval_pred(k, book, n, unfold)
  defp nat_apply(k, book, :times, [n, m], unfold), do: eval_times(k, book, n, m, unfold)
  defp nat_apply(k, book, :quot, [n, d], unfold), do: eval_div(k, book, :quot, n, d, unfold)
  defp nat_apply(k, book, :rem, [n, d], unfold), do: eval_div(k, book, :rem, n, d, unfold)
  defp nat_apply(k, book, :compare, [n, m], unfold), do: eval_compare(k, book, n, m, unfold)

  defp nat_apply(k, book, op, [n, m], unfold) when op in [:plus, :max, :min, :minus],
    do: eval_bin(k, book, op, n, m, unfold)

  defp nat_apply(_, _, _, _, _), do: :miss

  defp eval_pred(k, book, n, unfold) do
    case close_nat(k, book, n, unfold) do
      {:ok, v} -> {:ok, nat_nf(max(v - 1, 0))}
      _ -> :miss
    end
  end

  defp eval_times(k, book, n, m, unfold) do
    case close_nat(k, book, m, unfold) do
      {:ok, 0} ->
        {:ok, nat_nf(0)}

      {:ok, mv} ->
        case close_nat(k, book, n, unfold) do
          {:ok, nv} -> {:ok, nat_nf(nv * mv)}
          _ -> :miss
        end

      _ ->
        :miss
    end
  end

  defp eval_div(k, book, op, n, d, unfold) do
    case close_nat(k, book, d, unfold) do
      {:ok, 0} ->
        {:ok, nat_nf(0)}

      {:ok, dv} ->
        case close_nat(k, book, n, unfold) do
          {:ok, nv} -> {:ok, nat_nf(div_nat(op, nv, dv))}
          _ -> :miss
        end

      _ ->
        :miss
    end
  end

  defp div_nat(:quot, n, d), do: div(n, d)
  defp div_nat(:rem, n, d), do: rem(n, d)

  defp eval_bin(k, book, op, n, m, unfold) do
    case {close_nat(k, book, n, unfold), close_nat(k, book, m, unfold)} do
      {{:ok, nv}, {:ok, mv}} -> {:ok, nat_nf(bin_nat(op, nv, mv))}
      _ -> :miss
    end
  end

  # A literal `0` is `:ze`. A positive literal is `{:nat, n}`. The host
  # result uses those same constructors, so a closed zero and the literal
  # `0` are one normal form.
  defp nat_nf(0), do: :ze
  defp nat_nf(n) when is_integer(n) and n > 0, do: {:nat, n}

  defp bin_nat(:plus, a, b), do: a + b
  defp bin_nat(:max, a, b), do: max(a, b)
  defp bin_nat(:min, a, b), do: min(a, b)
  defp bin_nat(:minus, a, b), do: max(a - b, 0)

  defp eval_compare(k, book, n, m, unfold) do
    case {close_nat(k, book, n, unfold), close_nat(k, book, m, unfold)} do
      {{:ok, nv}, {:ok, mv}} -> {:ok, {:def, cmp_ctor(nv, mv)}}
      _ -> :miss
    end
  end

  defp cmp_ctor(a, b) when a < b, do: "lt"
  defp cmp_ctor(a, b) when a > b, do: "gt"
  defp cmp_ctor(_, _), do: "eq"

  # Already a numeral or a successor spine: no fuel. Anything else spends
  # one step. A library Nat run closes as that integer. `Le` also takes
  # one weak-head step of any other application and closes what comes
  # back. An accumulator returns a successor spine whose tail is still a
  # call; closing that call once makes the first `Le` step a numeral,
  # instead of walking the same spine again on every peel. That step stays
  # out of `plus` and the other Nat runs: a `:pinned_miss` returns
  # immediately, and ordinary unfolding peels those runs as before.
  # Closing both arguments there would evaluate a branching user run at
  # every level. A definition unfolds once when its mode allows it.
  defp close_nat(k, book, t, unfold), do: close_num(k, book, t, unfold, false)

  defp close_le(k, book, t, unfold), do: close_num(k, book, t, unfold, true)

  defp close_num(k, book, t, unfold, step) do
    case Word.nat_closed(t) do
      {:ok, n} -> {:ok, n}
      :error -> close_open(k, book, t, unfold, step)
    end
  end

  defp close_open(0, _book, _t, _unfold, _step), do: {:error, @out_of_fuel}

  defp close_open(k, book, {:su, u}, unfold, step) do
    case close_num(k - 1, book, u, unfold, step) do
      {:ok, n} -> {:ok, n + 1}
      other -> other
    end
  end

  defp close_open(k, book, {:ann, e, _}, unfold, step),
    do: close_num(k - 1, book, e, unfold, step)

  defp close_open(k, book, {:app, f, a} = t, unfold, step) do
    case nat_fast(k - 1, book, t, unfold) do
      {:ok, :ze} ->
        {:ok, 0}

      {:ok, {:nat, n}} when is_integer(n) and n >= 0 ->
        {:ok, n}

      # Not a pinned Nat run. Only the `Le` walk steps. One weak-head
      # step unfolds a user `run` the same way `whnf` would. A stuck
      # call misses instead of stepping the same application again.
      :miss when step ->
        close_app(k - 1, book, f, a, unfold)

      # `:pinned_miss` is a pinned Nat run whose argument did not close.
      # Leave it for ordinary unfolding. A host value that is not a
      # numeral misses the same way.
      _ ->
        :miss
    end
  end

  defp close_open(k, book, {:slen, u}, unfold, _step) do
    case close_str(k - 1, book, u, unfold) do
      {:ok, bin} -> {:ok, Print.scalar_count(bin)}
      other -> other
    end
  end

  defp close_open(k, book, {:def, name}, unfold, step) do
    case lookup_def(book, name) do
      {:ok, %{kind: kind}} when kind in [:param, :axiom] ->
        :miss

      {:ok, %{mode: :run, body: body}} ->
        close_num(k - 1, book, body, unfold, step)

      {:ok, %{body: body}} when unfold == :all ->
        close_num(k - 1, book, body, unfold, step)

      _ ->
        :miss
    end
  end

  defp close_open(_k, _book, _t, _unfold, _step), do: :miss

  defp close_app(k, _book, _f, _a, _unfold) when k <= 0, do: {:error, @out_of_fuel}

  defp close_app(k, book, f, a, unfold) do
    case whnf_call(k, book, {:app, f, a}, unfold) do
      {:ok, {:app, f1, a1}} ->
        if f1 == f and a1 == a do
          :miss
        else
          close_le(k - 1, book, {:app, f1, a1}, unfold)
        end

      {:ok, t1} ->
        close_le(k - 1, book, t1, unfold)

      {:error, _} = err ->
        err
    end
  end

  defp close_str(0, _book, _t, _unfold), do: {:error, @out_of_fuel}
  defp close_str(_k, _book, {:slit, bin}, _unfold) when is_binary(bin), do: {:ok, bin}
  defp close_str(k, book, {:ann, e, _}, unfold), do: close_str(k - 1, book, e, unfold)

  defp close_str(k, book, {:scat, a, b}, unfold) do
    with {:ok, x} <- close_str(k - 1, book, a, unfold),
         {:ok, y} <- close_str(k - 1, book, b, unfold) do
      {:ok, x <> y}
    end
  end

  defp close_str(k, book, {:def, name}, unfold) do
    case lookup_def(book, name) do
      {:ok, %{kind: kind}} when kind in [:param, :axiom] ->
        :miss

      {:ok, %{mode: :run, body: body}} ->
        close_str(k - 1, book, body, unfold)

      {:ok, %{body: body}} when unfold == :all ->
        close_str(k - 1, book, body, unfold)

      _ ->
        :miss
    end
  end

  defp close_str(_k, _book, _t, _unfold), do: :miss

  # -- whnf ------------------------------------------------------------------

  # Weak-head normalisation, fuelled. `{:ok, t}` is a weak-head normal form
  # (or a stuck term); `{:error, msg}` is out of fuel.
  # `:all` unfolds every definition. `:run` unfolds only a `run` definition,
  # which is the value a computed session payload may send.
  defp whnf(k, book, t), do: whnf(k, book, t, :all)

  defp whnf(0, _book, _t, _unfold), do: {:error, @out_of_fuel}

  defp whnf(k, book, {:app, _, _} = t, unfold) do
    case nat_fast(k, book, t, unfold) do
      {:ok, v} ->
        {:ok, v}

      # `:miss` is not a pinned Nat run. `:pinned_miss` is a pinned run
      # whose argument did not close. Both continue with ordinary
      # unfolding, which keeps the fuel this call was given.
      miss when miss in [:miss, :pinned_miss] ->
        whnf_call(k, book, t, unfold)
    end
  end

  defp whnf(k, book, {:mnat, e, p, z, s}, unfold) do
    case whnf(k - 1, book, e, unfold) do
      {:ok, e1} ->
        case Muro.Word.nat_ctor(e1) do
          :ze -> whnf(k - 1, book, z, unfold)
          {:su, u} -> whnf(k - 1, book, Subst.inst(s, u), unfold)
          _ -> {:ok, {:mnat, e1, p, z, s}}
        end

      err ->
        err
    end
  end

  defp whnf(k, book, {:matom, e, p, bs}, unfold) do
    case whnf(k - 1, book, e, unfold) do
      {:ok, {:atom, name}} ->
        case Enum.find(bs, fn {n, _} -> n == name end) do
          {_, b} -> whnf(k - 1, book, b, unfold)
          nil -> {:ok, {:matom, {:atom, name}, p, bs}}
        end

      {:ok, e1} ->
        {:ok, {:matom, e1, p, bs}}

      err ->
        err
    end
  end

  defp whnf(k, book, {:mdata, e, p, bs}, unfold) do
    with {:ok, e1} <- whnf(k - 1, book, e, unfold) do
      case ctor_spine(book, e1) do
        {:ok, {_dname, ci, args}} ->
          case Enum.at(bs, ci) do
            {_n, _ar, b} -> whnf(k - 1, book, Subst.inst_n(b, args), unfold)
            nil -> {:ok, {:mdata, e1, p, bs}}
          end

        :error ->
          {:ok, {:mdata, e1, p, bs}}
      end
    end
  end

  defp whnf(k, book, {:munit, e, p, u}, unfold) do
    case whnf(k - 1, book, e, unfold) do
      {:ok, :one} -> whnf(k - 1, book, u, unfold)
      {:ok, e1} -> {:ok, {:munit, e1, p, u}}
      err -> err
    end
  end

  # Muro.WordElim.elimBool. wtrue takes the first arm, wfalse the second.
  defp whnf(k, book, {:mwbool, e, p, bs}, unfold) do
    case whnf(k - 1, book, e, unfold) do
      {:ok, {:word, true, []} = e1} ->
        whnf_word_arm(k, book, bs, "wtrue", [], {:mwbool, e1, p, bs}, unfold)

      {:ok, {:word, false, []} = e1} ->
        whnf_word_arm(k, book, bs, "wfalse", [], {:mwbool, e1, p, bs}, unfold)

      {:ok, e1} ->
        {:ok, {:mwbool, e1, p, bs}}

      err ->
        err
    end
  end

  # Muro.WordElim.elimOpt. wsome instantiates the payload. wnone takes the second arm.
  defp whnf(k, book, {:mopt, e, p, bs}, unfold) do
    case whnf(k - 1, book, e, unfold) do
      {:ok, {:word, :some, [a]} = e1} ->
        whnf_word_arm(k, book, bs, "wsome", [a], {:mopt, e1, p, bs}, unfold)

      {:ok, {:word, :none, []} = e1} ->
        whnf_word_arm(k, book, bs, "wnone", [], {:mopt, e1, p, bs}, unfold)

      {:ok, e1} ->
        {:ok, {:mopt, e1, p, bs}}

      err ->
        err
    end
  end

  defp whnf(k, book, {:memp, e, p}, unfold) do
    with {:ok, e1} <- whnf(k - 1, book, e, unfold), do: {:ok, {:memp, e1, p}}
  end

  defp whnf(k, book, {:def, name}, unfold) do
    case lookup_def(book, name) do
      # An open param is an assumption. It does not reduce.
      {:ok, %{kind: :param}} ->
        {:ok, {:def, name}}

      # An axiom has no body. It does not reduce.
      {:ok, %{kind: :axiom}} ->
        {:ok, {:def, name}}

      {:ok, %{mode: :run} = d} ->
        whnf(k - 1, book, d.body, unfold)

      {:ok, d} when unfold == :all ->
        whnf(k - 1, book, d.body, unfold)

      _ ->
        {:ok, {:def, name}}
    end
  end

  defp whnf(k, book, {:ann, e, _}, unfold), do: whnf(k - 1, book, e, unfold)

  # ι-letp
  defp whnf(k, book, {:letp, e, t}, unfold) do
    case whnf(k - 1, book, e, unfold) do
      {:ok, {:pair, a, b}} -> whnf(k - 1, book, Subst.inst2(t, a, b), unfold)
      {:ok, e1} -> {:ok, {:letp, e1, t}}
      err -> err
    end
  end

  defp whnf(k, book, {:ucons, e}, unfold) do
    case whnf(k - 1, book, e, unfold) do
      # ι-ucons-r
      {:ok, {:unf, _s, {:pair, h, t}}} ->
        {:ok, {:pair, h, t}}

      # ι-ucons-p
      {:ok, {:unf, s, {:lam, q, a, x, {:pair, h, t}}}} ->
        {:ok, {:pair, Subst.inst(h, s), {:unf, Subst.inst(t, s), {:lam, q, a, x, {:pair, h, t}}}}}

      # ι-ucons-0
      {:ok, {:unf, {:pair, a, b}, {:lam, q, dom, x, {:var, 0}}}} ->
        {:ok, {:pair, a, {:unf, b, {:lam, q, dom, x, {:var, 0}}}}}

      {:ok, {:unf, s, f}} ->
        {:ok, {:ucons, {:unf, s, f}}}

      {:ok, e1} ->
        {:ok, {:ucons, e1}}

      err ->
        err
    end
  end

  # `wsome`, `wnone`, `wtrue`, and `wfalse` are values. A payload is a
  # field, not an input the operation has to reduce. Forcing it here
  # spends fuel on a field the next consumer may never read. A fold
  # reduces a payload the next step reads. Conversion compares payloads
  # when the two words are the same operation.
  defp whnf(_k, _book, {:word, op, _} = t, _unfold) when op in [:some, :none, true, false],
    do: {:ok, t}

  # Arguments share one fuel budget. An empty spine does not spend it,
  # so a nullary word still reduces at fuel 1.
  defp whnf(k, book, {:word, op, ts}, unfold) do
    with {:ok, ts1} <- whnf_words(k - 1, book, ts, unfold) do
      case Muro.Word.step(op, ts1, k - 1) do
        {:ok, r} -> whnf(k - 1, book, r, unfold)
        :stuck -> {:ok, {:word, op, ts1}}
      end
    end
  end

  # A string step spends one fuel on each argument. Two literals compute.
  # Anything else stays stuck and the backend computes it.
  defp whnf(k, book, {:scat, a, b}, unfold) do
    with {:ok, a1} <- whnf(k - 1, book, a, unfold),
         {:ok, b1} <- whnf(k - 1, book, b, unfold) do
      {:ok, scat_step(a1, b1)}
    end
  end

  defp whnf(k, book, {:slen, a}, unfold) do
    with {:ok, a1} <- whnf(k - 1, book, a, unfold), do: {:ok, slen_step(a1)}
  end

  defp whnf(k, book, {:seq, a, b}, unfold) do
    with {:ok, a1} <- whnf(k - 1, book, a, unfold),
         {:ok, b1} <- whnf(k - 1, book, b, unfold) do
      {:ok, seq_step(a1, b1)}
    end
  end

  # A bytes step spends one fuel on each argument. Closed literals
  # compute. Anything else stays stuck and the backend computes it.
  defp whnf(k, book, {:bcat, a, b}, unfold) do
    with {:ok, a1} <- whnf(k - 1, book, a, unfold),
         {:ok, b1} <- whnf(k - 1, book, b, unfold) do
      {:ok, bcat_step(a1, b1)}
    end
  end

  defp whnf(k, book, {:blen, a}, unfold) do
    with {:ok, a1} <- whnf(k - 1, book, a, unfold), do: {:ok, blen_step(a1)}
  end

  defp whnf(k, book, {:xlen, a}, unfold) do
    with {:ok, a1} <- whnf(k - 1, book, a, unfold), do: {:ok, xlen_step(a1)}
  end

  defp whnf(k, book, {:beq, a, b}, unfold) do
    with {:ok, a1} <- whnf(k - 1, book, a, unfold),
         {:ok, b1} <- whnf(k - 1, book, b, unfold) do
      {:ok, beq_step(a1, b1)}
    end
  end

  defp whnf(k, book, {:xeq, a, b}, unfold) do
    with {:ok, a1} <- whnf(k - 1, book, a, unfold),
         {:ok, b1} <- whnf(k - 1, book, b, unfold) do
      {:ok, xeq_step(a1, b1)}
    end
  end

  defp whnf(k, book, {:bsub, s, off, len}, unfold) do
    with {:ok, s1} <- whnf(k - 1, book, s, unfold),
         {:ok, o1} <- whnf(k - 1, book, off, unfold),
         {:ok, n1} <- whnf(k - 1, book, len, unfold) do
      {:ok, bsub_step(s1, o1, n1)}
    end
  end

  defp whnf(k, book, {:bget, s, i}, unfold) do
    with {:ok, s1} <- whnf(k - 1, book, s, unfold),
         {:ok, i1} <- whnf(k - 1, book, i, unfold) do
      {:ok, bget_step(s1, i1)}
    end
  end

  defp whnf(k, book, {:aget, s, i}, unfold) do
    with {:ok, s1} <- whnf(k - 1, book, s, unfold),
         {:ok, i1} <- whnf(k - 1, book, i, unfold) do
      {:ok, aget_step(s1, i1)}
    end
  end

  defp whnf(k, book, {:bunc, s}, unfold) do
    with {:ok, s1} <- whnf(k - 1, book, s, unfold), do: {:ok, bunc_step(s1)}
  end

  defp whnf(k, book, {:sbytes, s}, unfold) do
    with {:ok, s1} <- whnf(k - 1, book, s, unfold), do: {:ok, sbytes_step(s1)}
  end

  defp whnf(k, book, {:btil, s, b}, unfold) do
    with {:ok, s1} <- whnf(k - 1, book, s, unfold),
         {:ok, b1} <- whnf(k - 1, book, b, unfold) do
      {:ok, btil_step(s1, b1)}
    end
  end

  defp whnf(k, book, {:baft, s, b}, unfold) do
    with {:ok, s1} <- whnf(k - 1, book, s, unfold),
         {:ok, b1} <- whnf(k - 1, book, b, unfold) do
      {:ok, baft_step(s1, b1)}
    end
  end

  defp whnf(k, book, {tag, ty, z, f, s}, unfold) when tag in [:bfold, :afold] do
    plan = acc_plan(book, f)

    with {:ok, z1} <- whnf(k - 1, book, z, unfold),
         {:ok, z1} <- whnf_acc(k - 1, book, z1, unfold, 0, plan),
         {:ok, s1} <- whnf(k - 1, book, s, unfold) do
      fold_memo(k - 1, book, tag, ty, z1, f, s1, unfold, plan)
    end
  end

  defp whnf(k, book, {:withbuf, e, len, init, r, f}, unfold) do
    with {:ok, e1} <- whnf(k - 1, book, e, unfold),
         {:ok, len1} <- whnf(k - 1, book, len, unfold),
         {:ok, init1} <- whnf(k - 1, book, init, unfold) do
      case {buf_elem_of(e1), Muro.Bytes.u64_of(len1), word_lit_of(init1)} do
        {{:ok, ek}, {:ok, n}, {:ok, ek, v}} ->
          if n >= k - 1 do
            {:error, @out_of_fuel}
          else
            vs = List.duplicate(v, n) |> List.to_tuple()
            whnf(k - n - 1, book, {:app, f, {:buflit, ek, vs}}, unfold)
          end

        _ ->
          {:ok, {:withbuf, e1, len1, init1, r, f}}
      end
    end
  end

  defp whnf(k, book, {:buflen, b}, unfold) do
    with {:ok, b1} <- whnf(k - 1, book, b, unfold) do
      case b1 do
        {:buflit, ek, vs} -> {:ok, {:pair, u64_lit(tuple_size(vs)), {:buflit, ek, vs}}}
        _ -> {:ok, {:buflen, b1}}
      end
    end
  end

  defp whnf(k, book, {:bufget, b, i}, unfold) do
    with {:ok, b1} <- whnf(k - 1, book, b, unfold),
         {:ok, i1} <- whnf(k - 1, book, i, unfold) do
      {:ok, bufget_step(b1, i1)}
    end
  end

  defp whnf(k, book, {:bufset, b, i, v}, unfold) do
    with {:ok, b1} <- whnf(k - 1, book, b, unfold),
         {:ok, i1} <- whnf(k - 1, book, i, unfold),
         {:ok, v1} <- whnf(k - 1, book, v, unfold) do
      {:ok, bufset_step(b1, i1, v1)}
    end
  end

  defp whnf(k, book, {:bufswap, b, i, v}, unfold) do
    with {:ok, b1} <- whnf(k - 1, book, b, unfold),
         {:ok, i1} <- whnf(k - 1, book, i, unfold),
         {:ok, v1} <- whnf(k - 1, book, v, unfold) do
      {:ok, bufswap_step(b1, i1, v1)}
    end
  end

  # An F32 operator does not step. whnf returns the node.
  defp whnf(_k, _book, {:f32, _, _} = t, _unfold), do: {:ok, t}

  defp whnf(k, book, {:papp, p, r}, unfold) do
    case whnf(k - 1, book, p, unfold) do
      {:ok, {:plam, _, t}} -> whnf(k - 1, book, Subst.inst(t, r), unfold)
      {:ok, p1} -> {:ok, {:papp, p1, r}}
      err -> err
    end
  end

  defp whnf(k, book, {:coe, r, s, i, a, e}, unfold) do
    case whnf(k - 1, book, r, unfold) do
      {:ok, r1} when r1 in [:i0, :i1] ->
        case whnf(k - 1, book, s, unfold) do
          {:ok, ^r1} ->
            whnf(k - 1, book, e, unfold)

          {:ok, s1} when s1 in [:i0, :i1] ->
            whnf_coe_opp(k - 1, book, r1, s1, i, a, e, unfold)

          {:ok, s1} ->
            {:ok, {:coe, r1, s1, i, a, e}}

          err ->
            err
        end

      {:ok, r1} ->
        {:ok, {:coe, r1, s, i, a, e}}

      err ->
        err
    end
  end

  defp whnf(k, book, {:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}, unfold) do
    case whnf(k - 1, book, r, unfold) do
      {:ok, r1} when r1 in [:i0, :i1] ->
        case whnf(k - 1, book, s, unfold) do
          {:ok, ^r1} ->
            whnf(k - 1, book, Subst.inst(c, x), unfold)

          {:ok, s1} when s1 in [:i0, :i1] ->
            case whnf(k - 1, book, x, unfold) do
              {:ok, :i0} -> whnf(k - 1, book, Subst.inst(u0, s1), unfold)
              {:ok, :i1} -> whnf(k - 1, book, Subst.inst(u1, s1), unfold)
              {:ok, x1} -> {:ok, {:hcom, r1, s1, j, a, x1, k0, u0, k1, u1, jc, c}}
              err -> err
            end

          {:ok, s1} ->
            {:ok, {:hcom, r1, s1, j, a, x, k0, u0, k1, u1, jc, c}}

          err ->
            err
        end

      {:ok, r1} ->
        {:ok, {:hcom, r1, s, j, a, x, k0, u0, k1, u1, jc, c}}

      err ->
        err
    end
  end

  defp whnf(k, book, {:tsquash, x, y, r}, unfold) do
    case whnf(k - 1, book, r, unfold) do
      {:ok, :i0} -> whnf(k - 1, book, x, unfold)
      {:ok, :i1} -> whnf(k - 1, book, y, unfold)
      {:ok, r1} -> {:ok, {:tsquash, x, y, r1}}
      err -> err
    end
  end

  defp whnf(k, book, {:trec, a, b, h, f, e}, unfold) do
    case whnf(k - 1, book, e, unfold) do
      {:ok, {:tinc, v}} -> whnf(k - 1, book, {:app, f, v}, unfold)
      {:ok, e1} -> {:ok, {:trec, a, b, h, f, e1}}
      err -> err
    end
  end

  defp whnf(k, book, {:qeq, a, b, rel, r}, unfold) do
    case whnf(k - 1, book, r, unfold) do
      {:ok, :i0} -> {:ok, {:qcls, a}}
      {:ok, :i1} -> {:ok, {:qcls, b}}
      {:ok, r1} -> {:ok, {:qeq, a, b, rel, r1}}
      err -> err
    end
  end

  defp whnf(k, book, {:qsquash, p, q, r}, unfold) do
    case whnf(k - 1, book, r, unfold) do
      {:ok, :i0} -> whnf(k - 1, book, p, unfold)
      {:ok, :i1} -> whnf(k - 1, book, q, unfold)
      {:ok, r1} -> {:ok, {:qsquash, p, q, r1}}
      err -> err
    end
  end

  defp whnf(k, book, {:qind, a, r, b, h, f, resp, e}, unfold) do
    case whnf(k - 1, book, e, unfold) do
      {:ok, {:qcls, v}} -> whnf(k - 1, book, {:app, f, v}, unfold)
      {:ok, e1} -> {:ok, {:qind, a, r, b, h, f, resp, e1}}
      err -> err
    end
  end

  defp whnf(k, book, {:pdiscr, b, p}, unfold) do
    case whnf(k - 1, book, p, unfold) do
      {:ok, p1} -> {:ok, {:pdiscr, b, p1}}
      err -> err
    end
  end

  defp whnf(_, _, t, _), do: {:ok, t}

  # A reusable argument mentioned at least twice on one path is reduced
  # once, so a fold step does not rebuild it on every octet. `whnf` fuel
  # is a depth bound: a clause enters each sub-reduction at `k - 1` and
  # does not get back what that reduction did not use. The argument is
  # that nested reduction. The body keeps `k`, which is the call-by-name
  # bound for the same beta. Affine, linear, and erased binders stay
  # call-by-name. Fuel 1 would enter the argument at 0, and `whnf(0)`
  # fails before looking, so that beta stays call-by-name too.
  defp whnf_coe_opp(k, book, r, s, i, a, e, unfold) do
    case a do
      base when base in [:nat, :unit, :empty, :f32ty, {:word, :bool, []}] ->
        whnf(k, book, e, unfold)

      {:def, n} ->
        if data_name?(book, n),
          do: whnf(k, book, e, unfold),
          else: {:ok, {:coe, r, s, i, a, e}}

      {:prod, b, c} ->
        {:ok, {:pair, {:coe, r, s, i, b, Subst.fst_tm(e)}, {:coe, r, s, i, c, Subst.snd_tm(e)}}}

      {:pi, q, b, x_name, c} ->
        {:ok, Subst.coe_pi(r, s, i, q, b, x_name, c, e)}

      {:pathp, j_name, b, a0, a1} ->
        {:ok, Subst.coe_pathp(r, s, i, j_name, b, a0, a1, e)}

      {:trunc, b} ->
        whnf(k, book, Subst.coe_trunc(r, s, i, b, e), unfold)

      _ ->
        {:ok, {:coe, r, s, i, a, e}}
    end
  end

  defp whnf_app(k, book, q, body, a, unfold) do
    if k > 1 and Grade.kernel_qty(q) == :reuse and not whnf_inert?(a) and reused?(body) do
      with {:ok, a1} <- whnf(k - 1, book, a, unfold) do
        whnf(k, book, Subst.inst(body, a1), unfold)
      end
    else
      whnf(k, book, Subst.inst(body, a), unfold)
    end
  end

  # Terms for which `whnf(k - 1, book, a, unfold)` (for any `k > 1`) returns
  # `{:ok, a}` immediately without spending fuel or inspecting `book`.
  defp whnf_inert?({:var, _}), do: true
  defp whnf_inert?(:ze), do: true
  defp whnf_inert?({:nat, _}), do: true
  defp whnf_inert?({:su, _}), do: true
  defp whnf_inert?(:nat), do: true
  defp whnf_inert?(:typ), do: true
  defp whnf_inert?(:unit), do: true
  defp whnf_inert?(:one), do: true
  defp whnf_inert?(:empty), do: true
  defp whnf_inert?(:atom), do: true
  defp whnf_inert?({:atom, _}), do: true
  defp whnf_inert?(:string), do: true
  defp whnf_inert?({:slit, _}), do: true
  defp whnf_inert?(:bytes), do: true
  defp whnf_inert?(:slice), do: true
  defp whnf_inert?({:blit, _}), do: true
  defp whnf_inert?(:ivl), do: true
  defp whnf_inert?(:i0), do: true
  defp whnf_inert?(:i1), do: true
  defp whnf_inert?(:rfl), do: true
  defp whnf_inert?(:i64), do: true
  defp whnf_inert?(:f32ty), do: true
  defp whnf_inert?({:lam, _, _, _, _}), do: true
  defp whnf_inert?({:pi, _, _, _, _}), do: true
  defp whnf_inert?({:plam, _, _}), do: true
  defp whnf_inert?({:pathp, _, _, _, _}), do: true
  defp whnf_inert?({:prod, _, _}), do: true
  defp whnf_inert?({:pair, _, _}), do: true
  defp whnf_inert?({:nu, _}), do: true
  defp whnf_inert?({:unf, _, _}), do: true
  defp whnf_inert?({:idt, _, _, _}), do: true
  defp whnf_inert?({:bisim, _, _}), do: true
  defp whnf_inert?({:trunc, _}), do: true
  defp whnf_inert?({:tinc, _}), do: true
  defp whnf_inert?({:quot, _, _}), do: true
  defp whnf_inert?({:qcls, _}), do: true
  defp whnf_inert?({:f32, _, _}), do: true
  defp whnf_inert?({:word, op, _}) when op in [:some, :none, true, false], do: true
  defp whnf_inert?({:word, {:lit, _, _}, []}), do: true
  defp whnf_inert?({:word, {:ty, _}, []}), do: true
  defp whnf_inert?({:word, {:optk, _}, []}), do: true
  defp whnf_inert?({:word, :bool, []}), do: true
  defp whnf_inert?(_), do: false

  # Two mentions on one path. A match motive is not reduced, so it is
  # not a mention. Arms are alternatives: the count is the max, not the sum.
  defp reused?(body), do: var_uses(0, body, 0) >= 2

  defp var_uses(_x, _t, n) when n >= 2, do: 2
  defp var_uses(x, {:var, y}, n) when x == y, do: n + 1
  defp var_uses(_x, {:var, _}, n), do: n
  defp var_uses(x, {:pi, _, a, _, b}, n), do: var_uses(x + 1, b, var_uses(x, a, n))
  defp var_uses(x, {:lam, _, a, _, t}, n), do: var_uses(x + 1, t, var_uses(x, a, n))
  defp var_uses(x, {:app, f, a}, n), do: var_uses(x, a, var_uses(x, f, n))
  defp var_uses(x, {:su, t}, n), do: var_uses(x, t, n)
  defp var_uses(x, {:prod, a, b}, n), do: var_uses(x, b, var_uses(x, a, n))
  defp var_uses(x, {:pair, a, b}, n), do: var_uses(x, b, var_uses(x, a, n))
  defp var_uses(x, {:letp, e, t}, n), do: var_uses(x + 2, t, var_uses(x, e, n))
  defp var_uses(x, {:nu, f}, n), do: var_uses(x + 1, f, n)
  defp var_uses(x, {:bisim, s, t}, n), do: var_uses(x, t, var_uses(x, s, n))

  defp var_uses(x, {:matom, e, _p, bs}, n) do
    n = var_uses(x, e, n)
    if n >= 2, do: 2, else: cap(n, arm_uses_atom(x, bs, n, 0))
  end

  defp var_uses(x, {:mdata, e, _p, bs}, n) do
    n = var_uses(x, e, n)
    if n >= 2, do: 2, else: cap(n, arm_uses_data(x, bs, n, 0))
  end

  defp var_uses(x, {tag, e, _p, bs}, n) when tag in [:mwbool, :mopt] do
    n = var_uses(x, e, n)
    if n >= 2, do: 2, else: cap(n, arm_uses_data(x, bs, n, 0))
  end

  defp var_uses(x, {:mnat, e, _p, z, s}, n) do
    n = var_uses(x, e, n)

    if n >= 2 do
      2
    else
      mz = var_uses(x, z, 0)
      if n + mz >= 2, do: 2, else: cap(n, max(mz, var_uses(x + 1, s, 0)))
    end
  end

  # The motive is the branch's type. It is not a computational use.
  defp var_uses(x, {:memp, e, _p}, n), do: var_uses(x, e, n)

  defp var_uses(x, {:munit, e, _p, u}, n), do: var_uses(x, u, var_uses(x, e, n))

  defp var_uses(x, {:unf, s, f}, n), do: var_uses(x, f, var_uses(x, s, n))
  defp var_uses(x, {:ucons, s}, n), do: var_uses(x, s, n)
  defp var_uses(x, {:idt, a, b, c}, n), do: var_uses(x, c, var_uses(x, b, var_uses(x, a, n)))
  defp var_uses(x, {:rwt, e, p, t}, n), do: var_uses(x, t, var_uses(x + 1, p, var_uses(x, e, n)))

  defp var_uses(x, {:pathp, _, a, a0, a1}, n),
    do: var_uses(x, a1, var_uses(x, a0, var_uses(x + 1, a, n)))

  defp var_uses(x, {:plam, _, t}, n), do: var_uses(x + 1, t, n)
  defp var_uses(x, {:papp, p, r}, n), do: var_uses(x, r, var_uses(x, p, n))

  defp var_uses(x, {:coe, r, s, _, a, e}, n),
    do: var_uses(x, e, var_uses(x + 1, a, var_uses(x, s, var_uses(x, r, n))))

  defp var_uses(x, {:hcom, r, s, _, a, y, _, u0, _, u1, _, c}, n) do
    n = var_uses(x, y, var_uses(x + 1, a, var_uses(x, s, var_uses(x, r, n))))
    cap(n, max(var_uses(x + 1, u0, 0), max(var_uses(x + 1, u1, 0), var_uses(x + 1, c, 0))))
  end

  defp var_uses(x, {:trunc, a}, n), do: var_uses(x, a, n)
  defp var_uses(x, {:tinc, a}, n), do: var_uses(x, a, n)

  defp var_uses(x, {:tsquash, a, b, r}, n) do
    cap(var_uses(x, r, n), max(var_uses(x, a, 0), var_uses(x, b, 0)))
  end

  defp var_uses(x, {:trec, a, b, h, f, e}, n) do
    var_uses(x, e, var_uses(x, f, var_uses(x, h, var_uses(x, b, var_uses(x, a, n)))))
  end

  defp var_uses(x, {:quot, a, r}, n), do: var_uses(x, r, var_uses(x, a, n))
  defp var_uses(x, {:qcls, a}, n), do: var_uses(x, a, n)

  defp var_uses(x, {:qeq, a, b, rel, r}, n) do
    cap(
      var_uses(x, r, n),
      max(max(var_uses(x, a, 0), var_uses(x, b, 0)), var_uses(x, rel, 0))
    )
  end

  defp var_uses(x, {:qsquash, p, q, r}, n) do
    cap(var_uses(x, r, n), max(var_uses(x, p, 0), var_uses(x, q, 0)))
  end

  defp var_uses(x, {:qind, a, r, b, h, f, resp, e}, n) do
    n = var_uses(x, e, var_uses(x, h, var_uses(x, b, var_uses(x, r, var_uses(x, a, n)))))
    cap(n, max(var_uses(x, f, 0), var_uses(x, resp, 0)))
  end

  defp var_uses(x, {:pdiscr, b, p}, n), do: var_uses(x, p, var_uses(x, b, n))

  defp var_uses(x, {:ann, e, a}, n), do: var_uses(x, a, var_uses(x, e, n))
  defp var_uses(x, {:tensor, d, s}, n), do: var_uses(x, s, var_uses(x, d, n))
  defp var_uses(x, {:addi, a, b}, n), do: var_uses(x, b, var_uses(x, a, n))
  defp var_uses(x, {:muli, a, b}, n), do: var_uses(x, b, var_uses(x, a, n))
  defp var_uses(x, {:addt, t, u}, n), do: var_uses(x, u, var_uses(x, t, n))
  defp var_uses(x, {:toi64, t}, n), do: var_uses(x, t, n)
  defp var_uses(x, {:packi, a, b}, n), do: var_uses(x, b, var_uses(x, a, n))

  defp var_uses(_x, {:word, _, []}, n), do: n
  defp var_uses(x, {:word, _, [a]}, n), do: var_uses(x, a, n)
  defp var_uses(x, {:word, _, [a, b]}, n), do: var_uses(x, b, var_uses(x, a, n))
  defp var_uses(x, {:word, _, args}, n), do: var_uses_list(x, args, n)

  defp var_uses(_x, {:f32, _, []}, n), do: n
  defp var_uses(x, {:f32, _, [a]}, n), do: var_uses(x, a, n)
  defp var_uses(x, {:f32, _, [a, b]}, n), do: var_uses(x, b, var_uses(x, a, n))
  defp var_uses(x, {:f32, _, args}, n), do: var_uses_list(x, args, n)

  defp var_uses(x, {:scat, a, b}, n), do: var_uses(x, b, var_uses(x, a, n))
  defp var_uses(x, {:slen, a}, n), do: var_uses(x, a, n)
  defp var_uses(x, {:seq, a, b}, n), do: var_uses(x, b, var_uses(x, a, n))
  defp var_uses(x, {:bcat, a, b}, n), do: var_uses(x, b, var_uses(x, a, n))
  defp var_uses(x, {:blen, a}, n), do: var_uses(x, a, n)
  defp var_uses(x, {:beq, a, b}, n), do: var_uses(x, b, var_uses(x, a, n))
  defp var_uses(x, {:xlen, a}, n), do: var_uses(x, a, n)
  defp var_uses(x, {:xeq, a, b}, n), do: var_uses(x, b, var_uses(x, a, n))
  defp var_uses(x, {:bget, a, b}, n), do: var_uses(x, b, var_uses(x, a, n))
  defp var_uses(x, {:aget, a, b}, n), do: var_uses(x, b, var_uses(x, a, n))
  defp var_uses(x, {:btil, a, b}, n), do: var_uses(x, b, var_uses(x, a, n))
  defp var_uses(x, {:baft, a, b}, n), do: var_uses(x, b, var_uses(x, a, n))
  defp var_uses(x, {:bunc, a}, n), do: var_uses(x, a, n)
  defp var_uses(x, {:sbytes, a}, n), do: var_uses(x, a, n)

  defp var_uses(x, {:bsub, a, b, c}, n),
    do: var_uses(x, c, var_uses(x, b, var_uses(x, a, n)))

  defp var_uses(x, {tag, ty, z, f, s}, n) when tag in [:bfold, :afold],
    do: var_uses(x, s, var_uses(x, f, var_uses(x, z, var_uses(x, ty, n))))

  defp var_uses(x, {:bufty, e}, n), do: var_uses(x, e, n)

  defp var_uses(x, {:withbuf, e, len, init, r, f}, n),
    do: var_uses(x, f, var_uses(x, r, var_uses(x, init, var_uses(x, len, var_uses(x, e, n)))))

  defp var_uses(x, {:buflen, b}, n), do: var_uses(x, b, n)
  defp var_uses(x, {:bufget, b, i}, n), do: var_uses(x, i, var_uses(x, b, n))
  defp var_uses(x, {:bufset, b, i, v}, n), do: var_uses(x, v, var_uses(x, i, var_uses(x, b, n)))
  defp var_uses(x, {:bufswap, b, i, v}, n), do: var_uses(x, v, var_uses(x, i, var_uses(x, b, n)))

  defp var_uses(_x, _t, n), do: n

  defp cap(n, m) when n >= 2 or m >= 2 or n + m >= 2, do: 2
  defp cap(n, m), do: n + m

  defp var_uses_list(_x, _args, n) when n >= 2, do: 2
  defp var_uses_list(_x, [], n), do: n
  defp var_uses_list(x, [a | rest], n), do: var_uses_list(x, rest, var_uses(x, a, n))

  # The most one arm mentions. Arms are alternatives, so the sum would
  # count two paths as one. Stop early once `base + best >= 2`.
  defp arm_uses_atom(_x, [], _base, best), do: best

  defp arm_uses_atom(x, [{_, b} | rest], base, best) do
    m = max(best, var_uses(x, b, 0))
    if base + m >= 2, do: 2, else: arm_uses_atom(x, rest, base, m)
  end

  defp arm_uses_data(_x, [], _base, best), do: best

  defp arm_uses_data(x, [{_, ar, b} | rest], base, best) do
    m = max(best, var_uses(x + ar, b, 0))
    if base + m >= 2, do: 2, else: arm_uses_data(x, rest, base, m)
  end

  defp whnf_word_arm(k, book, bs, name, args, stuck, unfold) do
    case Enum.find(bs, fn {n, _, _} -> n == name end) do
      {_, _, b} -> whnf(k - 1, book, Subst.inst_n(b, args), unfold)
      nil -> {:ok, stuck}
    end
  end

  defp scat_step({:slit, x}, {:slit, y}), do: {:slit, x <> y}
  defp scat_step(a, b), do: {:scat, a, b}

  defp slen_step({:slit, bin}), do: {:nat, Print.scalar_count(bin)}
  defp slen_step(a), do: {:slen, a}

  defp seq_step({:slit, x}, {:slit, y}), do: {:word, x == y, []}
  defp seq_step(a, b), do: {:seq, a, b}

  defp bcat_step({:blit, x}, {:blit, y}), do: {:blit, Muro.Bytes.cat(x, y)}
  defp bcat_step(a, b), do: {:bcat, a, b}

  defp blen_step({:blit, bin}), do: u64_lit(Muro.Bytes.len(bin))
  defp blen_step(a), do: {:blen, a}

  defp xlen_step({:blit, bin}), do: u64_lit(Muro.Bytes.len(bin))
  defp xlen_step(a), do: {:xlen, a}

  defp beq_step({:blit, x}, {:blit, y}), do: {:word, Muro.Bytes.eq(x, y), []}
  defp beq_step(a, b), do: {:beq, a, b}

  defp xeq_step({:blit, x}, {:blit, y}), do: {:word, Muro.Bytes.eq(x, y), []}
  defp xeq_step(a, b), do: {:xeq, a, b}

  defp bsub_step({:blit, bin}, off, len) do
    case {Muro.Bytes.u64_of(off), Muro.Bytes.u64_of(len)} do
      {{:ok, o}, {:ok, n}} -> {:blit, Muro.Bytes.sub(bin, o, n)}
      _ -> {:bsub, {:blit, bin}, off, len}
    end
  end

  defp bsub_step(s, off, len), do: {:bsub, s, off, len}

  defp bget_step({:blit, bin}, i) do
    case Muro.Bytes.u64_of(i) do
      {:ok, n} -> byte_opt(Muro.Bytes.get(bin, n))
      :open -> {:bget, {:blit, bin}, i}
    end
  end

  defp bget_step(s, i), do: {:bget, s, i}

  defp aget_step({:blit, bin}, i) do
    case Muro.Bytes.u64_of(i) do
      {:ok, n} -> byte_opt(Muro.Bytes.get(bin, n))
      :open -> {:aget, {:blit, bin}, i}
    end
  end

  defp aget_step(s, i), do: {:aget, s, i}

  defp bunc_step({:blit, bin}) do
    case Muro.Bytes.uncons(bin) do
      :nothing ->
        {:def, "nothing"}

      {:just, b, rest} ->
        {:app, {:def, "just"}, {:pair, u8_lit(b), {:blit, rest}}}
    end
  end

  defp bunc_step(s), do: {:bunc, s}

  defp sbytes_step({:slit, bin}), do: {:blit, bin}
  defp sbytes_step(s), do: {:sbytes, s}

  defp btil_step({:blit, bin}, byte) do
    case Muro.Bytes.u8_of(byte) do
      {:ok, b} -> {:blit, Muro.Bytes.until(bin, b)}
      :open -> {:btil, {:blit, bin}, byte}
    end
  end

  defp btil_step(s, b), do: {:btil, s, b}

  defp baft_step({:blit, bin}, byte) do
    case Muro.Bytes.u8_of(byte) do
      {:ok, b} -> {:blit, Muro.Bytes.aft(bin, b)}
      :open -> {:baft, {:blit, bin}, byte}
    end
  end

  defp baft_step(s, b), do: {:baft, s, b}

  defp u64_lit(n), do: {:word, {:lit, :u64, n}, []}
  defp u8_lit(n), do: {:word, {:lit, :u8, n}, []}

  defp byte_opt({:some, b}), do: {:word, :some, [u8_lit(b)]}
  defp byte_opt(:none), do: {:word, :none, []}

  defp buf_elem_of({:word, {:ty, k}, []}) when k in [:u8, :u32, :u64], do: {:ok, k}
  defp buf_elem_of(:i64), do: {:ok, :i64}
  defp buf_elem_of(_), do: :error

  defp word_lit_of({:word, {:lit, k, v}, []})
       when k in [:u8, :u32, :u64, :i64] and is_integer(v),
       do: {:ok, k, v}

  defp word_lit_of(_), do: :open

  defp bufget_step({:buflit, ek, vs} = b, i) do
    case Muro.Bytes.u64_of(i) do
      {:ok, idx} when idx < tuple_size(vs) ->
        {:pair, {:word, :some, [{:word, {:lit, ek, elem(vs, idx)}, []}]}, b}

      {:ok, _} ->
        {:pair, {:word, :none, []}, b}

      :open ->
        {:bufget, b, i}
    end
  end

  defp bufget_step(b, i), do: {:bufget, b, i}

  defp bufset_step({:buflit, ek, vs} = b, i, v) do
    case {Muro.Bytes.u64_of(i), word_lit_of(v)} do
      {{:ok, idx}, {:ok, ^ek, val}} when idx < tuple_size(vs) ->
        {:buflit, ek, put_elem(vs, idx, val)}

      {{:ok, _}, {:ok, ^ek, _}} ->
        b

      _ ->
        {:bufset, b, i, v}
    end
  end

  defp bufset_step(b, i, v), do: {:bufset, b, i, v}

  defp bufswap_step({:buflit, ek, vs} = b, i, v) do
    case {Muro.Bytes.u64_of(i), word_lit_of(v)} do
      {{:ok, idx}, {:ok, ^ek, val}} when idx < tuple_size(vs) ->
        old = {:word, :some, [{:word, {:lit, ek, elem(vs, idx)}, []}]}
        {:pair, old, {:buflit, ek, put_elem(vs, idx, val)}}

      {{:ok, _}, {:ok, ^ek, _}} ->
        {:pair, {:word, :none, []}, b}

      _ ->
        {:bufswap, b, i, v}
    end
  end

  defp bufswap_step(b, i, v), do: {:bufswap, b, i, v}

  # A fold over a long closed byte slice is the same computation each time
  # the same fold, at the same fuel, is reached: `fold_go` is a function of
  # exactly the arguments below (`plan` is read off `f` and the book), and
  # it reads nothing else. While a book is being checked, its result is
  # kept under the whole argument tuple, so a second lemma that folds the
  # same slice from the same state at the same fuel takes the first one's
  # result. The key is the arguments themselves, not a digest of them. The
  # fuel is in the key. An out-of-fuel result is a result like any other
  # and is kept under the fuel that produced it, so no other fuel reads it.
  # Short slices are not kept: the lookup would cost more than the walk.
  @memo_key {__MODULE__, :fold_memo}
  @memo_min 32

  defp fold_memo(k, book, tag, ty, z, f, {:blit, bin} = s, unfold, plan)
       when byte_size(bin) >= @memo_min do
    case Process.get(@memo_key) do
      {:for, ^book, tab} ->
        memo_run(tab, {k, tag, ty, z, f, s, unfold}, fn ->
          fold_go(k, book, tag, ty, z, f, s, unfold, plan)
        end)

      _ ->
        fold_go(k, book, tag, ty, z, f, s, unfold, plan)
    end
  end

  defp fold_memo(k, book, tag, ty, z, f, s, unfold, plan),
    do: fold_go(k, book, tag, ty, z, f, s, unfold, plan)

  # One process computes a key; a process that wants the same key while it
  # is being computed waits for it. Waits follow strictly smaller fuel (a
  # fold only reaches folds at less fuel than its own), so they cannot
  # form a cycle. A computation that ends in an exception leaves no entry,
  # and an owner that is gone is not waited for. If this process already
  # owns the key, it computes without waiting: a self-reentry is the same
  # recursion `fold_go` would have done without a table. If the table has
  # already been deleted (the parent of `check_sig` is unwinding), the
  # fold is computed and is not stored.
  defp memo_run(tab, key, compute) do
    case ets_lookup(tab, key) do
      :gone ->
        compute.()

      [{_, {:done, result}}] ->
        result

      [{_, {:pending, pid}} = entry] ->
        cond do
          pid == self() ->
            compute.()

          Process.alive?(pid) ->
            Process.sleep(1)
            memo_run(tab, key, compute)

          true ->
            ets_delete_object(tab, entry)
            memo_run(tab, key, compute)
        end

      [] ->
        case ets_insert_new(tab, {key, {:pending, self()}}) do
          :gone -> compute.()
          true -> memo_compute(tab, key, compute)
          false -> memo_run(tab, key, compute)
        end
    end
  end

  defp memo_compute(tab, key, compute) do
    result = compute.()
    ets_insert(tab, {key, {:done, result}})
    result
  catch
    kind, reason ->
      ets_delete(tab, key)
      :erlang.raise(kind, reason, __STACKTRACE__)
  end

  defp ets_lookup(tab, key) do
    :ets.lookup(tab, key)
  rescue
    ArgumentError -> :gone
  end

  defp ets_insert_new(tab, entry) do
    :ets.insert_new(tab, entry)
  rescue
    ArgumentError -> :gone
  end

  defp ets_insert(tab, entry) do
    :ets.insert(tab, entry)
  rescue
    ArgumentError -> true
  end

  defp ets_delete(tab, key) do
    :ets.delete(tab, key)
  rescue
    ArgumentError -> true
  end

  defp ets_delete_object(tab, entry) do
    :ets.delete_object(tab, entry)
  rescue
    ArgumentError -> true
  end

  defp fold_go(_k, _book, _tag, _ty, z, _f, {:blit, <<>>}, _unfold, _plan), do: {:ok, z}

  defp fold_go(k, book, tag, ty, z, f, {:blit, <<b, rest::binary>>}, unfold, plan)
       when k > 0 do
    step = {:app, {:app, {:app, f, u8_lit(b)}, {:blit, rest}}, z}

    with {:ok, z1} <- whnf(k, book, step, unfold),
         {:ok, z1} <- whnf_acc(k, book, z1, unfold, 0, plan) do
      fold_go(k - 1, book, tag, ty, z1, f, {:blit, rest}, unfold, plan)
    end
  end

  defp fold_go(0, _book, _tag, _ty, _z, _f, _s, _unfold, _plan), do: {:error, @out_of_fuel}

  defp fold_go(_k, _book, tag, ty, z, f, s, _unfold, _plan), do: {:ok, {tag, ty, z, f, s}}

  # A fold step returns a value. Fields of that value are the next
  # octet's inputs. Reduce a field the next step reads, sixteen
  # constructors deep, so the next octet does not rebuild it. A field
  # the step does not read stays as the step returned it. One read is
  # enough: the next octet recomputes whatever it opens. Two reads is
  # the cut for sharing a beta argument, which is a different walk.
  # `Opt` and `WBool` are word spines (`wsome` carries one payload).
  # Depth 0 is the accumulator. Depths 0 through 15 are the sixteen
  # constructors that are opened.
  @acc_depth 16
  @acc_chase 4

  defp whnf_acc(_k, _book, t, _unfold, depth, _plan) when depth >= @acc_depth, do: {:ok, t}

  defp whnf_acc(_k, _book, t, _unfold, _depth, plan) when plan in [:skip, :none], do: {:ok, t}

  defp whnf_acc(k, book, t, unfold, depth, plan) do
    case acc_opened(book, t) do
      {:ok, name, args, rebuild} ->
        plans = plans_for(plan, name, length(args))

        with {:ok, args1} <- whnf_selected(k, book, args, plans, unfold, depth) do
          {:ok, if(args1 == args, do: t, else: rebuild.(args1))}
        end

      :error ->
        {:ok, t}
    end
  end

  defp whnf_selected(_k, _book, [], _plans, _unfold, _depth), do: {:ok, []}

  defp whnf_selected(k, book, [a | as], [p | ps], unfold, depth) do
    with {:ok, a1} <- whnf_one(k, book, a, p, unfold, depth),
         {:ok, as1} <- whnf_selected(k, book, as, ps, unfold, depth) do
      {:ok, [a1 | as1]}
    end
  end

  defp whnf_selected(k, book, args, [], unfold, depth) do
    whnf_selected(k, book, args, List.duplicate(:read, length(args)), unfold, depth)
  end

  defp whnf_one(_k, _book, a, plan, _unfold, _depth) when plan in [:skip, :none], do: {:ok, a}

  defp whnf_one(k, book, a, :read, unfold, depth) do
    with {:ok, a1} <- whnf(k, book, a, unfold) do
      whnf_acc(k, book, a1, unfold, depth + 1, :all)
    end
  end

  defp whnf_one(k, book, a, plan, unfold, depth) do
    with {:ok, a1} <- whnf(k, book, a, unfold) do
      whnf_acc(k, book, a1, unfold, depth + 1, plan)
    end
  end

  # The step is `U8 → Slice → A → A`. Peel those three binders when
  # they are already lambdas, or the body of a definition that is.
  # The accumulator is then var 0. A match on it, or a `let` of a pair,
  # says which fields are read. A call that passes it is opened, a few
  # definitions deep, and the same test is applied to the body. Anything
  # else keeps every field: dropping the walk loses the folds that read
  # the accumulator inside a helper.
  defp acc_plan(book, f), do: acc_peel(book, f, 3, MapSet.new())

  defp acc_peel(book, body, 0, _seen), do: acc_chase(book, body, 0, @acc_chase)
  defp acc_peel(book, {:lam, _, _, _, t}, n, seen), do: acc_peel(book, t, n - 1, seen)
  defp acc_peel(book, {:ann, t, _}, n, seen), do: acc_peel(book, t, n, seen)

  defp acc_peel(book, {:def, name}, n, seen) do
    if MapSet.member?(seen, name) do
      :all
    else
      case lookup_def(book, name) do
        {:ok, %{kind: kind}} when kind in [:axiom, :param] -> :all
        {:ok, %{body: body}} -> acc_peel(book, body, n, MapSet.put(seen, name))
        _ -> :all
      end
    end
  end

  defp acc_peel(_book, _t, _n, _seen), do: :all

  defp acc_chase(_book, _term, _x, 0), do: :all

  defp acc_chase(book, term, x, depth) do
    term = strip_ann(term)

    cond do
      match_on?(term, x) -> by_ctor_plan(term)
      letp_on?(term, x) -> pair_plan(term)
      true -> acc_chase_call(book, term, x, depth)
    end
  end

  defp acc_chase_call(book, term, x, depth) do
    case sole_call(term, x) do
      {:ok, head, args} ->
        case apply_args(book, head, args, @acc_chase) do
          {:ok, inner} -> acc_chase(book, inner, x, depth - 1)
          :error -> if var_uses(x, term, 0) >= 1, do: :all, else: :none
        end

      :error ->
        if var_uses(x, term, 0) >= 1, do: :all, else: :none
    end
  end

  defp by_ctor_plan({_tag, _e, _p, arms}) do
    {:by_ctor,
     Map.new(arms, fn {name, ar, arm} ->
       {name, field_plans(arm, ar)}
     end)}
  end

  # The last binder is var 0. The first field is var `ar - 1`.
  defp field_plans(arm, ar) do
    for i <- 0..(ar - 1)//1 do
      if var_uses(ar - 1 - i, arm, 0) >= 1, do: :read, else: :skip
    end
  end

  # `let (a, b) = e in t`: b is var 0, a is var 1.
  defp pair_plan({:letp, _e, arm}) do
    {:pair, field_use(arm, 1), field_use(arm, 0)}
  end

  defp field_use(arm, v), do: if(var_uses(v, arm, 0) >= 1, do: :read, else: :skip)

  defp match_on?({tag, e, _p, _arms}, x) when tag in [:mdata, :mopt, :mwbool],
    do: on_var?(e, x)

  defp match_on?(_, _), do: false

  defp letp_on?({:letp, e, _arm}, x), do: on_var?(e, x)
  defp letp_on?(_, _), do: false

  defp on_var?({:var, x}, x), do: true
  defp on_var?({:ann, t, _}, x), do: on_var?(t, x)
  defp on_var?(_, _), do: false

  defp sole_call(term, x) do
    {head, args} = apps(term)

    case Enum.split_with(args, &(&1 == {:var, x})) do
      {[_], rest} ->
        if occurs?(x, head) or Enum.any?(rest, &occurs?(x, &1)),
          do: :error,
          else: {:ok, head, args}

      _ ->
        :error
    end
  end

  defp apply_args(_book, _t, _args, 0), do: :error
  defp apply_args(_book, t, [], _n), do: {:ok, t}
  defp apply_args(book, {:ann, t, _}, args, n), do: apply_args(book, t, args, n)

  defp apply_args(book, {:def, name}, args, n) do
    case lookup_def(book, name) do
      {:ok, %{kind: kind}} when kind in [:axiom, :param] -> :error
      {:ok, %{body: body}} -> apply_args(book, body, args, n - 1)
      _ -> :error
    end
  end

  defp apply_args(book, {:lam, _, _, _, body}, [arg | args], n),
    do: apply_args(book, Subst.inst(body, arg), args, n)

  defp apply_args(_book, _t, _args, _n), do: :error

  defp plans_for(plan, _name, n) when plan in [:all, :read], do: List.duplicate(:read, n)
  defp plans_for({:pair, a, b}, :pair, 2), do: [a, b]

  defp plans_for({:by_ctor, map}, name, n) when is_binary(name) do
    case Map.get(map, name) do
      plans when is_list(plans) and length(plans) == n -> plans
      # A missing arm does not read these fields. A length mismatch is
      # not that fact, so every field stays on the eager walk.
      nil -> List.duplicate(:skip, n)
      _ -> List.duplicate(:read, n)
    end
  end

  defp plans_for(_plan, _name, n), do: List.duplicate(:read, n)

  defp acc_opened(_book, {:word, :some, [a]}),
    do: {:ok, "wsome", [a], fn [a1] -> {:word, :some, [a1]} end}

  defp acc_opened(_book, {:word, :none, []}),
    do: {:ok, "wnone", [], fn _ -> {:word, :none, []} end}

  defp acc_opened(_book, {:word, true, []}),
    do: {:ok, "wtrue", [], fn _ -> {:word, true, []} end}

  defp acc_opened(_book, {:word, false, []}),
    do: {:ok, "wfalse", [], fn _ -> {:word, false, []} end}

  defp acc_opened(_book, {:pair, a, b}),
    do: {:ok, :pair, [a, b], fn [a1, b1] -> {:pair, a1, b1} end}

  defp acc_opened(book, t) do
    case ctor_spine(book, t) do
      {:ok, {_dname, _ci, args}} ->
        {h, _} = apps(t)

        case h do
          {:def, name} -> {:ok, name, args, fn args1 -> reapply(h, args1) end}
          _ -> :error
        end

      :error ->
        :error
    end
  end

  defp strip_ann({:ann, t, _}), do: strip_ann(t)
  defp strip_ann(t), do: t

  defp reapply(head, args), do: Enum.reduce(args, head, fn a, f -> {:app, f, a} end)

  defp whnf_words(_k, _book, [], _unfold), do: {:ok, []}

  defp whnf_words(k, book, [t | ts], unfold) do
    with {:ok, t1} <- whnf(k, book, t, unfold),
         {:ok, ts1} <- whnf_words(k, book, ts, unfold),
         do: {:ok, [t1 | ts1]}
  end

  @doc """
  Full normal form of a de Bruijn term. Fuel bounds every reduction step.
  Out of fuel is an error. A stuck term is returned as that term.

  Only a `run` definition is unfolded. An evidence or spec definition
  stays stuck, so a session payload cannot be computed from one.
  """
  def normalize(book, term, fuel \\ @fuel) do
    nf(fuel, book, term, :run)
  end

  defp nf(k, book, term, unfold) do
    with {:ok, t} <- whnf(k, book, term, unfold), do: deepen(k, book, t, unfold)
  end

  defp deepen(k, book, {:su, u}, unfold) do
    with {:ok, u1} <- nf(fuel_dec(k), book, u, unfold), do: {:ok, {:su, u1}}
  end

  defp deepen(k, book, {:pair, a, b}, unfold) do
    with {:ok, a1} <- nf(fuel_dec(k), book, a, unfold),
         {:ok, b1} <- nf(fuel_dec(k), book, b, unfold) do
      {:ok, {:pair, a1, b1}}
    end
  end

  defp deepen(k, book, {:app, f, a}, unfold) do
    with {:ok, f1} <- nf(fuel_dec(k), book, f, unfold),
         {:ok, a1} <- nf(fuel_dec(k), book, a, unfold) do
      {:ok, {:app, f1, a1}}
    end
  end

  defp deepen(k, book, {:word, op, ts}, unfold) do
    with {:ok, ts1} <- deepen_words(k, book, ts, unfold) do
      case Muro.Word.step(op, ts1, k) do
        {:ok, r} -> nf(fuel_dec(k), book, r, unfold)
        :stuck -> {:ok, {:word, op, ts1}}
      end
    end
  end

  defp deepen(k, book, {:scat, a, b}, unfold) do
    with {:ok, a1} <- nf(fuel_dec(k), book, a, unfold),
         {:ok, b1} <- nf(fuel_dec(k), book, b, unfold) do
      {:ok, scat_step(a1, b1)}
    end
  end

  defp deepen(k, book, {:slen, a}, unfold) do
    with {:ok, a1} <- nf(fuel_dec(k), book, a, unfold), do: {:ok, slen_step(a1)}
  end

  defp deepen(k, book, {:seq, a, b}, unfold) do
    with {:ok, a1} <- nf(fuel_dec(k), book, a, unfold),
         {:ok, b1} <- nf(fuel_dec(k), book, b, unfold) do
      {:ok, seq_step(a1, b1)}
    end
  end

  defp deepen(k, book, {:bcat, a, b}, unfold) do
    with {:ok, a1} <- nf(fuel_dec(k), book, a, unfold),
         {:ok, b1} <- nf(fuel_dec(k), book, b, unfold) do
      {:ok, bcat_step(a1, b1)}
    end
  end

  defp deepen(k, book, {:blen, a}, unfold) do
    with {:ok, a1} <- nf(fuel_dec(k), book, a, unfold), do: {:ok, blen_step(a1)}
  end

  defp deepen(k, book, {:xlen, a}, unfold) do
    with {:ok, a1} <- nf(fuel_dec(k), book, a, unfold), do: {:ok, xlen_step(a1)}
  end

  defp deepen(k, book, {:beq, a, b}, unfold) do
    with {:ok, a1} <- nf(fuel_dec(k), book, a, unfold),
         {:ok, b1} <- nf(fuel_dec(k), book, b, unfold) do
      {:ok, beq_step(a1, b1)}
    end
  end

  defp deepen(k, book, {:xeq, a, b}, unfold) do
    with {:ok, a1} <- nf(fuel_dec(k), book, a, unfold),
         {:ok, b1} <- nf(fuel_dec(k), book, b, unfold) do
      {:ok, xeq_step(a1, b1)}
    end
  end

  defp deepen(k, book, {:bsub, s, off, len}, unfold) do
    with {:ok, s1} <- nf(fuel_dec(k), book, s, unfold),
         {:ok, o1} <- nf(fuel_dec(k), book, off, unfold),
         {:ok, n1} <- nf(fuel_dec(k), book, len, unfold) do
      {:ok, bsub_step(s1, o1, n1)}
    end
  end

  defp deepen(k, book, {:bget, s, i}, unfold) do
    with {:ok, s1} <- nf(fuel_dec(k), book, s, unfold),
         {:ok, i1} <- nf(fuel_dec(k), book, i, unfold) do
      {:ok, bget_step(s1, i1)}
    end
  end

  defp deepen(k, book, {:aget, s, i}, unfold) do
    with {:ok, s1} <- nf(fuel_dec(k), book, s, unfold),
         {:ok, i1} <- nf(fuel_dec(k), book, i, unfold) do
      {:ok, aget_step(s1, i1)}
    end
  end

  defp deepen(k, book, {:bunc, s}, unfold) do
    with {:ok, s1} <- nf(fuel_dec(k), book, s, unfold), do: {:ok, bunc_step(s1)}
  end

  defp deepen(k, book, {:sbytes, s}, unfold) do
    with {:ok, s1} <- nf(fuel_dec(k), book, s, unfold), do: {:ok, sbytes_step(s1)}
  end

  defp deepen(k, book, {:btil, s, b}, unfold) do
    with {:ok, s1} <- nf(fuel_dec(k), book, s, unfold),
         {:ok, b1} <- nf(fuel_dec(k), book, b, unfold) do
      {:ok, btil_step(s1, b1)}
    end
  end

  defp deepen(k, book, {:baft, s, b}, unfold) do
    with {:ok, s1} <- nf(fuel_dec(k), book, s, unfold),
         {:ok, b1} <- nf(fuel_dec(k), book, b, unfold) do
      {:ok, baft_step(s1, b1)}
    end
  end

  defp deepen(k, book, {tag, ty, z, f, s}, unfold) when tag in [:bfold, :afold] do
    with {:ok, z1} <- nf(fuel_dec(k), book, z, unfold),
         {:ok, f1} <- nf(fuel_dec(k), book, f, unfold),
         {:ok, s1} <- nf(fuel_dec(k), book, s, unfold) do
      case s1 do
        {:blit, _} -> whnf(k, book, {tag, ty, z1, f1, s1}, unfold)
        _ -> {:ok, {tag, ty, z1, f1, s1}}
      end
    end
  end

  defp deepen(k, book, {:bufty, e}, unfold) do
    with {:ok, e1} <- nf(fuel_dec(k), book, e, unfold), do: {:ok, {:bufty, e1}}
  end

  defp deepen(k, book, {:withbuf, e, len, init, r, f}, unfold) do
    with {:ok, e1} <- nf(fuel_dec(k), book, e, unfold),
         {:ok, len1} <- nf(fuel_dec(k), book, len, unfold),
         {:ok, init1} <- nf(fuel_dec(k), book, init, unfold),
         {:ok, r1} <- nf(fuel_dec(k), book, r, unfold),
         {:ok, f1} <- nf(fuel_dec(k), book, f, unfold) do
      {:ok, {:withbuf, e1, len1, init1, r1, f1}}
    end
  end

  defp deepen(k, book, {:buflen, b}, unfold) do
    with {:ok, b1} <- nf(fuel_dec(k), book, b, unfold) do
      case b1 do
        {:buflit, _, _} -> whnf(k, book, {:buflen, b1}, unfold)
        _ -> {:ok, {:buflen, b1}}
      end
    end
  end

  defp deepen(k, book, {:bufget, b, i}, unfold) do
    with {:ok, b1} <- nf(fuel_dec(k), book, b, unfold),
         {:ok, i1} <- nf(fuel_dec(k), book, i, unfold) do
      {:ok, bufget_step(b1, i1)}
    end
  end

  defp deepen(k, book, {:bufset, b, i, v}, unfold) do
    with {:ok, b1} <- nf(fuel_dec(k), book, b, unfold),
         {:ok, i1} <- nf(fuel_dec(k), book, i, unfold),
         {:ok, v1} <- nf(fuel_dec(k), book, v, unfold) do
      {:ok, bufset_step(b1, i1, v1)}
    end
  end

  defp deepen(k, book, {:bufswap, b, i, v}, unfold) do
    with {:ok, b1} <- nf(fuel_dec(k), book, b, unfold),
         {:ok, i1} <- nf(fuel_dec(k), book, i, unfold),
         {:ok, v1} <- nf(fuel_dec(k), book, v, unfold) do
      {:ok, bufswap_step(b1, i1, v1)}
    end
  end

  # Congruence only. The operator does not step. This is ⇛-f32.
  defp deepen(k, book, {:f32, op, ts}, unfold) do
    with {:ok, ts1} <- deepen_words(k, book, ts, unfold) do
      {:ok, {:f32, op, ts1}}
    end
  end

  defp deepen(k, book, {:pathp, x, a, a0, a1}, unfold) do
    with {:ok, a_nf} <- nf(fuel_dec(k), book, a, unfold),
         {:ok, a0_nf} <- nf(fuel_dec(k), book, a0, unfold),
         {:ok, a1_nf} <- nf(fuel_dec(k), book, a1, unfold) do
      {:ok, {:pathp, x, a_nf, a0_nf, a1_nf}}
    end
  end

  defp deepen(k, book, {:plam, x, t}, unfold) do
    with {:ok, t1} <- nf(fuel_dec(k), book, t, unfold), do: {:ok, {:plam, x, t1}}
  end

  defp deepen(k, book, {:papp, p, r}, unfold) do
    with {:ok, p1} <- nf(fuel_dec(k), book, p, unfold),
         {:ok, r1} <- nf(fuel_dec(k), book, r, unfold) do
      {:ok, {:papp, p1, r1}}
    end
  end

  defp deepen(k, book, {:coe, r, s, i, a, e}, unfold) do
    with {:ok, r1} <- nf(fuel_dec(k), book, r, unfold),
         {:ok, s1} <- nf(fuel_dec(k), book, s, unfold),
         {:ok, a1} <- nf(fuel_dec(k), book, a, unfold),
         {:ok, e1} <- nf(fuel_dec(k), book, e, unfold) do
      {:ok, {:coe, r1, s1, i, a1, e1}}
    end
  end

  defp deepen(k, book, {:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}, unfold) do
    with {:ok, r1} <- nf(fuel_dec(k), book, r, unfold),
         {:ok, s1} <- nf(fuel_dec(k), book, s, unfold),
         {:ok, a1} <- nf(fuel_dec(k), book, a, unfold),
         {:ok, x1} <- nf(fuel_dec(k), book, x, unfold),
         {:ok, u01} <- nf(fuel_dec(k), book, u0, unfold),
         {:ok, u11} <- nf(fuel_dec(k), book, u1, unfold),
         {:ok, c1} <- nf(fuel_dec(k), book, c, unfold) do
      {:ok, {:hcom, r1, s1, j, a1, x1, k0, u01, k1, u11, jc, c1}}
    end
  end

  defp deepen(k, book, {:trunc, a}, unfold) do
    with {:ok, a1} <- nf(fuel_dec(k), book, a, unfold), do: {:ok, {:trunc, a1}}
  end

  defp deepen(k, book, {:tinc, a}, unfold) do
    with {:ok, a1} <- nf(fuel_dec(k), book, a, unfold), do: {:ok, {:tinc, a1}}
  end

  defp deepen(k, book, {:tsquash, x, y, r}, unfold) do
    with {:ok, x1} <- nf(fuel_dec(k), book, x, unfold),
         {:ok, y1} <- nf(fuel_dec(k), book, y, unfold),
         {:ok, r1} <- nf(fuel_dec(k), book, r, unfold) do
      {:ok, {:tsquash, x1, y1, r1}}
    end
  end

  defp deepen(k, book, {:trec, a, b, h, f, e}, unfold) do
    with {:ok, a1} <- nf(fuel_dec(k), book, a, unfold),
         {:ok, b1} <- nf(fuel_dec(k), book, b, unfold),
         {:ok, h1} <- nf(fuel_dec(k), book, h, unfold),
         {:ok, f1} <- nf(fuel_dec(k), book, f, unfold),
         {:ok, e1} <- nf(fuel_dec(k), book, e, unfold) do
      {:ok, {:trec, a1, b1, h1, f1, e1}}
    end
  end

  defp deepen(k, book, {:quot, a, r}, unfold) do
    with {:ok, a1} <- nf(fuel_dec(k), book, a, unfold),
         {:ok, r1} <- nf(fuel_dec(k), book, r, unfold) do
      {:ok, {:quot, a1, r1}}
    end
  end

  defp deepen(k, book, {:qcls, a}, unfold) do
    with {:ok, a1} <- nf(fuel_dec(k), book, a, unfold), do: {:ok, {:qcls, a1}}
  end

  defp deepen(k, book, {:qeq, a, b, rel, r}, unfold) do
    with {:ok, a1} <- nf(fuel_dec(k), book, a, unfold),
         {:ok, b1} <- nf(fuel_dec(k), book, b, unfold),
         {:ok, rel1} <- nf(fuel_dec(k), book, rel, unfold),
         {:ok, r1} <- nf(fuel_dec(k), book, r, unfold) do
      {:ok, {:qeq, a1, b1, rel1, r1}}
    end
  end

  defp deepen(k, book, {:qsquash, p, q, r}, unfold) do
    with {:ok, p1} <- nf(fuel_dec(k), book, p, unfold),
         {:ok, q1} <- nf(fuel_dec(k), book, q, unfold),
         {:ok, r1} <- nf(fuel_dec(k), book, r, unfold) do
      {:ok, {:qsquash, p1, q1, r1}}
    end
  end

  defp deepen(k, book, {:qind, a, r, b, h, f, resp, e}, unfold) do
    with {:ok, a1} <- nf(fuel_dec(k), book, a, unfold),
         {:ok, r1} <- nf(fuel_dec(k), book, r, unfold),
         {:ok, b1} <- nf(fuel_dec(k), book, b, unfold),
         {:ok, h1} <- nf(fuel_dec(k), book, h, unfold),
         {:ok, f1} <- nf(fuel_dec(k), book, f, unfold),
         {:ok, resp1} <- nf(fuel_dec(k), book, resp, unfold),
         {:ok, e1} <- nf(fuel_dec(k), book, e, unfold) do
      {:ok, {:qind, a1, r1, b1, h1, f1, resp1, e1}}
    end
  end

  defp deepen(k, book, {:pdiscr, b, p}, unfold) do
    with {:ok, b1} <- nf(fuel_dec(k), book, b, unfold),
         {:ok, p1} <- nf(fuel_dec(k), book, p, unfold) do
      {:ok, {:pdiscr, b1, p1}}
    end
  end

  defp deepen(_k, _book, t, _unfold), do: {:ok, t}

  defp deepen_words(_k, _book, [], _unfold), do: {:ok, []}

  defp deepen_words(k, book, [t | ts], unfold) do
    with {:ok, t1} <- nf(fuel_dec(k), book, t, unfold),
         {:ok, ts1} <- deepen_words(k, book, ts, unfold),
         do: {:ok, [t1 | ts1]}
  end

  defp fuel_dec(k) when k > 0, do: k - 1
  defp fuel_dec(_), do: 0

  # Fuelled, as Agda's isData: fuel also bounds the descent into data
  # parameters and live constructor fields (a spec definition may be
  # recursive: X : Type := D X).
  defp is_data(k, book, t), do: is_data(k, book, t, MapSet.new())

  defp is_data(0, _book, _t, _seen), do: {:error, @out_of_fuel}

  defp is_data(k, book, t, seen) do
    with {:ok, t1} <- whnf(k, book, t) do
      {h, as} = apps(t1)
      k = k - 1

      case h do
        :nat ->
          {:ok, as == []}

        :string ->
          {:ok, as == []}

        :bytes ->
          {:ok, as == []}

        :slice ->
          {:ok, as == []}

        :unit ->
          {:ok, as == []}

        :empty ->
          {:ok, as == []}

        :i64 ->
          {:ok, as == []}

        :f32ty ->
          {:ok, as == []}

        {:tensor, _, _} ->
          {:ok, as == []}

        {:word, {:ty, _}, []} ->
          {:ok, as == []}

        {:word, :bool, []} ->
          {:ok, as == []}

        {:word, {:optk, _}, []} ->
          {:ok, as == []}

        {:word, :opt, [a]} when as == [] ->
          is_data(k, book, a, seen)

        {:def, n} ->
          case lookup_data(book, n) do
            {:ok, d} ->
              np = length(d.params)

              if length(as) < np do
                {:ok, false}
              else
                params = Enum.take(as, np)

                with {:ok, true} <- all_data(k, book, params, seen) do
                  if MapSet.member?(seen, n) do
                    {:ok, true}
                  else
                    data_ctors(k, book, d.ctors, params, MapSet.put(seen, n))
                  end
                end
              end

            _ ->
              {:ok, false}
          end

        {:prod, a, b} when as == [] ->
          all_data(k, book, [a, b], seen)

        _ ->
          {:ok, false}
      end
    end
  end

  defp data_ctors(_k, _book, [], _params, _seen), do: {:ok, true}

  defp data_ctors(k, book, [c | cs], params, seen) do
    case inst_params(k, book, c.type, params) do
      {:ok, rest} ->
        with {:ok, true} <- data_tel(k, book, rest, seen) do
          data_ctors(k, book, cs, params, seen)
        end

      {:error, @out_of_fuel} = err ->
        err

      {:error, _} ->
        {:ok, false}
    end
  end

  defp data_tel(0, _book, _t, _seen), do: {:error, @out_of_fuel}

  defp data_tel(k, book, t, seen) do
    with {:ok, t1} <- whnf(k, book, t) do
      case t1 do
        {:pi, q, a, _x, b} ->
          case Grade.kernel_qty(q) do
            :erased ->
              data_tel(k - 1, book, b, seen)

            :reuse ->
              with {:ok, true} <- is_copy(k - 1, book, a, seen) do
                data_tel(k - 1, book, b, seen)
              end

            _ ->
              with {:ok, true} <- is_data(k - 1, book, a, seen) do
                data_tel(k - 1, book, b, seen)
              end
          end

        _ ->
          {:ok, true}
      end
    end
  end

  # Copyable (Agda's isCopy): Data, a Π, or a product of copyable types.
  # A + binder asks this; an argument at a + position whose type is
  # copyable and not Data has its uses scaled to ω (scale_omega).
  defp is_copy(k, book, t), do: is_copy(k, book, t, MapSet.new())

  defp is_copy(0, _book, _t, _seen), do: {:error, @out_of_fuel}

  defp is_copy(k, book, t, seen) do
    with {:ok, t1} <- whnf(k, book, t) do
      case t1 do
        {:pi, _, _, _, _} ->
          {:ok, true}

        {:prod, a, b} ->
          case is_copy(k - 1, book, a, seen) do
            {:ok, true} -> is_copy(k - 1, book, b, seen)
            other -> other
          end

        _ ->
          is_data(k, book, t1, seen)
      end
    end
  end

  @not_copy "+ requires a copyable type: Data, a pair of them, or a function"

  defp guard_copy(k, book, a) do
    case is_copy(k, book, a) do
      {:ok, true} -> :ok
      {:ok, false} -> {:error, @not_copy}
      err -> err
    end
  end

  # Uses of an argument at a + position: unchanged for Data (a value
  # copies by value), scaled to ω otherwise (a closure duplicates what it
  # captured), so check_bound refuses captured affine variables.
  defp reuse_arg_uses(k, book, a, au) do
    case is_data(k, book, a) do
      {:ok, true} -> {:ok, au}
      {:ok, false} -> with :ok <- guard_copy(k, book, a), do: {:ok, scale_omega(au)}
      err -> err
    end
  end

  defp scale_omega(us),
    do:
      Enum.map(us, fn
        :u1 -> :uw
        u -> u
      end)

  defp all_data(_k, _book, [], _seen), do: {:ok, true}

  defp all_data(k, book, [a | as], seen) do
    case is_data(k, book, a, seen) do
      {:ok, true} -> all_data(k, book, as, seen)
      other -> other
    end
  end

  # Shape of a run type after one whnf, read syntactically as Agda's
  # runTy: a variable, a leaf type, a Π whose codomain is one, a product
  # of two, ν F with F one (the bound variable counts as a run type), a
  # data type or an application of one.
  # Each Π codomain, product side, and ν body is reduced before it is read,
  # so a definition naming a type counts as the type it names.
  defp run_ty(0, _book, _t), do: {:error, @out_of_fuel}

  defp run_ty(k, book, t) do
    with {:ok, t1} <- whnf(k, book, t), do: run_ty_w(k - 1, book, t1)
  end

  defp run_ty_w(k, book, {:pi, _, _, _, b}), do: run_ty(k, book, b)
  defp run_ty_w(k, book, {:nu, f}), do: run_ty(k, book, f)

  defp run_ty_w(k, book, {:prod, a, b}) do
    case run_ty(k, book, a) do
      {:ok, true} -> run_ty(k, book, b)
      other -> other
    end
  end

  defp run_ty_w(_k, book, t), do: {:ok, run_ty_n(book, t)}

  defp run_ty_n(_book, {:var, _}), do: true
  defp run_ty_n(_book, :atom), do: true
  defp run_ty_n(_book, :string), do: true
  defp run_ty_n(_book, :bytes), do: true
  defp run_ty_n(_book, :slice), do: true
  defp run_ty_n(_book, {:bufty, _}), do: true
  defp run_ty_n(_book, :nat), do: true
  defp run_ty_n(_book, :unit), do: true
  defp run_ty_n(_book, :empty), do: true
  defp run_ty_n(_book, :i64), do: true
  defp run_ty_n(_book, :f32ty), do: true
  defp run_ty_n(_book, {:tensor, _, _}), do: true
  defp run_ty_n(_book, {:word, {:ty, _}, []}), do: true
  defp run_ty_n(_book, {:word, :bool, []}), do: true
  defp run_ty_n(_book, {:word, {:optk, _}, []}), do: true
  defp run_ty_n(book, {:word, :opt, [a]}), do: run_ty_n(book, a)
  defp run_ty_n(book, {:pi, _, _, _, b}), do: run_ty_n(book, b)
  defp run_ty_n(book, {:nu, f}), do: run_ty_n(book, f)
  defp run_ty_n(book, {:prod, a, b}), do: run_ty_n(book, a) and run_ty_n(book, b)
  defp run_ty_n(book, {:app, f, _}), do: run_ty_n(book, f)
  defp run_ty_n(book, {:def, n}), do: data_name?(book, n)
  defp run_ty_n(_book, _), do: false

  # -- conversion ------------------------------------------------------------
  #
  # Fuel left by a call is the depth it did not use. Each subterm of one
  # weak-head form is given the same depth (a wide term keeps the budget
  # a single spine used to have). The two alternatives of a stuck
  # definition share it: argument comparison spends some, and the one
  # unfolding that follows a failure gets what remains. A second copy is
  # never started, so the work grows with the fuel.
  #
  # `seen` is the definitions whose unfolding is in progress. A recursive
  # application is unfolded when the match it reduces to can fire. While
  # it is in `seen`, that match did not fire, so the application is
  # neutral and only its arguments are compared. One unfolding is still
  # tried before that, which is what makes an argument the body does not
  # use convertible (`drop b n := match n ...` with `b` absent). A
  # difference that unfolding does not erase is a conversion failure.
  # Running out of fuel is only the budget reaching zero.

  defp syn_eq(a, b), do: a == b

  defp step do
    case Process.get(:muro_conv_steps) do
      n when is_integer(n) -> Process.put(:muro_conv_steps, n + 1)
      _ -> :ok
    end
  end

  defp conv(k, book, names, u, v) do
    case conv_f(k, book, names, u, v, []) do
      {:ok, _} -> :ok
      {:error, msg, _} -> {:error, msg}
    end
  end

  defp conv_f(k, _book, _names, _u, _v, _seen) when k <= 0 do
    step()
    {:error, @out_of_fuel, 0}
  end

  defp conv_f(k, book, names, u, v, seen) do
    step()

    if syn_eq(u, v) do
      {:ok, k}
    else
      stuck_f(k, book, names, u, v, seen)
    end
  end

  defp stuck_f(k, book, names, u, v, seen) do
    case {apps(u), apps(v)} do
      {{{:def, i}, [_ | _] = as}, {{:def, i}, [_ | _] = bs}} ->
        # Arguments first, at the fuel this alternative has. Success is
        # congruence. Out of fuel stops here: the unfolding is not started
        # on a spent budget. A definite mismatch unfolds once, with `i`
        # recorded so a stuck re-entry does not unfold again.
        case conv_args_f(k - 1, book, names, as, bs, seen) do
          {:ok, k1} ->
            {:ok, k1}

          {:error, msg, k1} ->
            cond do
              k1 <= 0 ->
                {:error, @out_of_fuel, 0}

              out_of_fuel?(msg) ->
                {:error, msg, k1}

              i in seen ->
                # The one unfolding is already in progress. Unfold again
                # only when the match fires; otherwise the mismatch stands.
                stuck_progress(k1, book, names, u, v, seen, msg)

              true ->
                conv_whnf_f(k1, book, names, u, v, [i | seen])
            end
        end

      _ ->
        conv_whnf_f(k - 1, book, names, u, v, seen)
    end
  end

  # `whnf` has already ι-reduced a constructor scrutinee, so a remaining
  # eliminator did not fire. The two applications are neutral.
  defp stuck_progress(k, book, names, u, v, seen, clash) do
    case {whnf(k, book, u), whnf(k, book, v)} do
      {{:ok, u1}, {:ok, v1}} ->
        cond do
          syn_eq(u1, v1) ->
            {:ok, k}

          stuck_form?(u1) and stuck_form?(v1) ->
            {:error, clash, k}

          true ->
            conv_n(k, book, names, u1, v1, seen)
        end

      {{:error, msg}, _} ->
        {:error, msg, 0}

      {_, {:error, msg}} ->
        {:error, msg, 0}
    end
  end

  defp stuck_form?({:mdata, _, _, _}), do: true
  defp stuck_form?({:mwbool, _, _, _}), do: true
  defp stuck_form?({:mopt, _, _, _}), do: true
  defp stuck_form?({:mnat, _, _, _, _}), do: true
  defp stuck_form?({:memp, _, _}), do: true
  defp stuck_form?({:munit, _, _, _}), do: true
  defp stuck_form?({:matom, _, _, _}), do: true
  defp stuck_form?({:letp, _, _}), do: true
  defp stuck_form?({:ucons, _}), do: true
  defp stuck_form?(_), do: false

  defp conv_whnf_f(k, _book, _names, _u, _v, _seen) when k <= 0,
    do: {:error, @out_of_fuel, 0}

  defp conv_whnf_f(k, book, names, u, v, seen) do
    with {:ok, u1} <- whnf(k, book, u),
         {:ok, v1} <- whnf(k, book, v) do
      conv_n(k, book, names, u1, v1, seen)
    else
      {:error, msg} -> {:error, msg, 0}
    end
  end

  defp conv_args_f(k, book, names, as, bs, seen) do
    conv_args_f(k, k, book, names, as, bs, seen)
  end

  defp conv_args_f(kmin, _k, _book, _names, [], [], _seen), do: {:ok, kmin}

  defp conv_args_f(_kmin, k, _book, _names, _, [], _seen),
    do: {:error, "conv: spine length mismatch", k}

  defp conv_args_f(_kmin, k, _book, _names, [], _, _seen),
    do: {:error, "conv: spine length mismatch", k}

  defp conv_args_f(kmin, k, book, names, [a | as], [b | bs], seen) do
    case conv_f(k, book, names, a, b, seen) do
      {:ok, k1} -> conv_args_f(min(kmin, k1), k, book, names, as, bs, seen)
      {:error, msg, k1} -> {:error, msg, min(kmin, k1)}
    end
  end

  # Each component is given `k`, not what its sibling left. The value
  # returned is the least leftover, so a caller that shares fuel sees
  # the deepest component.
  defp conv_all(k, calls) do
    Enum.reduce_while(calls, {:ok, k}, fn call, {:ok, kmin} ->
      case call.() do
        {:ok, k1} -> {:cont, {:ok, min(kmin, k1)}}
        {:error, msg, k1} -> {:halt, {:error, msg, min(kmin, k1)}}
      end
    end)
  end

  defp at(k, book, names, u, v, seen), do: fn -> conv_f(k, book, names, u, v, seen) end

  defp conv_n(k, _book, _names, a, a, _seen), do: {:ok, k}

  defp conv_n(k, _book, names, {:nat, n}, {:nat, m}, _seen)
       when is_integer(n) and is_integer(m) do
    {:error, "cannot convert #{Print.term({:nat, n}, names)} ≁ #{Print.term({:nat, m}, names)}",
     k}
  end

  defp conv_n(k, book, names, {:nat, n}, v, seen) when is_integer(n) and n >= 0 do
    conv_n(k, book, names, Muro.Word.nat_ctor({:nat, n}), v, seen)
  end

  defp conv_n(k, book, names, u, {:nat, n}, seen) when is_integer(n) and n >= 0 do
    conv_n(k, book, names, u, Muro.Word.nat_ctor({:nat, n}), seen)
  end

  defp conv_n(k, book, names, {:su, a}, {:su, b}, seen), do: conv_f(k, book, names, a, b, seen)
  defp conv_n(k, _book, _names, {:var, i}, {:var, i}, _seen), do: {:ok, k}

  defp conv_n(k, book, names, {:pi, q, a, x, b}, {:pi, q, a1, _, b1}, seen) do
    conv_all(k, [at(k, book, names, a, a1, seen), at(k, book, [x | names], b, b1, seen)])
  end

  defp conv_n(k, book, names, {:lam, q, a, x, t}, {:lam, q, a1, _, t1}, seen) do
    conv_all(k, [at(k, book, names, a, a1, seen), at(k, book, [x | names], t, t1, seen)])
  end

  defp conv_n(k, book, names, {:app, f, a}, {:app, g, b}, seen) do
    conv_all(k, [at(k, book, names, f, g, seen), at(k, book, names, a, b, seen)])
  end

  defp conv_n(k, book, names, {:idt, a, x, y}, {:idt, a1, x1, y1}, seen) do
    conv_all(k, [
      at(k, book, names, a, a1, seen),
      at(k, book, names, x, x1, seen),
      at(k, book, names, y, y1, seen)
    ])
  end

  defp conv_n(k, book, names, {:pathp, x, a, a0, a1}, {:pathp, _, b, b0, b1}, seen) do
    conv_all(k, [
      at(k, book, [x | names], a, b, seen),
      at(k, book, names, a0, b0, seen),
      at(k, book, names, a1, b1, seen)
    ])
  end

  defp conv_n(k, book, names, {:plam, x, t}, {:plam, _, t1}, seen) do
    conv_f(k, book, [x | names], t, t1, seen)
  end

  defp conv_n(k, book, names, {:papp, p, r}, {:papp, p1, r1}, seen) do
    conv_all(k, [at(k, book, names, p, p1, seen), at(k, book, names, r, r1, seen)])
  end

  defp conv_n(k, book, names, {:coe, r, s, i, a, e}, {:coe, r1, s1, _, a1, e1}, seen) do
    conv_all(k, [
      at(k, book, names, r, r1, seen),
      at(k, book, names, s, s1, seen),
      at(k, book, [i | names], a, a1, seen),
      at(k, book, names, e, e1, seen)
    ])
  end

  defp conv_n(
         k,
         book,
         names,
         {:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c},
         {:hcom, r1, s1, _, a1, x1, _, u01, _, u11, _, c1},
         seen
       ) do
    conv_all(k, [
      at(k, book, names, r, r1, seen),
      at(k, book, names, s, s1, seen),
      at(k, book, [j | names], a, a1, seen),
      at(k, book, names, x, x1, seen),
      at(k, book, [k0 | names], u0, u01, seen),
      at(k, book, [k1 | names], u1, u11, seen),
      at(k, book, [jc | names], c, c1, seen)
    ])
  end

  defp conv_n(k, book, names, {:trunc, a}, {:trunc, a1}, seen) do
    conv_f(k, book, names, a, a1, seen)
  end

  defp conv_n(k, book, names, {:tinc, a}, {:tinc, a1}, seen) do
    conv_f(k, book, names, a, a1, seen)
  end

  defp conv_n(k, book, names, {:tsquash, x, y, r}, {:tsquash, x1, y1, r1}, seen) do
    conv_all(k, [
      at(k, book, names, x, x1, seen),
      at(k, book, names, y, y1, seen),
      at(k, book, names, r, r1, seen)
    ])
  end

  defp conv_n(k, book, names, {:trec, a, b, h, f, e}, {:trec, a1, b1, h1, f1, e1}, seen) do
    conv_all(k, [
      at(k, book, names, a, a1, seen),
      at(k, book, names, b, b1, seen),
      at(k, book, names, h, h1, seen),
      at(k, book, names, f, f1, seen),
      at(k, book, names, e, e1, seen)
    ])
  end

  defp conv_n(k, book, names, {:quot, a, r}, {:quot, a1, r1}, seen) do
    conv_all(k, [at(k, book, names, a, a1, seen), at(k, book, names, r, r1, seen)])
  end

  defp conv_n(k, book, names, {:qcls, a}, {:qcls, a1}, seen) do
    conv_f(k, book, names, a, a1, seen)
  end

  defp conv_n(k, book, names, {:qeq, a, b, rel, r}, {:qeq, a1, b1, rel1, r1}, seen) do
    conv_all(k, [
      at(k, book, names, a, a1, seen),
      at(k, book, names, b, b1, seen),
      at(k, book, names, rel, rel1, seen),
      at(k, book, names, r, r1, seen)
    ])
  end

  defp conv_n(k, book, names, {:qsquash, p, q, r}, {:qsquash, p1, q1, r1}, seen) do
    conv_all(k, [
      at(k, book, names, p, p1, seen),
      at(k, book, names, q, q1, seen),
      at(k, book, names, r, r1, seen)
    ])
  end

  defp conv_n(
         k,
         book,
         names,
         {:qind, a, r, b, h, f, resp, e},
         {:qind, a1, r1, b1, h1, f1, resp1, e1},
         seen
       ) do
    conv_all(k, [
      at(k, book, names, a, a1, seen),
      at(k, book, names, r, r1, seen),
      at(k, book, names, b, b1, seen),
      at(k, book, names, h, h1, seen),
      at(k, book, names, f, f1, seen),
      at(k, book, names, resp, resp1, seen),
      at(k, book, names, e, e1, seen)
    ])
  end

  defp conv_n(k, book, names, {:pdiscr, b, p}, {:pdiscr, b1, p1}, seen) do
    conv_all(k, [at(k, book, names, b, b1, seen), at(k, book, names, p, p1, seen)])
  end

  defp conv_n(k, book, names, {:mnat, e, p, z, s}, {:mnat, e1, p1, z1, s1}, seen) do
    conv_all(k, [
      at(k, book, names, e, e1, seen),
      at(k, book, names, p, p1, seen),
      at(k, book, names, z, z1, seen),
      at(k, book, names, s, s1, seen)
    ])
  end

  defp conv_n(k, book, names, {:memp, e, p}, {:memp, e1, p1}, seen) do
    conv_all(k, [at(k, book, names, e, e1, seen), at(k, book, names, p, p1, seen)])
  end

  defp conv_n(k, book, names, {:munit, e, p, u}, {:munit, e1, p1, u1}, seen) do
    conv_all(k, [
      at(k, book, names, e, e1, seen),
      at(k, book, names, p, p1, seen),
      at(k, book, names, u, u1, seen)
    ])
  end

  defp conv_n(k, book, names, {:rwt, e, p, t}, {:rwt, e1, p1, t1}, seen) do
    conv_all(k, [
      at(k, book, names, e, e1, seen),
      at(k, book, names, p, p1, seen),
      at(k, book, names, t, t1, seen)
    ])
  end

  defp conv_n(k, book, names, {:ann, e, a}, {:ann, e1, a1}, seen) do
    conv_all(k, [at(k, book, names, e, e1, seen), at(k, book, names, a, a1, seen)])
  end

  defp conv_n(k, book, names, {:prod, a, b}, {:prod, a1, b1}, seen) do
    conv_all(k, [at(k, book, names, a, a1, seen), at(k, book, names, b, b1, seen)])
  end

  defp conv_n(k, book, names, {:pair, a, b}, {:pair, a1, b1}, seen) do
    conv_all(k, [at(k, book, names, a, a1, seen), at(k, book, names, b, b1, seen)])
  end

  defp conv_n(k, book, names, {:letp, e, t}, {:letp, e1, t1}, seen) do
    conv_all(k, [at(k, book, names, e, e1, seen), at(k, book, ["b", "a" | names], t, t1, seen)])
  end

  defp conv_n(k, book, names, {:nu, f}, {:nu, f1}, seen), do: conv_f(k, book, names, f, f1, seen)

  defp conv_n(k, book, names, {:bisim, s, t}, {:bisim, s1, t1}, seen) do
    conv_all(k, [at(k, book, names, s, s1, seen), at(k, book, names, t, t1, seen)])
  end

  defp conv_n(k, book, names, {:unf, s, f}, {:unf, s1, f1}, seen) do
    conv_all(k, [at(k, book, names, s, s1, seen), at(k, book, names, f, f1, seen)])
  end

  defp conv_n(k, book, names, {:ucons, s}, {:ucons, s1}, seen),
    do: conv_f(k, book, names, s, s1, seen)

  defp conv_n(k, book, names, {:tensor, d, s}, {:tensor, d1, s1}, seen) do
    conv_all(k, [at(k, book, names, d, d1, seen), at(k, book, names, s, s1, seen)])
  end

  defp conv_n(k, book, names, {:addi, x, y}, {:addi, x1, y1}, seen) do
    conv_all(k, [at(k, book, names, x, x1, seen), at(k, book, names, y, y1, seen)])
  end

  defp conv_n(k, book, names, {:muli, x, y}, {:muli, x1, y1}, seen) do
    conv_all(k, [at(k, book, names, x, x1, seen), at(k, book, names, y, y1, seen)])
  end

  defp conv_n(k, book, names, {:addt, t, u}, {:addt, t1, u1}, seen) do
    conv_all(k, [at(k, book, names, t, t1, seen), at(k, book, names, u, u1, seen)])
  end

  defp conv_n(k, book, names, {:toi64, t}, {:toi64, t1}, seen),
    do: conv_f(k, book, names, t, t1, seen)

  defp conv_n(k, book, names, {:packi, x, y}, {:packi, x1, y1}, seen) do
    conv_all(k, [at(k, book, names, x, x1, seen), at(k, book, names, y, y1, seen)])
  end

  defp conv_n(k, book, names, {:word, op, xs}, {:word, op, ys}, seen),
    do: conv_args_f(k, k, book, names, xs, ys, seen)

  # ⇒-f32 converts pointwise. The operator does not commute.
  defp conv_n(k, book, names, {:f32, op, xs}, {:f32, op, ys}, seen),
    do: conv_args_f(k, k, book, names, xs, ys, seen)

  defp conv_n(k, book, names, {:scat, a, b}, {:scat, a1, b1}, seen) do
    conv_all(k, [at(k, book, names, a, a1, seen), at(k, book, names, b, b1, seen)])
  end

  defp conv_n(k, book, names, {:slen, a}, {:slen, a1}, seen),
    do: conv_f(k, book, names, a, a1, seen)

  defp conv_n(k, book, names, {:seq, a, b}, {:seq, a1, b1}, seen) do
    conv_all(k, [at(k, book, names, a, a1, seen), at(k, book, names, b, b1, seen)])
  end

  defp conv_n(k, book, names, {:bcat, a, b}, {:bcat, a1, b1}, seen),
    do: conv_pair(k, book, names, a, b, a1, b1, seen)

  defp conv_n(k, book, names, {:blen, a}, {:blen, a1}, seen),
    do: conv_f(k, book, names, a, a1, seen)

  defp conv_n(k, book, names, {:beq, a, b}, {:beq, a1, b1}, seen),
    do: conv_pair(k, book, names, a, b, a1, b1, seen)

  defp conv_n(k, book, names, {:xlen, a}, {:xlen, a1}, seen),
    do: conv_f(k, book, names, a, a1, seen)

  defp conv_n(k, book, names, {:xeq, a, b}, {:xeq, a1, b1}, seen),
    do: conv_pair(k, book, names, a, b, a1, b1, seen)

  defp conv_n(k, book, names, {:bget, a, b}, {:bget, a1, b1}, seen),
    do: conv_pair(k, book, names, a, b, a1, b1, seen)

  defp conv_n(k, book, names, {:aget, a, b}, {:aget, a1, b1}, seen),
    do: conv_pair(k, book, names, a, b, a1, b1, seen)

  defp conv_n(k, book, names, {:btil, a, b}, {:btil, a1, b1}, seen),
    do: conv_pair(k, book, names, a, b, a1, b1, seen)

  defp conv_n(k, book, names, {:baft, a, b}, {:baft, a1, b1}, seen),
    do: conv_pair(k, book, names, a, b, a1, b1, seen)

  defp conv_n(k, book, names, {:bunc, a}, {:bunc, a1}, seen),
    do: conv_f(k, book, names, a, a1, seen)

  defp conv_n(k, book, names, {:sbytes, a}, {:sbytes, a1}, seen),
    do: conv_f(k, book, names, a, a1, seen)

  defp conv_n(k, book, names, {:bsub, a, b, c}, {:bsub, a1, b1, c1}, seen) do
    conv_all(k, [
      at(k, book, names, a, a1, seen),
      at(k, book, names, b, b1, seen),
      at(k, book, names, c, c1, seen)
    ])
  end

  defp conv_n(k, book, names, {tag, ty, z, f, s}, {tag, ty1, z1, f1, s1}, seen)
       when tag in [:bfold, :afold] do
    conv_all(k, [
      at(k, book, names, ty, ty1, seen),
      at(k, book, names, z, z1, seen),
      at(k, book, names, f, f1, seen),
      at(k, book, names, s, s1, seen)
    ])
  end

  defp conv_n(k, book, names, {:bufty, e}, {:bufty, e1}, seen),
    do: conv_f(k, book, names, e, e1, seen)

  defp conv_n(k, _book, _names, {:buflit, ek, vs}, {:buflit, ek, vs}, _seen), do: {:ok, k}

  defp conv_n(k, book, names, {:withbuf, e, n, i, r, f}, {:withbuf, e1, n1, i1, r1, f1}, seen) do
    conv_all(k, [
      at(k, book, names, e, e1, seen),
      at(k, book, names, n, n1, seen),
      at(k, book, names, i, i1, seen),
      at(k, book, names, r, r1, seen),
      at(k, book, names, f, f1, seen)
    ])
  end

  defp conv_n(k, book, names, {:buflen, b}, {:buflen, b1}, seen),
    do: conv_f(k, book, names, b, b1, seen)

  defp conv_n(k, book, names, {:bufget, b, i}, {:bufget, b1, i1}, seen),
    do: conv_pair(k, book, names, b, i, b1, i1, seen)

  defp conv_n(k, book, names, {:bufset, b, i, v}, {:bufset, b1, i1, v1}, seen) do
    conv_all(k, [
      at(k, book, names, b, b1, seen),
      at(k, book, names, i, i1, seen),
      at(k, book, names, v, v1, seen)
    ])
  end

  defp conv_n(k, book, names, {:bufswap, b, i, v}, {:bufswap, b1, i1, v1}, seen) do
    conv_all(k, [
      at(k, book, names, b, b1, seen),
      at(k, book, names, i, i1, seen),
      at(k, book, names, v, v1, seen)
    ])
  end

  defp conv_n(k, book, names, {:mdata, e, p, bs}, {:mdata, e1, p1, bs1}, seen) do
    case conv_all(k, [at(k, book, names, e, e1, seen), at(k, book, names, p, p1, seen)]) do
      {:ok, k1} -> conv_mdata_bs(k, k1, book, names, bs, bs1, seen)
      err -> err
    end
  end

  defp conv_n(k, book, names, {tag, e, p, bs}, {tag, e1, p1, bs1}, seen)
       when tag in [:mwbool, :mopt] do
    case conv_all(k, [at(k, book, names, e, e1, seen), at(k, book, names, p, p1, seen)]) do
      {:ok, k1} -> conv_mdata_bs(k, k1, book, names, bs, bs1, seen)
      err -> err
    end
  end

  defp conv_n(k, _book, names, u, v, _seen),
    do: {:error, "cannot convert #{Print.term(u, names)} ≁ #{Print.term(v, names)}", k}

  defp conv_pair(k, book, names, a, b, a1, b1, seen) do
    conv_all(k, [at(k, book, names, a, a1, seen), at(k, book, names, b, b1, seen)])
  end

  defp conv_mdata_bs(_k, kmin, _book, _names, [], [], _seen), do: {:ok, kmin}

  defp conv_mdata_bs(k, kmin, book, names, [{n, ar, b} | bs], [{n, ar, b1} | bs1], seen) do
    case conv_f(k, book, names, b, b1, seen) do
      {:ok, k1} -> conv_mdata_bs(k, min(kmin, k1), book, names, bs, bs1, seen)
      {:error, msg, k1} -> {:error, msg, min(kmin, k1)}
    end
  end

  defp conv_mdata_bs(_k, kmin, _, _, _, _, _),
    do: {:error, "match branches do not convert", kmin}

  defp view_pi(k, book, t, names) do
    case whnf(k, book, t) do
      {:ok, {:pi, q, a, _, b}} -> {:ok, {q, a, b}}
      {:ok, t1} -> {:error, "expected Π, got #{Print.term(t1, names)}"}
      err -> err
    end
  end

  defp view_id(k, book, t, names) do
    case whnf(k, book, t) do
      {:ok, {:idt, a, x, y}} -> {:ok, {a, x, y}}
      {:ok, t1} -> {:error, "expected Id, got #{Print.term(t1, names)}"}
      err -> err
    end
  end

  defp view_path(k, book, t, names) do
    case whnf(k, book, t) do
      {:ok, {:pathp, _, a, a0, a1}} -> {:ok, {a, a0, a1}}
      {:ok, t1} -> {:error, "expected path type, got #{Print.term(t1, names)}"}
      err -> err
    end
  end

  defp view_trunc(k, book, t, names) do
    case whnf(k, book, t) do
      {:ok, {:trunc, a}} -> {:ok, a}
      {:ok, t1} -> {:error, "expected Trunc type, got #{Print.term(t1, names)}"}
      err -> err
    end
  end

  defp view_quot(k, book, t, names) do
    case whnf(k, book, t) do
      {:ok, {:quot, a, r}} -> {:ok, {a, r}}
      {:ok, t1} -> {:error, "expected Quot type, got #{Print.term(t1, names)}"}
      err -> err
    end
  end

  defp nx_dtype_ok(k, book, t) do
    case whnf(k, book, t) do
      {:ok, :i64} -> :ok
      {:ok, :f32ty} -> :ok
      {:ok, _} -> {:error, "Tensor dtype must be I64 or F32"}
      err -> err
    end
  end

  defp float_id_ok(k, book, a) do
    forbidden = {:error, "kernel identity is not defined on F32"}

    case whnf(k, book, a) do
      {:ok, :f32ty} ->
        forbidden

      {:ok, {:tensor, d, _}} ->
        case whnf(k, book, d) do
          {:ok, :f32ty} -> forbidden
          {:ok, _} -> :ok
          err -> err
        end

      {:ok, _} ->
        :ok

      err ->
        err
    end
  end

  defp not_ivl(k, book, ty) do
    case whnf(k, book, ty) do
      {:ok, :ivl} -> {:error, "interval sort I is not a type"}
      {:ok, _} -> :ok
      err -> err
    end
  end

  # packI shape: toI64 (suc (suc 0))
  defp i64two, do: {:word, {:lit, :i64, 2}, []}

  defp view_prod(k, book, t, names) do
    case whnf(k, book, t) do
      {:ok, {:prod, a, b}} -> {:ok, {a, b}}
      {:ok, t1} -> {:error, "expected ×, got #{Print.term(t1, names)}"}
      err -> err
    end
  end

  defp view_nu(k, book, t, names) do
    case whnf(k, book, t) do
      {:ok, {:nu, f}} -> {:ok, f}
      {:ok, t1} -> {:error, "expected ν, got #{Print.term(t1, names)}"}
      err -> err
    end
  end

  # ⇒-bisim: σ ~ τ unfolds to {head σ ≡ head τ} × (tail σ ~ tail τ).
  defp payload_ty(k, book, f) do
    case view_prod(k, book, Subst.inst(f, :unit), []) do
      {:ok, {a, _}} -> {:ok, a}
      err -> err
    end
  end

  defp expand_bisim(k, book, rs, gamma, s, t) do
    with {:ok, {ts, _}} <- infer(k, book, rs, gamma, :spec, s),
         {:ok, f} <- view_nu(k, book, ts, names_of(rs, gamma)),
         {:ok, a} <- payload_ty(k, book, f),
         {:ok, {tt, _}} <- infer(k, book, rs, gamma, :spec, t),
         :ok <- conv(k, book, names_of(rs, gamma), ts, tt) do
      {:ok, Subst.bisim(a, s, t)}
    end
  end

  # Descent exemption for the whole step of an indexed ν. In evidence a
  # self-call there need not descend. Where the block may occur is
  # guarded_tail?/2, not this flag.
  defp step_rec(rs, true), do: %{rs | guard: true}
  defp step_rec(rs, false), do: rs

  defp apply_fam(t, []), do: t
  defp apply_fam({:lam, _, _, _, b}, [i | is]), do: apply_fam(Subst.inst(b, i), is)
  defp apply_fam(t, [i | is]), do: apply_fam({:app, t, i}, is)

  # A λ unfold at a declared family has no typing rule. The step is the
  # instantiated pair.
  @fam_lam "a λ unfold at a declared family is refused; write the instantiated pair"

  defp refuse_fam_lam(true), do: {:error, @fam_lam}
  defp refuse_fam_lam(false), do: :ok

  # The family product is the goal. A stream step is a function of the seed.
  defp check_unf_step(k, book, rs, gamma, mode, f, _s_ty, goal, true) do
    check(k, book, step_rec(rs, true), gamma, mode, f, goal)
  end

  defp check_unf_step(k, book, rs, gamma, mode, f, s_ty, goal, false) do
    check(
      k,
      book,
      step_rec(rs, false),
      gamma,
      mode,
      f,
      {:pi, :affine, s_ty, "_", Subst.wk(goal)}
    )
  end

  # A bare ν unfold is a stream: ν X. A × X with A free of X. A declared
  # family (fam) is the pair the body checked, not this shape.
  defp bare_stream(_k, _book, true, _ty), do: :ok

  defp bare_stream(k, book, false, ty) do
    case whnf(k, book, ty) do
      {:ok, {:nu, {:prod, b, {:var, 0}}}} ->
        if occurs?(0, b),
          do: {:error, "bare ν is not a stream"},
          else: :ok

      _ ->
        {:error, "bare ν is not a stream"}
    end
  end

  # Codomain of an unfold step, and whether the goal is an applied family.
  defp unf_step(k, book, rs, gamma, ty, seed_ty) do
    names = names_of(rs, gamma)

    with {:ok, t1} <- whnf(k, book, ty) do
      unf_step_of(k, book, rs, gamma, names, t1, seed_ty)
    end
  end

  defp unf_step_of(_k, _book, _rs, _gamma, _names, {:nu, f}, seed_ty) do
    {:ok, {Subst.inst(f, seed_ty), false}}
  end

  defp unf_step_of(k, book, rs, gamma, _names, {:bisim, s, u}, seed_ty) do
    with {:ok, expanded} <- expand_bisim(k, book, rs, gamma, s, u),
         {:ok, {{:prod, head, _tail}, true}} <-
           unf_step(k, book, rs, gamma, expanded, seed_ty) do
      # Keep the surface relation in every type position, not only at a
      # definition's codomain. The indexed ν still supplies the head goal.
      {:ok, {{:prod, head, {:bisim, Subst.tail(s), Subst.tail(u)}}, true}}
    end
  end

  defp unf_step_of(_k, _book, _rs, _gamma, names, t, _seed_ty) do
    case apps(t) do
      {{:nu, {:lam, _, _, _, _} = f}, [_ | _] = idxs} ->
        {:ok, {apply_fam(Subst.inst(f, {:nu, f}), idxs), true}}

      _ ->
        {:error, "expected ν, got #{Print.term(t, names)}"}
    end
  end

  # The instantiated uncons body of a declared family. The seed is not
  # an input: an applied λ body ignores it, and a bisimulation rebuilds
  # the surface relation as the tail. A bare ν and any other head fail,
  # so the caller keeps the seed's inference error.
  defp fam_goal(k, book, rs, gamma, ty) do
    case whnf(k, book, ty) do
      {:ok, t1} -> fam_goal_of(k, book, rs, gamma, t1)
      _ -> :error
    end
  end

  defp fam_goal_of(k, book, rs, gamma, {:bisim, s, u}) do
    with {:ok, expanded} <- expand_bisim(k, book, rs, gamma, s, u),
         {:ok, {:prod, head, _tail}} <- fam_goal(k, book, rs, gamma, expanded) do
      {:ok, {:prod, head, {:bisim, Subst.tail(s), Subst.tail(u)}}}
    else
      _ -> :error
    end
  end

  defp fam_goal_of(_k, _book, _rs, _gamma, t) do
    case apps(t) do
      {{:nu, {:lam, _, _, _, _} = f}, [_ | _] = idxs} ->
        {:ok, apply_fam(Subst.inst(f, {:nu, f}), idxs)}

      _ ->
        :error
    end
  end

  # Kind of a ν body. Stream (a product) is Type. A λ-telescope of any
  # length is the Π of its domains; Y does not occur in the kind.
  defp nu_kind(f), do: telescope(f, 0)

  defp telescope({:lam, q, a, x, t}, y) do
    with {:ok, a1} <- drop_var(a, y),
         {:ok, b} <- telescope(t, y + 1) do
      {:ok, {:pi, q, a1, x, b}}
    end
  end

  defp telescope(_, _), do: {:ok, :typ}

  # Agda's nuBodyProd: under its telescope a ν body is a product, since
  # an unfold step is a pair and uncons reads one back.
  defp nu_body_prod?({:lam, _, _, _, t}), do: nu_body_prod?(t)
  defp nu_body_prod?({:prod, _, _}), do: true
  defp nu_body_prod?(_), do: false

  defp drop_var(t, at) do
    try do
      {:ok,
       Subst.ren(
         fn
           i when i == at -> throw(:nu_kind_hit)
           i when i > at -> i - 1
           i -> i
         end,
         t
       )}
    catch
      :nu_kind_hit -> {:error, "ν kind mentions its binder"}
    end
  end

  defp view_data(k, book, t, names) do
    with {:ok, t1} <- whnf(k, book, t) do
      {h, args} = apps(t1)

      case h do
        {:def, n} ->
          case lookup_data(book, n) do
            {:ok, d} ->
              np = length(d.params)
              ni = length(Map.get(d, :indices, []))

              if length(args) == np + ni do
                {:ok, {d, n, Enum.take(args, np), Enum.drop(args, np)}}
              else
                {:error, "data applied to the wrong number of arguments"}
              end

            _ ->
              {:error, "expected data type, got #{Print.term(h, names)}"}
          end

        _ ->
          {:error, "expected data type, got #{Print.term(h, names)}"}
      end
    end
  end

  # Opt A, or the saturated Opt of a machine word. The payload is the
  # type the wsome binder has.
  defp view_opt(k, book, t, names) do
    with {:ok, t1} <- whnf(k, book, t) do
      case t1 do
        {:word, {:optk, kd}, []} ->
          {:ok, Word.word_ty(kd)}

        {:word, :opt, [a]} ->
          case is_data(k, book, a) do
            {:ok, true} -> {:ok, a}
            {:ok, false} -> {:error, "expected Opt, got #{Print.term(t1, names)}"}
            err -> err
          end

        _ ->
          {:error, "expected Opt, got #{Print.term(t1, names)}"}
      end
    end
  end

  defp ctor_spine(book, t) do
    {h, args} = apps(t)

    case h do
      {:def, n} ->
        case lookup_ctor(book, n) do
          {:ok, {_d, dname, ci, _c}} -> {:ok, {dname, ci, args}}
          _ -> :error
        end

      _ ->
        :error
    end
  end

  defp is_d_type?(book, dname, t) do
    case elem(apps(t), 0) do
      {:def, n} -> n == dname and data_name?(book, n)
      _ -> false
    end
  end

  # ⇒-unf productivity: a member of the recursive block may not occur in the pair's head.
  defp has_self?(%MapSet{} = block, {:def, name}), do: MapSet.member?(block, name)
  defp has_self?(self, {:def, name}) when self == name, do: true
  defp has_self?(self, {:app, f, a}), do: has_self?(self, f) or has_self?(self, a)
  defp has_self?(self, {:su, t}), do: has_self?(self, t)
  defp has_self?(self, {:pair, a, b}), do: has_self?(self, a) or has_self?(self, b)
  defp has_self?(self, {:letp, e, t}), do: has_self?(self, e) or has_self?(self, t)
  defp has_self?(self, {:unf, s, f}), do: has_self?(self, s) or has_self?(self, f)
  defp has_self?(self, {:ucons, s}), do: has_self?(self, s)
  defp has_self?(self, {:tensor, d, s}), do: has_self?(self, d) or has_self?(self, s)
  defp has_self?(self, {:addi, x, y}), do: has_self?(self, x) or has_self?(self, y)
  defp has_self?(self, {:muli, x, y}), do: has_self?(self, x) or has_self?(self, y)
  defp has_self?(self, {:addt, t, u}), do: has_self?(self, t) or has_self?(self, u)
  defp has_self?(self, {:toi64, t}), do: has_self?(self, t)
  defp has_self?(self, {:packi, x, y}), do: has_self?(self, x) or has_self?(self, y)

  defp has_self?(self, {:word, _, args}), do: Enum.any?(args, &has_self?(self, &1))
  defp has_self?(self, {:f32, _, args}), do: Enum.any?(args, &has_self?(self, &1))
  defp has_self?(self, {:scat, a, b}), do: has_self?(self, a) or has_self?(self, b)
  defp has_self?(self, {:slen, a}), do: has_self?(self, a)
  defp has_self?(self, {:seq, a, b}), do: has_self?(self, a) or has_self?(self, b)
  defp has_self?(self, {:lam, _, a, _, t}), do: has_self?(self, a) or has_self?(self, t)
  defp has_self?(self, {:pi, _, a, _, b}), do: has_self?(self, a) or has_self?(self, b)
  defp has_self?(self, {:prod, a, b}), do: has_self?(self, a) or has_self?(self, b)
  defp has_self?(self, {:nu, f}), do: has_self?(self, f)
  defp has_self?(self, {:bisim, s, t}), do: has_self?(self, s) or has_self?(self, t)

  defp has_self?(self, {:matom, e, p, bs}) do
    has_self?(self, e) or has_self?(self, p) or
      Enum.any?(bs, fn {_, b} -> has_self?(self, b) end)
  end

  defp has_self?(self, {:mdata, e, p, bs}) do
    has_self?(self, e) or has_self?(self, p) or
      Enum.any?(bs, fn {_, _, b} -> has_self?(self, b) end)
  end

  defp has_self?(self, {tag, e, p, bs}) when tag in [:mwbool, :mopt] do
    has_self?(self, e) or has_self?(self, p) or
      Enum.any?(bs, fn {_, _, b} -> has_self?(self, b) end)
  end

  defp has_self?(self, {:mnat, e, p, z, s}),
    do: has_self?(self, e) or has_self?(self, p) or has_self?(self, z) or has_self?(self, s)

  defp has_self?(self, {:memp, e, p}), do: has_self?(self, e) or has_self?(self, p)

  defp has_self?(self, {:munit, e, p, u}),
    do: has_self?(self, e) or has_self?(self, p) or has_self?(self, u)

  defp has_self?(self, {:idt, a, x, y}),
    do: has_self?(self, a) or has_self?(self, x) or has_self?(self, y)

  defp has_self?(self, {:rwt, e, p, t}),
    do: has_self?(self, e) or has_self?(self, p) or has_self?(self, t)

  defp has_self?(self, {:pathp, _, a, x, y}),
    do: has_self?(self, a) or has_self?(self, x) or has_self?(self, y)

  defp has_self?(self, {:plam, _, t}), do: has_self?(self, t)
  defp has_self?(self, {:papp, p, r}), do: has_self?(self, p) or has_self?(self, r)

  defp has_self?(self, {:coe, r, s, _, a, e}),
    do: has_self?(self, r) or has_self?(self, s) or has_self?(self, a) or has_self?(self, e)

  defp has_self?(self, {:hcom, r, s, _, a, x, _, u0, _, u1, _, c}) do
    has_self?(self, r) or has_self?(self, s) or has_self?(self, a) or has_self?(self, x) or
      has_self?(self, u0) or has_self?(self, u1) or has_self?(self, c)
  end

  defp has_self?(self, {:trunc, a}), do: has_self?(self, a)
  defp has_self?(self, {:tinc, a}), do: has_self?(self, a)

  defp has_self?(self, {:tsquash, x, y, r}),
    do: has_self?(self, x) or has_self?(self, y) or has_self?(self, r)

  defp has_self?(self, {:trec, a, b, h, f, e}) do
    has_self?(self, a) or has_self?(self, b) or has_self?(self, h) or has_self?(self, f) or
      has_self?(self, e)
  end

  defp has_self?(self, {:quot, a, r}), do: has_self?(self, a) or has_self?(self, r)
  defp has_self?(self, {:qcls, a}), do: has_self?(self, a)

  defp has_self?(self, {:qeq, a, b, rel, r}) do
    has_self?(self, a) or has_self?(self, b) or has_self?(self, rel) or has_self?(self, r)
  end

  defp has_self?(self, {:qsquash, p, q, r}),
    do: has_self?(self, p) or has_self?(self, q) or has_self?(self, r)

  defp has_self?(self, {:qind, a, r, b, h, f, resp, e}) do
    has_self?(self, a) or has_self?(self, r) or has_self?(self, b) or has_self?(self, h) or
      has_self?(self, f) or has_self?(self, resp) or has_self?(self, e)
  end

  defp has_self?(self, {:pdiscr, b, p}), do: has_self?(self, b) or has_self?(self, p)

  defp has_self?(self, {:ann, e, a}), do: has_self?(self, e) or has_self?(self, a)
  defp has_self?(self, {:bcat, a, b}), do: has_self?(self, a) or has_self?(self, b)
  defp has_self?(self, {:blen, a}), do: has_self?(self, a)
  defp has_self?(self, {:beq, a, b}), do: has_self?(self, a) or has_self?(self, b)
  defp has_self?(self, {:xlen, a}), do: has_self?(self, a)
  defp has_self?(self, {:xeq, a, b}), do: has_self?(self, a) or has_self?(self, b)
  defp has_self?(self, {:bget, a, b}), do: has_self?(self, a) or has_self?(self, b)
  defp has_self?(self, {:aget, a, b}), do: has_self?(self, a) or has_self?(self, b)
  defp has_self?(self, {:btil, a, b}), do: has_self?(self, a) or has_self?(self, b)
  defp has_self?(self, {:baft, a, b}), do: has_self?(self, a) or has_self?(self, b)
  defp has_self?(self, {:bunc, a}), do: has_self?(self, a)
  defp has_self?(self, {:sbytes, a}), do: has_self?(self, a)

  defp has_self?(self, {:bsub, a, b, c}),
    do: has_self?(self, a) or has_self?(self, b) or has_self?(self, c)

  defp has_self?(self, {tag, ty, z, f, s}) when tag in [:bfold, :afold],
    do: has_self?(self, ty) or has_self?(self, z) or has_self?(self, f) or has_self?(self, s)

  defp has_self?(self, {:bufty, e}), do: has_self?(self, e)

  defp has_self?(self, {:withbuf, e, n, i, r, f}),
    do:
      has_self?(self, e) or has_self?(self, n) or has_self?(self, i) or has_self?(self, r) or
        has_self?(self, f)

  defp has_self?(self, {:buflen, b}), do: has_self?(self, b)
  defp has_self?(self, {:bufget, b, i}), do: has_self?(self, b) or has_self?(self, i)

  defp has_self?(self, {:bufset, b, i, v}),
    do: has_self?(self, b) or has_self?(self, i) or has_self?(self, v)

  defp has_self?(self, {:bufswap, b, i, v}),
    do: has_self?(self, b) or has_self?(self, i) or has_self?(self, v)

  defp has_self?(_, _), do: false

  # Same shifts as occℕ. A missing constructor is a clause error, not false.
  defp occurs?(x, {:var, y}), do: x == y
  defp occurs?(x, {:pi, _, a, _, b}), do: occurs?(x, a) or occurs?(x + 1, b)
  defp occurs?(x, {:lam, _, a, _, t}), do: occurs?(x, a) or occurs?(x + 1, t)
  defp occurs?(x, {:app, f, a}), do: occurs?(x, f) or occurs?(x, a)
  defp occurs?(x, {:su, t}), do: occurs?(x, t)
  defp occurs?(x, {:prod, a, b}), do: occurs?(x, a) or occurs?(x, b)
  defp occurs?(x, {:pair, a, b}), do: occurs?(x, a) or occurs?(x, b)
  defp occurs?(x, {:letp, e, t}), do: occurs?(x, e) or occurs?(x + 2, t)
  defp occurs?(x, {:nu, f}), do: occurs?(x + 1, f)
  defp occurs?(x, {:bisim, s, t}), do: occurs?(x, s) or occurs?(x, t)

  defp occurs?(x, {:matom, e, p, bs}) do
    occurs?(x, e) or occurs?(x + 1, p) or Enum.any?(bs, fn {_, b} -> occurs?(x, b) end)
  end

  # occℕList stays at i because each Agda branch is a telescope of λs.
  # The stored branch is that body, already shifted by its field binders.
  defp occurs?(x, {:mdata, e, p, bs}) do
    occurs?(x, e) or occurs?(x + 1, p) or
      Enum.any?(bs, fn {_, ar, b} -> occurs?(x + ar, b) end)
  end

  defp occurs?(x, {tag, e, p, bs}) when tag in [:mwbool, :mopt] do
    occurs?(x, e) or occurs?(x + 1, p) or
      Enum.any?(bs, fn {_, ar, b} -> occurs?(x + ar, b) end)
  end

  defp occurs?(x, {:mnat, e, p, z, s}),
    do: occurs?(x, e) or occurs?(x + 1, p) or occurs?(x, z) or occurs?(x + 1, s)

  defp occurs?(x, {:memp, e, p}), do: occurs?(x, e) or occurs?(x + 1, p)

  defp occurs?(x, {:munit, e, p, u}),
    do: occurs?(x, e) or occurs?(x + 1, p) or occurs?(x, u)

  defp occurs?(x, {:unf, s, f}), do: occurs?(x, s) or occurs?(x, f)
  defp occurs?(x, {:ucons, s}), do: occurs?(x, s)
  defp occurs?(x, {:idt, a, b, c}), do: occurs?(x, a) or occurs?(x, b) or occurs?(x, c)
  defp occurs?(x, {:rwt, e, p, t}), do: occurs?(x, e) or occurs?(x + 1, p) or occurs?(x, t)

  defp occurs?(x, {:pathp, _, a, b, c}),
    do: occurs?(x + 1, a) or occurs?(x, b) or occurs?(x, c)

  defp occurs?(x, {:plam, _, t}), do: occurs?(x + 1, t)
  defp occurs?(x, {:papp, p, r}), do: occurs?(x, p) or occurs?(x, r)

  defp occurs?(x, {:coe, r, s, _, a, e}),
    do: occurs?(x, r) or occurs?(x, s) or occurs?(x + 1, a) or occurs?(x, e)

  defp occurs?(x, {:hcom, r, s, _, a, y, _, u0, _, u1, _, c}) do
    occurs?(x, r) or occurs?(x, s) or occurs?(x + 1, a) or occurs?(x, y) or
      occurs?(x + 1, u0) or occurs?(x + 1, u1) or occurs?(x + 1, c)
  end

  defp occurs?(x, {:trunc, a}), do: occurs?(x, a)
  defp occurs?(x, {:tinc, a}), do: occurs?(x, a)
  defp occurs?(x, {:tsquash, a, b, r}), do: occurs?(x, a) or occurs?(x, b) or occurs?(x, r)

  defp occurs?(x, {:trec, a, b, h, f, e}) do
    occurs?(x, a) or occurs?(x, b) or occurs?(x, h) or occurs?(x, f) or occurs?(x, e)
  end

  defp occurs?(x, {:quot, a, r}), do: occurs?(x, a) or occurs?(x, r)
  defp occurs?(x, {:qcls, a}), do: occurs?(x, a)

  defp occurs?(x, {:qeq, a, b, rel, r}),
    do: occurs?(x, a) or occurs?(x, b) or occurs?(x, rel) or occurs?(x, r)

  defp occurs?(x, {:qsquash, p, q, r}),
    do: occurs?(x, p) or occurs?(x, q) or occurs?(x, r)

  defp occurs?(x, {:qind, a, r, b, h, f, resp, e}) do
    occurs?(x, a) or occurs?(x, r) or occurs?(x, b) or occurs?(x, h) or occurs?(x, f) or
      occurs?(x, resp) or occurs?(x, e)
  end

  defp occurs?(x, {:pdiscr, b, p}), do: occurs?(x, b) or occurs?(x, p)

  defp occurs?(x, {:ann, e, a}), do: occurs?(x, e) or occurs?(x, a)
  defp occurs?(x, {:tensor, d, s}), do: occurs?(x, d) or occurs?(x, s)
  defp occurs?(x, {:addi, a, b}), do: occurs?(x, a) or occurs?(x, b)
  defp occurs?(x, {:muli, a, b}), do: occurs?(x, a) or occurs?(x, b)
  defp occurs?(x, {:addt, t, u}), do: occurs?(x, t) or occurs?(x, u)
  defp occurs?(x, {:toi64, t}), do: occurs?(x, t)
  defp occurs?(x, {:packi, a, b}), do: occurs?(x, a) or occurs?(x, b)
  defp occurs?(x, {:word, _, args}), do: Enum.any?(args, &occurs?(x, &1))
  defp occurs?(x, {:f32, _, args}), do: Enum.any?(args, &occurs?(x, &1))
  defp occurs?(x, {:scat, a, b}), do: occurs?(x, a) or occurs?(x, b)
  defp occurs?(x, {:slen, a}), do: occurs?(x, a)
  defp occurs?(x, {:seq, a, b}), do: occurs?(x, a) or occurs?(x, b)
  defp occurs?(x, {:bcat, a, b}), do: occurs?(x, a) or occurs?(x, b)
  defp occurs?(x, {:blen, a}), do: occurs?(x, a)
  defp occurs?(x, {:beq, a, b}), do: occurs?(x, a) or occurs?(x, b)
  defp occurs?(x, {:xlen, a}), do: occurs?(x, a)
  defp occurs?(x, {:xeq, a, b}), do: occurs?(x, a) or occurs?(x, b)
  defp occurs?(x, {:bget, a, b}), do: occurs?(x, a) or occurs?(x, b)
  defp occurs?(x, {:aget, a, b}), do: occurs?(x, a) or occurs?(x, b)
  defp occurs?(x, {:btil, a, b}), do: occurs?(x, a) or occurs?(x, b)
  defp occurs?(x, {:baft, a, b}), do: occurs?(x, a) or occurs?(x, b)
  defp occurs?(x, {:bunc, a}), do: occurs?(x, a)
  defp occurs?(x, {:sbytes, a}), do: occurs?(x, a)
  defp occurs?(x, {:bsub, a, b, c}), do: occurs?(x, a) or occurs?(x, b) or occurs?(x, c)

  defp occurs?(x, {tag, ty, z, f, s}) when tag in [:bfold, :afold],
    do: occurs?(x, ty) or occurs?(x, z) or occurs?(x, f) or occurs?(x, s)

  defp occurs?(x, {:bufty, e}), do: occurs?(x, e)
  defp occurs?(_x, {:buflit, _, _}), do: false

  defp occurs?(x, {:withbuf, e, n, i, r, f}),
    do: occurs?(x, e) or occurs?(x, n) or occurs?(x, i) or occurs?(x, r) or occurs?(x, f)

  defp occurs?(x, {:buflen, b}), do: occurs?(x, b)
  defp occurs?(x, {:bufget, b, i}), do: occurs?(x, b) or occurs?(x, i)
  defp occurs?(x, {:bufset, b, i, v}), do: occurs?(x, b) or occurs?(x, i) or occurs?(x, v)
  defp occurs?(x, {:bufswap, b, i, v}), do: occurs?(x, b) or occurs?(x, i) or occurs?(x, v)

  defp occurs?(_x, :string), do: false
  defp occurs?(_x, {:slit, _}), do: false
  defp occurs?(_x, :bytes), do: false
  defp occurs?(_x, :slice), do: false
  defp occurs?(_x, {:blit, _}), do: false
  defp occurs?(_x, :typ), do: false
  defp occurs?(_x, :nat), do: false
  defp occurs?(_x, :ze), do: false
  defp occurs?(_x, {:nat, n}) when is_integer(n), do: false
  defp occurs?(_x, :unit), do: false
  defp occurs?(_x, :one), do: false
  defp occurs?(_x, :empty), do: false
  defp occurs?(_x, :rfl), do: false
  defp occurs?(_x, :ivl), do: false
  defp occurs?(_x, :i0), do: false
  defp occurs?(_x, :i1), do: false
  defp occurs?(_x, {:def, _}), do: false
  defp occurs?(_x, :i64), do: false
  defp occurs?(_x, :f32ty), do: false
  defp occurs?(_x, :atom), do: false
  defp occurs?(_x, {:atom, _}), do: false
  defp occurs?(_x, {:hole, _}), do: false

  defp spos?(_x, {:var, _}), do: true
  defp spos?(x, {:prod, a, b}), do: spos?(x, a) and spos?(x, b)
  defp spos?(x, {:pi, _, a, _, b}), do: not occurs?(x, a) and spos?(x + 1, b)
  defp spos?(x, {:nu, f}), do: not occurs?(x + 1, f)
  defp spos?(x, {:lam, _, a, _, t}), do: not occurs?(x, a) and spos?(x + 1, t)
  defp spos?(x, {:app, _, _} = t), do: spos_app?(x, t)
  defp spos?(x, t), do: not occurs?(x, t)

  # Y (tail s) is positive: the recursive variable is the head, and it
  # does not occur in the arguments.
  defp spos_app?(x, t) do
    case apps(t) do
      {{:var, y}, args} when y == x -> Enum.all?(args, &(not occurs?(x, &1)))
      _ -> not occurs?(x, t)
    end
  end

  defp strict_pos?(f), do: spos?(0, f)

  defp check_unfold(_k, _book, :spec, _rs, _f), do: :ok

  defp check_unfold(k, book, _m, rs, f) do
    with {:ok, f1} <- whnf(k, book, f), do: go_unfold(f1, block_of(rs))
  end

  # One λ, then a pair. The unfold applies the step to one seed.
  defp go_unfold({:lam, _, _, _, {:pair, _, _} = p}, self), do: go_unfold(p, self)
  defp go_unfold({:lam, _, _, _, _}, _), do: {:error, "unfold body must be a pair"}

  defp go_unfold({:pair, h, t}, self) do
    if has_self?(self, h) or not guarded_tail?(self, t),
      do: {:error, "unguarded recursive call"},
      else: :ok
  end

  defp go_unfold(_, _), do: {:error, "unfold body must be a pair"}

  # The seed binder occurs in the head and the tail mentions the block.
  # On a stream that tail is the next seed, so the next head is the mention.
  # One λ: guardedStep has already rejected a further λ.
  defp stream_reads(block, {:lam, _, _, _, {:pair, h, t}}),
    do: occurs?(0, h) and has_self?(block, t)

  defp stream_reads(_, _), do: false

  # No descent and no block. Infer then decides whether an unfold is a
  # bare stream, without refusing a guarded tail that names the block.
  defp neutral_rec(gamma) do
    n = length(gamma)
    falses = List.duplicate(false, n)

    %{
      self: nil,
      poss: %{},
      order: %{},
      next_arg: nil,
      smaller: falses,
      rec_ok: falses,
      names: [],
      guard: false,
      block: MapSet.new()
    }
  end

  # Infer succeeds only for a bare stream: the tail's type converts with
  # the seed's. A family, a bisimulation, or a term this walk does not
  # type fails infer, and the stream test does not apply. The vectors
  # match the context so a lookup in infer does not read past them.
  defp bare_tail(k, book, block, gamma, mode, s, f) do
    case infer(k, book, neutral_rec(gamma), gamma, mode, {:unf, s, f}) do
      {:error, _} ->
        :ok

      {:ok, _} ->
        with {:ok, f1} <- whnf(k, book, f) do
          if stream_reads(block, f1),
            do: {:error, "unguarded recursive call"},
            else: :ok
        end
    end
  end

  # The tail may mention the block only as a call: a block member applied
  # to arguments that do not mention the block, a pair of such tails, or a
  # nested unfold. A λ step is guarded when its seed, binder type and head
  # do not mention the block and its own tail is guarded. A pair step is
  # guarded when its seed and head do not mention the block and its own
  # tail is guarded. head, tail, uncons, let, match, and rewrite over the
  # block force it instead of continuing it.
  defp guarded_tail?(self, t) do
    not has_self?(self, t) or guarded_call?(self, t)
  end

  defp guarded_call?(self, {:def, _} = d), do: has_self?(self, d)

  defp guarded_call?(self, {:app, f, a}),
    do: not has_self?(self, a) and guarded_call?(self, f)

  defp guarded_call?(self, {:pair, a, b}),
    do: guarded_tail?(self, a) and guarded_tail?(self, b)

  defp guarded_call?(self, {:unf, s, {:lam, _, a, _, {:pair, h, t}}}) do
    not (has_self?(self, s) or has_self?(self, a) or has_self?(self, h)) and
      guarded_tail?(self, t)
  end

  defp guarded_call?(self, {:unf, s, {:pair, h, t}}) do
    not (has_self?(self, s) or has_self?(self, h)) and guarded_tail?(self, t)
  end

  defp guarded_call?(_, _), do: false

  # The seed binder's index after the lambdas `go_unfold` strips.
  # nil: no binder yet (a bare pair does not instantiate the seed).
  # The binder is read when it occurs in the head or the tail. A seed
  # that mentions the block may occur in neither, so a descending call
  # discarded before the step stays accepted. A block-free seed may
  # occur in either component.
  defp seed_flows(nil, {:lam, _, _, _, t}), do: seed_flows(0, t)
  defp seed_flows(i, {:lam, _, _, _, t}) when is_integer(i), do: seed_flows(i + 1, t)
  defp seed_flows(i, {:pair, h, t}) when is_integer(i), do: occurs?(i, h) or occurs?(i, t)
  defp seed_flows(_, _), do: false

  defp seed_guard(k, book, block, seed, step) do
    with {:ok, step1} <- whnf(k, book, step) do
      if seed_flows(nil, step1) and has_self?(block, seed),
        do: {:error, "unguarded recursive call"},
        else: :ok
    end
  end

  # Whole body: check_unfold never receives the seed. Spec skips the walk.
  # Every syntactic unfold is guarded here, and a typed bare stream is
  # refused when its head reads the seed and its tail mentions the block.
  # One traversal covers a pair, an application, a match, a λ, and an
  # unfold inside another unfold. The context is the one the body was
  # typed in, starting from [] on a closed definition.
  defp seed_walk(k, book, block, gamma, mode, {:unf, s, f}) do
    with :ok <- seed_guard(k, book, block, s, f),
         {:ok, f1} <- whnf(k, book, f),
         :ok <- go_unfold(f1, block),
         :ok <- bare_tail(k, book, block, gamma, mode, s, f),
         :ok <- seed_walk(k, book, block, gamma, mode, s),
         do: seed_walk(k, book, block, gamma, mode, f)
  end

  defp seed_walk(k, book, block, gamma, mode, {:app, f, a}),
    do: with_both(k, book, block, gamma, mode, f, a)

  defp seed_walk(k, book, block, gamma, mode, {:su, t}),
    do: seed_walk(k, book, block, gamma, mode, t)

  defp seed_walk(k, book, block, gamma, mode, {:lam, q, a, _, t}) do
    with :ok <- seed_walk(k, book, block, gamma, mode, a),
         do: seed_walk(k, book, block, ext(gamma, q, a), mode, t)
  end

  defp seed_walk(k, book, block, gamma, mode, {:pi, q, a, _, b}) do
    with :ok <- seed_walk(k, book, block, gamma, mode, a),
         do: seed_walk(k, book, block, ext(gamma, q, a), mode, b)
  end

  defp seed_walk(k, book, block, gamma, mode, {:prod, a, b}),
    do: with_both(k, book, block, gamma, mode, a, b)

  defp seed_walk(k, book, block, gamma, mode, {:pair, a, b}),
    do: with_both(k, book, block, gamma, mode, a, b)

  defp seed_walk(k, book, block, gamma, mode, {:letp, e, t}) do
    with :ok <- seed_walk(k, book, block, gamma, mode, e),
         do: seed_walk(k, book, block, let_gamma(k, book, gamma, mode, e), mode, t)
  end

  defp seed_walk(k, book, block, gamma, mode, {:nu, f}),
    do: seed_walk(k, book, block, nu_gamma(gamma, f), mode, f)

  defp seed_walk(k, book, block, gamma, mode, {:bisim, s, t}),
    do: with_both(k, book, block, gamma, mode, s, t)

  defp seed_walk(k, book, block, gamma, mode, {:ann, e, a}),
    do: with_both(k, book, block, gamma, mode, e, a)

  defp seed_walk(k, book, block, gamma, mode, {:idt, a, x, y}),
    do: seed_walk_list(k, book, block, gamma, mode, [a, x, y])

  defp seed_walk(k, book, block, gamma, mode, {:pathp, _, a, x, y}) do
    with :ok <- seed_walk(k, book, block, ext(gamma, :reuse, :ivl), mode, a),
         do: seed_walk_list(k, book, block, gamma, mode, [x, y])
  end

  defp seed_walk(k, book, block, gamma, mode, {:plam, _, t}),
    do: seed_walk(k, book, block, ext(gamma, :reuse, :ivl), mode, t)

  defp seed_walk(k, book, block, gamma, mode, {:papp, p, r}),
    do: with_both(k, book, block, gamma, mode, p, r)

  defp seed_walk(k, book, block, gamma, mode, {:coe, r, s, _, a, e}) do
    with :ok <- seed_walk(k, book, block, ext(gamma, :reuse, :ivl), mode, a),
         do: seed_walk_list(k, book, block, gamma, mode, [r, s, e])
  end

  defp seed_walk(k, book, block, gamma, mode, {:hcom, r, s, _, a, x, _, u0, _, u1, _, c}) do
    gamma_i = ext(gamma, :reuse, :ivl)

    with :ok <- seed_walk_list(k, book, block, gamma, mode, [r, s, x]),
         do: seed_walk_list(k, book, block, gamma_i, mode, [a, u0, u1, c])
  end

  defp seed_walk(k, book, block, gamma, mode, {:trunc, a}),
    do: seed_walk(k, book, block, gamma, mode, a)

  defp seed_walk(k, book, block, gamma, mode, {:tinc, a}),
    do: seed_walk(k, book, block, gamma, mode, a)

  defp seed_walk(k, book, block, gamma, mode, {:tsquash, x, y, r}),
    do: seed_walk_list(k, book, block, gamma, mode, [x, y, r])

  defp seed_walk(k, book, block, gamma, mode, {:trec, a, b, h, f, e}),
    do: seed_walk_list(k, book, block, gamma, mode, [a, b, h, f, e])

  defp seed_walk(k, book, block, gamma, mode, {:quot, a, r}),
    do: with_both(k, book, block, gamma, mode, a, r)

  defp seed_walk(k, book, block, gamma, mode, {:qcls, a}),
    do: seed_walk(k, book, block, gamma, mode, a)

  defp seed_walk(k, book, block, gamma, mode, {:qeq, a, b, rel, r}),
    do: seed_walk_list(k, book, block, gamma, mode, [a, b, rel, r])

  defp seed_walk(k, book, block, gamma, mode, {:qsquash, p, q, r}),
    do: seed_walk_list(k, book, block, gamma, mode, [p, q, r])

  defp seed_walk(k, book, block, gamma, mode, {:qind, a, r, b, h, f, resp, e}),
    do: seed_walk_list(k, book, block, gamma, mode, [a, r, b, h, f, resp, e])

  defp seed_walk(k, book, block, gamma, mode, {:pdiscr, b, p}),
    do: with_both(k, book, block, gamma, mode, b, p)

  defp seed_walk(k, book, block, gamma, mode, {:rwt, e, p, t}) do
    with :ok <- seed_walk(k, book, block, gamma, mode, e),
         :ok <- seed_walk(k, book, block, rwt_gamma(k, book, gamma, mode, e), mode, p),
         do: seed_walk(k, book, block, gamma, mode, t)
  end

  defp seed_walk(k, book, block, gamma, mode, {:ucons, s}),
    do: seed_walk(k, book, block, gamma, mode, s)

  defp seed_walk(k, book, block, gamma, mode, {:tensor, d, s}),
    do: with_both(k, book, block, gamma, mode, d, s)

  defp seed_walk(k, book, block, gamma, mode, {:addi, x, y}),
    do: with_both(k, book, block, gamma, mode, x, y)

  defp seed_walk(k, book, block, gamma, mode, {:muli, x, y}),
    do: with_both(k, book, block, gamma, mode, x, y)

  defp seed_walk(k, book, block, gamma, mode, {:addt, t, u}),
    do: with_both(k, book, block, gamma, mode, t, u)

  defp seed_walk(k, book, block, gamma, mode, {:toi64, t}),
    do: seed_walk(k, book, block, gamma, mode, t)

  defp seed_walk(k, book, block, gamma, mode, {:word, _, args}),
    do: seed_walk_list(k, book, block, gamma, mode, args)

  defp seed_walk(k, book, block, gamma, mode, {:f32, _, args}),
    do: seed_walk_list(k, book, block, gamma, mode, args)

  defp seed_walk(k, book, block, gamma, mode, {:scat, a, b}),
    do: with_both(k, book, block, gamma, mode, a, b)

  defp seed_walk(k, book, block, gamma, mode, {:slen, a}),
    do: seed_walk(k, book, block, gamma, mode, a)

  defp seed_walk(k, book, block, gamma, mode, {:seq, a, b}),
    do: with_both(k, book, block, gamma, mode, a, b)

  defp seed_walk(k, book, block, gamma, mode, {:bcat, a, b}),
    do: with_both(k, book, block, gamma, mode, a, b)

  defp seed_walk(k, book, block, gamma, mode, {:blen, a}),
    do: seed_walk(k, book, block, gamma, mode, a)

  defp seed_walk(k, book, block, gamma, mode, {:beq, a, b}),
    do: with_both(k, book, block, gamma, mode, a, b)

  defp seed_walk(k, book, block, gamma, mode, {:xlen, a}),
    do: seed_walk(k, book, block, gamma, mode, a)

  defp seed_walk(k, book, block, gamma, mode, {:xeq, a, b}),
    do: with_both(k, book, block, gamma, mode, a, b)

  defp seed_walk(k, book, block, gamma, mode, {:bget, a, b}),
    do: with_both(k, book, block, gamma, mode, a, b)

  defp seed_walk(k, book, block, gamma, mode, {:aget, a, b}),
    do: with_both(k, book, block, gamma, mode, a, b)

  defp seed_walk(k, book, block, gamma, mode, {:btil, a, b}),
    do: with_both(k, book, block, gamma, mode, a, b)

  defp seed_walk(k, book, block, gamma, mode, {:baft, a, b}),
    do: with_both(k, book, block, gamma, mode, a, b)

  defp seed_walk(k, book, block, gamma, mode, {:bunc, a}),
    do: seed_walk(k, book, block, gamma, mode, a)

  defp seed_walk(k, book, block, gamma, mode, {:sbytes, a}),
    do: seed_walk(k, book, block, gamma, mode, a)

  defp seed_walk(k, book, block, gamma, mode, {:bsub, a, b, c}),
    do: seed_walk_list(k, book, block, gamma, mode, [a, b, c])

  defp seed_walk(k, book, block, gamma, mode, {tag, ty, z, f, s}) when tag in [:bfold, :afold],
    do: seed_walk_list(k, book, block, gamma, mode, [ty, z, f, s])

  defp seed_walk(k, book, block, gamma, mode, {:bufty, e}),
    do: seed_walk(k, book, block, gamma, mode, e)

  defp seed_walk(k, book, block, gamma, mode, {:withbuf, e, n, i, r, f}),
    do: seed_walk_list(k, book, block, gamma, mode, [e, n, i, r, f])

  defp seed_walk(k, book, block, gamma, mode, {:buflen, b}),
    do: seed_walk(k, book, block, gamma, mode, b)

  defp seed_walk(k, book, block, gamma, mode, {:bufget, b, i}),
    do: with_both(k, book, block, gamma, mode, b, i)

  defp seed_walk(k, book, block, gamma, mode, {:bufset, b, i, v}),
    do: seed_walk_list(k, book, block, gamma, mode, [b, i, v])

  defp seed_walk(k, book, block, gamma, mode, {:bufswap, b, i, v}),
    do: seed_walk_list(k, book, block, gamma, mode, [b, i, v])

  defp seed_walk(k, book, block, gamma, mode, {:packi, x, y}),
    do: with_both(k, book, block, gamma, mode, x, y)

  defp seed_walk(k, book, block, gamma, mode, {:matom, e, p, bs}) do
    with :ok <- seed_walk(k, book, block, gamma, mode, e),
         :ok <- seed_walk(k, book, block, ext(gamma, :affine, :atom), mode, p),
         do: seed_walk_list(k, book, block, gamma, mode, Enum.map(bs, fn {_, b} -> b end))
  end

  defp seed_walk(k, book, block, gamma, mode, {:mdata, e, p, bs}) do
    with :ok <- seed_walk(k, book, block, gamma, mode, e),
         :ok <- seed_walk(k, book, block, mdata_gamma(k, book, gamma, mode, e), mode, p),
         do: seed_data_arms(k, book, block, gamma, mode, e, bs)
  end

  defp seed_walk(k, book, block, gamma, mode, {:mwbool, e, p, bs}) do
    with :ok <- seed_walk(k, book, block, gamma, mode, e),
         :ok <- seed_walk(k, book, block, ext(gamma, :affine, Word.bool_ty()), mode, p) do
      seed_word_arms(k, book, block, gamma, mode, e, bs, :typ)
    end
  end

  defp seed_walk(k, book, block, gamma, mode, {:mopt, e, p, bs}) do
    oty = opt_scrut_ty(k, book, gamma, mode, e)

    with :ok <- seed_walk(k, book, block, gamma, mode, e),
         :ok <- seed_walk(k, book, block, ext(gamma, :affine, oty), mode, p) do
      seed_word_arms(k, book, block, gamma, mode, e, bs, opt_pay_of(oty))
    end
  end

  defp seed_walk(k, book, block, gamma, mode, {:mnat, e, p, z, s}) do
    with :ok <- seed_walk(k, book, block, gamma, mode, e),
         :ok <- seed_walk(k, book, block, ext(gamma, :affine, :nat), mode, p),
         :ok <- seed_walk(k, book, block, gamma, mode, z),
         do: seed_walk(k, book, block, ext(gamma, pred_qty(gamma, e), :nat), mode, s)
  end

  defp seed_walk(k, book, block, gamma, mode, {:memp, e, p}) do
    with :ok <- seed_walk(k, book, block, gamma, mode, e),
         do: seed_walk(k, book, block, ext(gamma, :affine, :empty), mode, p)
  end

  defp seed_walk(k, book, block, gamma, mode, {:munit, e, p, u}) do
    with :ok <- seed_walk(k, book, block, gamma, mode, e),
         :ok <- seed_walk(k, book, block, ext(gamma, :affine, :unit), mode, p),
         do: seed_walk(k, book, block, gamma, mode, u)
  end

  defp seed_walk(_k, _book, _block, _gamma, _mode, _), do: :ok

  defp seed_data_arms(k, book, block, gamma, mode, scrut, bs) do
    rs = neutral_rec(gamma)

    {d_opt, params} =
      with {:ok, {et, _}} <- infer(k, book, rs, gamma, mode, scrut),
           {:ok, {d, _dname, ps, _idxs}} <- view_data(k, book, et, names_of(rs, gamma)) do
        {d, ps}
      else
        _ -> {nil, []}
      end

    Enum.reduce_while(bs, :ok, fn {cname, ar, body}, :ok ->
      gamma1 =
        with d when not is_nil(d) <- d_opt,
             c when not is_nil(c) <- Enum.find(d.ctors, &(&1.name == cname)),
             {:ok, rest} <- inst_params(k, book, c.type, params),
             true <- pi_count(rest) == ar do
          tel_gamma(gamma, rest)
        else
          _ -> ext_dummy(gamma, ar)
        end

      case seed_walk(k, book, block, gamma1, mode, body) do
        :ok -> {:cont, :ok}
        err -> {:halt, err}
      end
    end)
  end

  defp seed_word_arms(k, book, block, gamma, mode, scrut, bs, pay) do
    Enum.reduce_while(bs, :ok, fn
      {"wsome", 1, body}, :ok ->
        gamma1 = ext(gamma, pred_qty(gamma, scrut), pay)

        case seed_walk(k, book, block, gamma1, mode, body) do
          :ok -> {:cont, :ok}
          err -> {:halt, err}
        end

      {_n, 0, body}, :ok ->
        case seed_walk(k, book, block, gamma, mode, body) do
          :ok -> {:cont, :ok}
          err -> {:halt, err}
        end

      _, _ ->
        {:halt, :ok}
    end)
  end

  defp opt_scrut_ty(k, book, gamma, mode, e) do
    rs = neutral_rec(gamma)

    case infer(k, book, rs, gamma, mode, e) do
      {:ok, {ety, _}} ->
        case whnf(k, book, ety) do
          {:ok, t} -> t
          _ -> {:word, :opt, [:typ]}
        end

      _ ->
        {:word, :opt, [:typ]}
    end
  end

  defp opt_pay_of({:word, {:optk, kd}, []}), do: Word.word_ty(kd)
  defp opt_pay_of({:word, :opt, [a]}), do: a
  defp opt_pay_of(_), do: :typ

  # The two components, when the scrutinee infers as a product. A failure
  # here is not a productivity verdict: the binder types fall back to Type,
  # and an unfold that needed them is not reported as a bare stream.
  defp let_gamma(k, book, gamma, mode, e) do
    rs = neutral_rec(gamma)

    case infer(k, book, rs, gamma, mode, e) do
      {:ok, {ety, _}} ->
        case view_prod(k, book, ety, names_of(rs, gamma)) do
          {:ok, {a, b}} -> ext(ext(gamma, :affine, a), :affine, Subst.wk(b))
          _ -> ext(ext(gamma, :affine, :typ), :affine, Subst.wk(:typ))
        end

      _ ->
        ext(ext(gamma, :affine, :typ), :affine, Subst.wk(:typ))
    end
  end

  defp nu_gamma(gamma, f) do
    case nu_kind(f) do
      {:ok, kind} -> ext(gamma, :affine, kind)
      _ -> ext(gamma, :affine, :typ)
    end
  end

  defp rwt_gamma(k, book, gamma, mode, eq) do
    rs = neutral_rec(gamma)
    rmode = if mode == :spec, do: :spec, else: :evidence

    case infer(k, book, rs, gamma, rmode, eq) do
      {:ok, {et, _}} ->
        case view_id(k, book, et, names_of(rs, gamma)) do
          {:ok, {a, _, _}} -> ext(gamma, :affine, a)
          _ -> ext(gamma, :affine, :typ)
        end

      _ ->
        ext(gamma, :affine, :typ)
    end
  end

  # checkMotive's first binder: the scrutinee's type, or the first index.
  defp mdata_gamma(k, book, gamma, mode, e) do
    rs = neutral_rec(gamma)

    case infer(k, book, rs, gamma, mode, e) do
      {:ok, {et, _}} ->
        case view_data(k, book, et, names_of(rs, gamma)) do
          {:ok, {d, dname, params, _idxs}} ->
            case Map.get(d, :indices, []) do
              [] -> ext(gamma, :affine, Subst.apps_from({:def, dname}, params))
              [{q, _x, t} | _] -> ext(gamma, q, t)
            end

          _ ->
            ext(gamma, :affine, :typ)
        end

      _ ->
        ext(gamma, :affine, :typ)
    end
  end

  defp with_both(k, book, block, gamma, mode, a, b) do
    with :ok <- seed_walk(k, book, block, gamma, mode, a),
         do: seed_walk(k, book, block, gamma, mode, b)
  end

  defp seed_walk_list(_k, _book, _block, _gamma, _mode, []), do: :ok

  defp seed_walk_list(k, book, block, gamma, mode, [t | ts]) do
    with :ok <- seed_walk(k, book, block, gamma, mode, t),
         do: seed_walk_list(k, book, block, gamma, mode, ts)
  end

  # Agda's membersRun. spec is not walked, so a run or evidence component
  # that contains one is refused before the seed walk.
  defp members_run(book, block) do
    Enum.reduce_while(block, :ok, fn name, :ok ->
      case lookup_def(book, name) do
        {:ok, %{mode: :spec}} ->
          {:halt, {:error, "spec definition in a productive component"}}

        _ ->
          {:cont, :ok}
      end
    end)
  end

  # Agda's checkNu: on run/evidence, a definition whose type reduces to a
  # ν (bare, a family applied to any number of indices, or ~) is an
  # unfold whose step passes the same tail guard, or it does not mention
  # its own block. A call into the block is productive only as a guarded tail.
  # The seed walk runs first, under this same productivity tag, and it is
  # the only place the bare-stream tail test runs.
  defp check_nu(_k, _book, _block, :spec, _ty, _body), do: :ok
  defp check_nu(0, _book, _block, _mode, _ty, _body), do: {:error, @out_of_fuel}

  defp check_nu(k, book, block, mode, ty, body) do
    with :ok <- members_run(book, block),
         :ok <- seed_walk(k, book, block, [], mode, body) do
      check_nu_body(k, book, block, ty, body)
    end
  end

  defp check_nu_body(0, _book, _block, _ty, _body), do: {:error, @out_of_fuel}

  defp check_nu_body(k, book, block, ty, body) do
    with {:ok, ty1} <- whnf(k, book, ty) do
      case {ty1, body} do
        {{:pi, _, _, _, b}, {:lam, _, _, _, t}} ->
          check_nu_body(k - 1, book, block, b, t)

        {_ty1, {:unf, _, f}} ->
          with {:ok, f1} <- whnf(k, book, f), do: go_unfold(f1, block)

        _ ->
          if nu_type?(ty1) and has_self?(block, body),
            do: {:error, "ν value calls its own block outside an unfold"},
            else: :ok
      end
    end
  end

  defp nu_type?({:bisim, _, _}), do: true
  defp nu_type?(t), do: match?({{:nu, _}, _}, apps(t))

  # -- infer / check ---------------------------------------------------------

  # ⇒-def, without the self-application test (infer asks it). Also data
  # formers and bare constructors, which share the name space.
  defp infer_def(k, book, gamma, m, name) do
    n = nctx(gamma)

    case lookup_def(book, name) do
      {:ok, d} ->
        cond do
          not allowed_def?(d.mode, m) ->
            {:error, "no promotion: #{d.mode} definition #{name} in #{m} mode"}

          m == :run ->
            case run_ty(k, book, d.type) do
              {:ok, true} -> {:ok, {d.type, u0s(n)}}
              {:ok, false} -> {:error, "no promotion: definition #{name} has a spec type"}
              err -> err
            end

          true ->
            {:ok, {d.type, u0s(n)}}
        end

      {:skip, msg} ->
        {:error, msg}

      {:error, _} ->
        case lookup_data(book, name) do
          {:ok, d} when m == :spec ->
            {:ok, {dty_type(d.params, Map.get(d, :indices, [])), u0s(n)}}

          {:ok, _} ->
            {:error, "no promotion: a data former is an erased term"}

          {:error, _} ->
            case lookup_ctor(book, name) do
              {:ok, {d, dname, _i, c}} ->
                # ⇒-ctor: no parameters, no indices, and the closed
                # constructor type converts to the data type. A field
                # leaves a Π, which does not convert, and the message
                # stays the one ⇐-ctor's callers already remap.
                if Map.get(d, :params, []) == [] and Map.get(d, :indices, []) == [] do
                  case conv(k, book, [], c.type, {:def, dname}) do
                    :ok -> {:ok, {{:def, dname}, u0s(n)}}
                    _ -> {:error, "constructor requires an expected data type"}
                  end
                else
                  {:error, "constructor requires an expected data type"}
                end

              err ->
                err
            end
        end
    end
  end

  # head?: the term is the head of an application spine. Only the app and
  # def cases read it (descent); every other case passes on through
  # infer/6 and check, which is not a head (Agda: infer′'s Bool).
  defp infer(k, book, rs, gamma, mode, t), do: infer(k, book, rs, gamma, mode, t, false)

  defp infer(k, book, rs, gamma, mode, t, head?) do
    n = nctx(gamma)

    case {mode, t} do
      {_, {:hole, loc}} ->
        {:error, Print.hole_message(loc, gamma, names_of(rs, gamma), nil)}

      # ⇒-var-run / ⇒-var-evid / ⇒-var-spec
      {:run, {:var, x}} ->
        infer_var_tax(k, book, gamma, n, x, :run)

      {:evidence, {:var, x}} ->
        infer_var_tax(k, book, gamma, n, x, :evidence)

      {:spec, {:var, x}} ->
        case bound(gamma, x) do
          {:error, _} = err -> err
          {:ok, {_, ty}} -> {:ok, {ty, u0s(n)}}
        end

      # ⇒-ze
      {_, :ze} ->
        {:ok, {:nat, u0s(n)}}

      # A closed numeral has the same type as zero. It is not a successor spine.
      {_, {:nat, m}} when is_integer(m) and m >= 0 ->
        {:ok, {:nat, u0s(n)}}

      # ⇒-su
      {m, {:su, t1}} ->
        with {:ok, u} <- check(k, book, rs, gamma, m, t1, :nat),
             do: {:ok, {:nat, u}}

      # ⇒-tt
      {_, :one} ->
        {:ok, {:unit, u0s(n)}}

      {m, :nat} when m in [:run, :evidence] ->
        {:error, "no promotion: Nat is an erased term"}

      {m, :unit} when m in [:run, :evidence] ->
        {:error, "no promotion: Unit is an erased term"}

      {m, :empty} when m in [:run, :evidence] ->
        {:error, "no promotion: Empty is an erased term"}

      {m, :typ} when m in [:run, :evidence] ->
        {:error, "no promotion: Type is an erased term"}

      # ⇒-nat / ⇒-unit / ⇒-empty  (spec only)
      {:spec, :nat} ->
        {:ok, {:typ, u0s(n)}}

      {:spec, :unit} ->
        {:ok, {:typ, u0s(n)}}

      {:spec, :empty} ->
        {:ok, {:typ, u0s(n)}}

      # Atom is a type. A literal is a value of that type.
      {m, :atom} when m in [:run, :evidence] ->
        {:error, "no promotion: Atom is an erased term"}

      {:spec, :atom} ->
        {:ok, {:typ, u0s(n)}}

      {_, {:atom, _name}} ->
        {:ok, {:atom, u0s(n)}}

      # String is a type of Unicode scalars. A literal is a value of it.
      {m, :string} when m in [:run, :evidence] ->
        {:error, "no promotion: String is an erased term"}

      {:spec, :string} ->
        {:ok, {:typ, u0s(n)}}

      {_, {:slit, _bin}} ->
        {:ok, {:string, u0s(n)}}

      {m, {:scat, a, b}} ->
        with {:ok, au} <- check(k, book, rs, gamma, m, a, :string),
             {:ok, bu} <- check(k, book, rs, gamma, m, b, :string),
             {:ok, uses} <- combine(m, au, bu) do
          {:ok, {:string, uses}}
        end

      {m, {:slen, a}} ->
        with {:ok, au} <- check(k, book, rs, gamma, m, a, :string),
             do: {:ok, {:nat, au}}

      {m, {:seq, a, b}} ->
        with {:ok, au} <- check(k, book, rs, gamma, m, a, :string),
             {:ok, bu} <- check(k, book, rs, gamma, m, b, :string),
             {:ok, uses} <- combine(m, au, bu) do
          {:ok, {{:word, :bool, []}, uses}}
        end

      # Bytes is a type of raw octets. Slice is a view of one. A literal
      # is a Bytes. A Bytes checks as a Slice in infer_conv.
      {m, :bytes} when m in [:run, :evidence] ->
        {:error, "no promotion: Bytes is an erased term"}

      {:spec, :bytes} ->
        {:ok, {:typ, u0s(n)}}

      {m, :slice} when m in [:run, :evidence] ->
        {:error, "no promotion: Slice is an erased term"}

      {:spec, :slice} ->
        {:ok, {:typ, u0s(n)}}

      {_, {:blit, _bin}} ->
        {:ok, {:bytes, u0s(n)}}

      {m, {:bcat, a, b}} ->
        with {:ok, au} <- check(k, book, rs, gamma, m, a, :bytes),
             {:ok, bu} <- check(k, book, rs, gamma, m, b, :bytes),
             {:ok, uses} <- combine(m, au, bu) do
          {:ok, {:bytes, uses}}
        end

      {m, {:blen, a}} ->
        with {:ok, au} <- check(k, book, rs, gamma, m, a, :bytes),
             do: {:ok, {len_ty(), au}}

      {m, {:xlen, a}} ->
        with {:ok, au} <- check(k, book, rs, gamma, m, a, :slice),
             do: {:ok, {len_ty(), au}}

      {m, {:beq, a, b}} ->
        with {:ok, au} <- check(k, book, rs, gamma, m, a, :bytes),
             {:ok, bu} <- check(k, book, rs, gamma, m, b, :bytes),
             {:ok, uses} <- combine(m, au, bu) do
          {:ok, {bool_ty(), uses}}
        end

      {m, {:xeq, a, b}} ->
        with {:ok, au} <- check(k, book, rs, gamma, m, a, :slice),
             {:ok, bu} <- check(k, book, rs, gamma, m, b, :slice),
             {:ok, uses} <- combine(m, au, bu) do
          {:ok, {bool_ty(), uses}}
        end

      {m, {:aget, a, i}} ->
        with {:ok, au} <- check(k, book, rs, gamma, m, a, :bytes),
             {:ok, iu} <- check(k, book, rs, gamma, m, i, len_ty()),
             {:ok, uses} <- combine(m, au, iu) do
          {:ok, {byte_opt_ty(), uses}}
        end

      {m, {:bget, a, i}} ->
        with {:ok, au} <- check(k, book, rs, gamma, m, a, :slice),
             {:ok, iu} <- check(k, book, rs, gamma, m, i, len_ty()),
             {:ok, uses} <- combine(m, au, iu) do
          {:ok, {byte_opt_ty(), uses}}
        end

      {m, {:bsub, s, off, len}} ->
        with {:ok, su} <- check(k, book, rs, gamma, m, s, :slice),
             {:ok, ou} <- check(k, book, rs, gamma, m, off, len_ty()),
             {:ok, lu} <- check(k, book, rs, gamma, m, len, len_ty()),
             {:ok, uses} <- combine(m, su, ou),
             {:ok, uses} <- combine(m, uses, lu) do
          {:ok, {:slice, uses}}
        end

      {m, {:bunc, s}} ->
        with {:ok, su} <- check(k, book, rs, gamma, m, s, :slice) do
          {:ok, {maybe_byte_slice(), su}}
        end

      {m, {:sbytes, s}} ->
        with {:ok, su} <- check(k, book, rs, gamma, m, s, :string) do
          {:ok, {:bytes, su}}
        end

      {m, {:btil, s, b}} ->
        with {:ok, su} <- check(k, book, rs, gamma, m, s, :slice),
             {:ok, bu} <- check(k, book, rs, gamma, m, b, byte_ty()),
             {:ok, uses} <- combine(m, su, bu) do
          {:ok, {:slice, uses}}
        end

      {m, {:baft, s, b}} ->
        with {:ok, su} <- check(k, book, rs, gamma, m, s, :slice),
             {:ok, bu} <- check(k, book, rs, gamma, m, b, byte_ty()),
             {:ok, uses} <- combine(m, su, bu) do
          {:ok, {:slice, uses}}
        end

      {m, {tag, ty, z, f, s}} when tag in [:bfold, :afold] ->
        held = if tag == :afold, do: :bytes, else: :slice

        with :ok <- check_ty(k, book, rs, gamma, ty),
             {:ok, zu} <- check(k, book, rs, gamma, m, z, ty),
             {:ok, fu} <- check(k, book, rs, gamma, m, f, fold_fun(ty)),
             :ok <- check_step_captures(k, book, gamma, m, fu),
             {:ok, su} <- check(k, book, rs, gamma, m, s, held),
             {:ok, uses} <- combine(m, zu, fu),
             {:ok, uses} <- combine(m, uses, su) do
          {:ok, {ty, uses}}
        end

      {m, {:bufty, _}} when m in [:run, :evidence] ->
        {:error, "no promotion: Buf is an erased term"}

      {:spec, {:bufty, e}} ->
        with :ok <- check_ty(k, book, rs, gamma, e),
             {:ok, _ek} <- buf_elem_kind(k, book, e) do
          {:ok, {:typ, u0s(n)}}
        end

      {m, {:withbuf, e, len, init, r, f}} ->
        with :ok <- check_ty(k, book, rs, gamma, e),
             {:ok, ek} <- buf_elem_kind(k, book, e),
             ety = Word.word_ty(ek),
             {:ok, lu} <- check(k, book, rs, gamma, m, len, len_ty()),
             {:ok, iu} <- check(k, book, rs, gamma, m, init, ety),
             :ok <- check_ty(k, book, rs, gamma, r),
             :ok <- guard_withbuf_result(k, book, r),
             {:ok, fq} <- withbuf_fun_qty(k, book, rs, gamma, m, f),
             {:ok, fu} <-
               check(k, book, rs, gamma, m, f, {:pi, fq, {:bufty, ety}, "_", Subst.wk(r)}),
             {:ok, uses} <- combine(m, lu, iu),
             {:ok, uses} <- combine(m, uses, fu) do
          {:ok, {r, uses}}
        end

      {m, {:buflen, b}} ->
        with {:ok, {tb, bu}} <- infer(k, book, rs, gamma, m, b),
             {:ok, _ek, ety} <- view_buf(k, book, tb, "bufLen") do
          {:ok, {{:prod, len_ty(), {:bufty, ety}}, bu}}
        end

      {m, {:bufget, b, i}} ->
        with {:ok, {tb, bu}} <- infer(k, book, rs, gamma, m, b),
             {:ok, _ek, ety} <- view_buf(k, book, tb, "bufGet"),
             {:ok, iu} <- check(k, book, rs, gamma, m, i, len_ty()),
             {:ok, uses} <- combine(m, bu, iu) do
          {:ok, {{:prod, {:word, :opt, [ety]}, {:bufty, ety}}, uses}}
        end

      {m, {:bufset, b, i, v}} ->
        with {:ok, {tb, bu}} <- infer(k, book, rs, gamma, m, b),
             {:ok, _ek, ety} <- view_buf(k, book, tb, "bufSet"),
             {:ok, iu} <- check(k, book, rs, gamma, m, i, len_ty()),
             {:ok, vu} <- check(k, book, rs, gamma, m, v, ety),
             {:ok, uses} <- combine(m, bu, iu),
             {:ok, uses} <- combine(m, uses, vu) do
          {:ok, {{:bufty, ety}, uses}}
        end

      {m, {:bufswap, b, i, v}} ->
        with {:ok, {tb, bu}} <- infer(k, book, rs, gamma, m, b),
             {:ok, _ek, ety} <- view_buf(k, book, tb, "bufSwap"),
             {:ok, iu} <- check(k, book, rs, gamma, m, i, len_ty()),
             {:ok, vu} <- check(k, book, rs, gamma, m, v, ety),
             {:ok, uses} <- combine(m, bu, iu),
             {:ok, uses} <- combine(m, uses, vu) do
          {:ok, {{:prod, {:word, :opt, [ety]}, {:bufty, ety}}, uses}}
        end

      {m, {:matom, e, p, bs}} ->
        with {:ok, eu} <- check(k, book, rs, gamma, m, e, :atom),
             :ok <-
               check_ty(
                 k,
                 book,
                 push_name(ext_rec(rs, false, false), "a"),
                 ext(gamma, :affine, :atom),
                 p
               ),
             {:ok, bu} <- check_atom_arms(k, book, rs, gamma, m, p, bs),
             {:ok, uses} <- combine(m, eu, bu) do
          {:ok, {Subst.inst(p, e), uses}}
        end

      # ⇒-mData
      {m, {:mdata, e, p, bs}} ->
        with {:ok, {et, eu}} <- infer(k, book, rs, gamma, m, e),
             {:ok, {d, dname, params, idxs}} <- view_data(k, book, et, names_of(rs, gamma)),
             :ok <- match_arity(bs, d.ctors),
             :ok <- check_motive(k, book, rs, gamma, d, dname, params, p),
             mot_fun = first_mot_lam(d, dname, params, p),
             {:ok, bu} <-
               check_branches(
                 k,
                 book,
                 rs,
                 gamma,
                 m,
                 dname,
                 scrut_ok(rs, e),
                 params,
                 idxs,
                 mot_fun,
                 d.ctors,
                 bs
               ),
             {:ok, uses} <- combine(m, eu, bu) do
          {:ok, {Subst.apps_from(mot_fun, idxs ++ [e]), uses}}
        end

      {:spec, :typ} ->
        {:error, "Type has no type (no Type : Type)"}

      # ⇒-pi
      {m, {:pi, _, _, _, _}} when m in [:run, :evidence] ->
        {:error, "no promotion: Π is an erased term"}

      # The codomain must be small (: Type). With check_ty instead,
      # Π (x : A) → Type : Type and Type is a retract of a small type.
      {:spec, {:pi, q, a, x, b}} ->
        with :ok <- check_ty(k, book, rs, gamma, a),
             {:ok, _} <-
               check(
                 k,
                 book,
                 push_name(ext_rec(rs, false, false), x),
                 ext(gamma, q, a),
                 :spec,
                 b,
                 :typ
               ),
             do: {:ok, {:typ, u0s(n)}}

      # ⇒-lam
      {m, {:lam, q, a, x, t1}} ->
        with :ok <- check_ty(k, book, rs, gamma, a),
             :ok <-
               if(Grade.kernel_qty(q) == :reuse,
                 do: guard_copy(k, book, a),
                 else: :ok
               ),
             {:ok, {b, [u0 | us]}} <-
               infer(k, book, push_name(ext_rec(rs, false, false), x), ext(gamma, q, a), m, t1),
             :ok <- not_ivl(k, book, b),
             :ok <- check_bound(m, q, u0) do
          {:ok, {{:pi, q, a, x, b}, us}}
        end

      # ⇒-app-aff / ⇒-app-era / ⇒-app-reuse: the head as a head; the
      # descent check is the outermost app's, on the maximal spine
      {m, {:app, f, a} = app_node} ->
        with {:ok, {ft, fu}} <- infer(k, book, rs, gamma, m, f, true),
             {:ok, {q, a_ty, x_name, b}} <- view_pi_named(k, book, ft, names_of(rs, gamma)),
             {:ok, uses} <-
               infer_arg_named(k, book, rs, gamma, m, q, a_ty, x_name, fu, a, f, app_node),
             :ok <- check_rec(m, head?, rs, app_node) do
          {:ok, {Subst.inst(b, a), uses}}
        end

      {m, {:idt, _, _, _}} when m in [:run, :evidence] ->
        {:error, "no promotion: identity type is an erased term"}

      # ⇒-idt
      {:spec, {:idt, a, x, y}} ->
        with :ok <- check_ty(k, book, rs, gamma, a),
             :ok <- float_id_ok(k, book, a),
             {:ok, _} <- check(k, book, rs, gamma, :spec, x, a),
             {:ok, _} <- check(k, book, rs, gamma, :spec, y, a),
             do: {:ok, {:typ, u0s(n)}}

      {_, :rfl} ->
        {:error, "refl requires an expected identity type"}

      # I is the interval sort, not a type, and erased outside spec.
      {m, :ivl} when m in [:run, :evidence] ->
        {:error, "no promotion: I is an erased term"}

      {:spec, :ivl} ->
        {:error, "I is the interval, not a type"}

      # ⇒-i0 / ⇒-i1; not in run
      {:run, :i0} ->
        {:error, "no promotion: i0 in run mode"}

      {_m, :i0} ->
        {:ok, {:ivl, u0s(n)}}

      {:run, :i1} ->
        {:error, "no promotion: i1 in run mode"}

      {_m, :i1} ->
        {:ok, {:ivl, u0s(n)}}

      # ⇒-pathP; the fiber must be small, because papp projects into it.
      {m, {:pathp, _, _, _, _}} when m in [:run, :evidence] ->
        {:error, "no promotion: path type is an erased term"}

      {:spec, {:pathp, x, a, a0, a1}} ->
        with {:ok, _} <-
               check(
                 k,
                 book,
                 push_name(ext_rec(rs, false, false), x),
                 ext(gamma, :reuse, :ivl),
                 :spec,
                 a,
                 :typ
               ),
             :ok <- float_id_ok(k, book, a),
             {:ok, _} <- check(k, book, rs, gamma, :spec, a0, Subst.inst(a, :i0)),
             {:ok, _} <- check(k, book, rs, gamma, :spec, a1, Subst.inst(a, :i1)),
             do: {:ok, {:typ, u0s(n)}}

      # plam must be checked (⇐-plam)
      {_, {:plam, _, _}} ->
        {:error, "path abstraction requires an expected path type"}

      # ⇒-papp; not in run
      {:run, {:papp, _, _}} ->
        {:error, "no promotion: path application in run mode"}

      {m, {:papp, p, r}} ->
        with {:ok, {pt, pu}} <- infer(k, book, rs, gamma, m, p),
             {:ok, {a, _a0, _a1}} <- view_path(k, book, pt, names_of(rs, gamma)),
             {:ok, ru} <- check(k, book, rs, gamma, m, r, :ivl),
             {:ok, uses} <- combine(m, pu, ru) do
          {:ok, {Subst.inst(a, r), uses}}
        end

      # ⇒-coe; not in run
      {:run, {:coe, _, _, _, _, _}} ->
        {:error, "no promotion: coe in run mode"}

      {m, {:coe, r, s, i, a, e}} ->
        gamma_i = ext(gamma, :reuse, :ivl)
        rs_i = push_name(ext_rec(rs, false, false), i)

        with {:ok, ru} <- check(k, book, rs, gamma, m, r, :ivl),
             {:ok, su} <- check(k, book, rs, gamma, m, s, :ivl),
             {:ok, _} <- check(k, book, rs_i, gamma_i, :spec, a, :typ),
             {:ok, [bk | ku]} <- check_kan(k, book, rs_i, gamma_i, m, a),
             :ok <- check_bound(m, :reuse, bk),
             {:ok, eu} <- check(k, book, rs, gamma, m, e, Subst.inst(a, r)),
             {:ok, rsu} <- combine(m, ru, su),
             {:ok, ksu} <- combine(m, rsu, ku),
             {:ok, uses} <- combine(m, ksu, eu) do
          {:ok, {Subst.inst(a, s), uses}}
        end

      # ⇒-hcom; not in run
      {:run, {:hcom, _, _, _, _, _, _, _, _, _, _, _}} ->
        {:error, "no promotion: hcom in run mode"}

      {m, {:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}} ->
        names = names_of(rs, gamma)
        gamma_i = ext(gamma, :reuse, :ivl)
        rs_sub = ext_rec(rs, false, false)

        with {:ok, ru} <- check(k, book, rs, gamma, m, r, :ivl),
             {:ok, su} <- check(k, book, rs, gamma, m, s, :ivl),
             {:ok, _} <- check(k, book, push_name(rs_sub, j), gamma_i, :spec, a, :typ),
             {:ok, xu} <- check(k, book, rs, gamma, m, x, :ivl),
             {:ok, [b0 | u0u]} <-
               check(
                 k,
                 book,
                 push_name(rs_sub, k0),
                 gamma_i,
                 m,
                 u0,
                 Subst.wk(Subst.inst(a, :i0))
               ),
             :ok <- check_bound(m, :reuse, b0),
             {:ok, [b1 | u1u]} <-
               check(
                 k,
                 book,
                 push_name(rs_sub, k1),
                 gamma_i,
                 m,
                 u1,
                 Subst.wk(Subst.inst(a, :i1))
               ),
             :ok <- check_bound(m, :reuse, b1),
             {:ok, [bc | cu]} <- check(k, book, push_name(rs_sub, jc), gamma_i, m, c, a),
             :ok <- check_bound(m, :reuse, bc),
             :ok <-
               conv_or_bdry2(
                 k,
                 book,
                 names,
                 Subst.inst(u0, r),
                 fn -> bdry(k, book, gamma_i, Subst.inst_sigma(r), u0) end,
                 Subst.inst(c, :i0),
                 fn -> bdry(k, book, gamma_i, Subst.inst_sigma(:i0), c) end
               ),
             :ok <-
               conv_or_bdry2(
                 k,
                 book,
                 names,
                 Subst.inst(u1, r),
                 fn -> bdry(k, book, gamma_i, Subst.inst_sigma(r), u1) end,
                 Subst.inst(c, :i1),
                 fn -> bdry(k, book, gamma_i, Subst.inst_sigma(:i1), c) end
               ),
             {:ok, rsu} <- combine(m, ru, su),
             {:ok, rsxu} <- combine(m, rsu, xu),
             altu = combine_alt(m, combine_alt(m, u0u, u1u), cu),
             {:ok, uses} <- combine(m, altu, rsxu) do
          {:ok, {Subst.inst(a, x), uses}}
        end

      # ⇒-trunc: small type former in spec only.
      {m, {:trunc, _}} when m in [:run, :evidence] ->
        {:error, "no promotion: Trunc type is an erased term"}

      {:spec, {:trunc, a}} ->
        with {:ok, _} <- check(k, book, rs, gamma, :spec, a, :typ),
             do: {:ok, {:typ, u0s(n)}}

      # tinc and tsquash must be checked (⇐-tinc, ⇐-tsquash).
      {_, {:tinc, _}} ->
        {:error, "tinc requires an expected Trunc type"}

      {_, {:tsquash, _, _, _}} ->
        {:error, "tsquash requires an expected Trunc type"}

      # ⇒-trec; not in run
      {:run, {:trec, _, _, _, _, _}} ->
        {:error, "no promotion: trec in run mode"}

      {m, {:trec, a, b, h, f, e}} ->
        with {:ok, _} <- check(k, book, rs, gamma, :spec, a, :typ),
             {:ok, _} <- check(k, book, rs, gamma, :spec, b, :typ),
             {:ok, hu} <- check(k, book, rs, gamma, m, h, Subst.is_prop_ty(b)),
             {:ok, fu} <- check(k, book, rs, gamma, m, f, {:pi, :affine, a, "_", Subst.wk(b)}),
             {:ok, eu} <- check(k, book, rs, gamma, m, e, {:trunc, a}),
             {:ok, hfu} <- combine(m, hu, fu),
             {:ok, uses} <- combine(m, hfu, eu) do
          {:ok, {b, uses}}
        end

      # ⇒-quot: small type former in spec only.
      {m, {:quot, _, _}} when m in [:run, :evidence] ->
        {:error, "no promotion: Quot type is an erased term"}

      {:spec, {:quot, a, r}} ->
        with {:ok, _} <- check(k, book, rs, gamma, :spec, a, :typ),
             {:ok, _} <- check(k, book, rs, gamma, :spec, r, Subst.quot_rel_kind(a)),
             do: {:ok, {:typ, u0s(n)}}

      # qcls, qeq, and qsquash must be checked (⇐-qcls, ⇐-qeq, ⇐-qsquash).
      {_, {:qcls, _}} ->
        {:error, "qcls requires an expected Quot type"}

      {_, {:qeq, _, _, _, _}} ->
        {:error, "qeq requires an expected Quot type"}

      {_, {:qsquash, _, _, _}} ->
        {:error, "qsquash requires an expected path type in Quot"}

      # ⇒-qind; not in run
      {:run, {:qind, _, _, _, _, _, _, _}} ->
        {:error, "no promotion: qind in run mode"}

      {m, {:qind, a, r, b, h, f, resp, e}} ->
        with {:ok, _} <- check(k, book, rs, gamma, :spec, a, :typ),
             {:ok, _} <- check(k, book, rs, gamma, :spec, r, Subst.quot_rel_kind(a)),
             {:ok, _} <- check(k, book, rs, gamma, :spec, b, Subst.qind_mot_kind(a, r)),
             {:ok, hu} <- check(k, book, rs, gamma, m, h, Subst.qind_set_ty(a, r, b)),
             {:ok, fu} <- check(k, book, rs, gamma, m, f, Subst.qind_cls_ty(a, b)),
             {:ok, respu} <- check(k, book, rs, gamma, m, resp, Subst.qind_resp_ty(a, r, b, f)),
             {:ok, eu} <- check(k, book, rs, gamma, m, e, {:quot, a, r}),
             {:ok, hfru} <- combine(m, hu, combine_alt(m, fu, respu)),
             {:ok, uses} <- combine(m, hfru, eu) do
          {:ok, {{:app, b, e}, uses}}
        end

      # ⇒-pdiscr; not in run
      {:run, {:pdiscr, _, _}} ->
        {:error, "no promotion: pdiscr in run mode"}

      {m, {:pdiscr, b, p}} ->
        with {:ok, _} <- check(k, book, rs, gamma, :spec, b, :nat),
             {:ok, pu} <- check(k, book, rs, gamma, m, p, {:pathp, "_", :nat, :ze, {:su, b}}) do
          {:ok, {:empty, pu}}
        end

      # ⇒-rwt. The equation is evidence, or spec inside a spec term
      # (Agda: rwtMode); its uses are discarded.
      {m, {:rwt, eq, p, t1}} ->
        with {:ok, {et, _}} <- infer(k, book, rs, gamma, rwt_mode(m), eq),
             {:ok, {a, lft, r}} <- view_id(k, book, et, names_of(rs, gamma)),
             :ok <-
               check_ty(
                 k,
                 book,
                 push_name(ext_rec(rs, false, false), "z"),
                 ext(gamma, :affine, a),
                 p
               ),
             {:ok, tu} <- check(k, book, rs, gamma, m, t1, Subst.inst(p, r)) do
          {:ok, {Subst.inst(p, lft), tu}}
        end

      # ⇒-mNat
      {m, {:mnat, e, p, z, s}} ->
        with {:ok, eu} <- check(k, book, rs, gamma, m, e, :nat),
             :ok <-
               check_ty(
                 k,
                 book,
                 push_name(ext_rec(rs, false, false), "n"),
                 ext(gamma, :affine, :nat),
                 p
               ),
             {:ok, zu} <- check(k, book, rs, gamma, m, z, Subst.inst(p, :ze)),
             ok? = scrut_ok(rs, e),
             pq = pred_qty(gamma, e),
             {:ok, [u0 | sus]} <-
               check(
                 k,
                 book,
                 push_name(ext_rec(rs, ok?, ok?), "n"),
                 ext(gamma, pq, :nat),
                 m,
                 s,
                 Subst.mot_suc(p)
               ),
             :ok <- check_bound(m, pq, u0),
             {:ok, uses} <- combine(m, eu, combine_alt(m, zu, sus)) do
          {:ok, {Subst.inst(p, e), uses}}
        end

      # ⇒-mEmp
      {m, {:memp, e, p}} ->
        with {:ok, eu} <- check(k, book, rs, gamma, m, e, :empty),
             :ok <-
               check_ty(
                 k,
                 book,
                 push_name(ext_rec(rs, false, false), "e"),
                 ext(gamma, :affine, :empty),
                 p
               ) do
          {:ok, {Subst.inst(p, e), eu}}
        end

      # ⇒-mUnit
      {m, {:munit, e, p, u}} ->
        with {:ok, eu} <- check(k, book, rs, gamma, m, e, :unit),
             :ok <-
               check_ty(
                 k,
                 book,
                 push_name(ext_rec(rs, false, false), "x"),
                 ext(gamma, :affine, :unit),
                 p
               ),
             {:ok, uu} <- check(k, book, rs, gamma, m, u, Subst.inst(p, :one)),
             {:ok, uses} <- combine(m, eu, uu) do
          {:ok, {Subst.inst(p, e), uses}}
        end

      # ⇒-mWBool. Agda: Muro.WordElim.elimBool. Nothing is added to Tm.
      {m, {:mwbool, e, p, bs}} ->
        with {:ok, eu} <- check(k, book, rs, gamma, m, e, Word.bool_ty()),
             :ok <-
               check_ty(
                 k,
                 book,
                 push_name(ext_rec(rs, false, false), "b"),
                 ext(gamma, :affine, Word.bool_ty()),
                 p
               ),
             {:ok, bu} <- check_wbool_arms(k, book, rs, gamma, m, p, bs),
             {:ok, uses} <- combine(m, eu, bu) do
          {:ok, {Subst.inst(p, e), uses}}
        end

      # ⇒-mOpt. Agda: Muro.WordElim.elimOpt. Nothing is added to Tm.
      {m, {:mopt, e, p, bs}} ->
        with {:ok, {ety, eu}} <- infer(k, book, rs, gamma, m, e),
             {:ok, ety1} <- whnf(k, book, ety),
             {:ok, pay} <- view_opt(k, book, ety1, names_of(rs, gamma)),
             :ok <-
               check_ty(
                 k,
                 book,
                 push_name(ext_rec(rs, false, false), "o"),
                 ext(gamma, :affine, ety1),
                 p
               ),
             {:ok, bu} <- check_opt_arms(k, book, rs, gamma, m, p, bs, pay, e),
             {:ok, uses} <- combine(m, eu, bu) do
          {:ok, {Subst.inst(p, e), uses}}
        end

      # ⇒-def / ⇒-dty; unapplied, the definition being checked is refused
      {m, {:def, name}} ->
        with :ok <- self_applied(m, head?, rs, name),
             do: infer_def(k, book, gamma, m, name)

      # ⇒-ann
      {m, {:ann, e, a}} ->
        with :ok <- check_ty(k, book, rs, gamma, a),
             {:ok, u} <- check(k, book, rs, gamma, m, e, a),
             do: {:ok, {a, u}}

      # ⇒-prod
      {m, {:prod, _, _}} when m in [:run, :evidence] ->
        {:error, "no promotion: × is an erased term"}

      # components small
      {:spec, {:prod, a, b}} ->
        with {:ok, _} <- check(k, book, rs, gamma, :spec, a, :typ),
             {:ok, _} <- check(k, book, rs, gamma, :spec, b, :typ),
             do: {:ok, {:typ, u0s(n)}}

      # ⇒-nu
      {m, {:nu, _}} when m in [:run, :evidence] ->
        {:error, "no promotion: ν is an erased term"}

      # body small. A λ-telescope is a family: Y and the body share its kind.
      {:spec, {:nu, f}} ->
        with {:ok, knd} <- nu_kind(f),
             :ok <- if(nu_body_prod?(f), do: :ok, else: {:error, "ν body is not a product"}),
             {:ok, _} <-
               check(
                 k,
                 book,
                 push_name(ext_rec(rs, false, false), "x"),
                 ext(gamma, :affine, knd),
                 :spec,
                 f,
                 Subst.wk(knd)
               ),
             :ok <-
               if(strict_pos?(f),
                 do: :ok,
                 else: {:error, "ν body is not strictly positive"}
               ),
             do: {:ok, {knd, u0s(n)}}

      {m, {:bisim, _, _}} when m in [:run, :evidence] ->
        {:error, "no promotion: ~ is an erased term"}

      {:spec, {:bisim, s, t}} ->
        with {:ok, expanded} <- expand_bisim(k, book, rs, gamma, s, t),
             {:ok, _} <- check(k, book, rs, gamma, :spec, expanded, :typ),
             do: {:ok, {:typ, u0s(n)}}

      # ⇒-pair
      {m, {:pair, a, b}} ->
        with {:ok, {ta, au}} <- infer(k, book, rs, gamma, m, a),
             :ok <- not_ivl(k, book, ta),
             {:ok, {tb, bu}} <- infer(k, book, rs, gamma, m, b),
             :ok <- not_ivl(k, book, tb),
             {:ok, uses} <- combine(m, au, bu) do
          {:ok, {{:prod, ta, tb}, uses}}
        end

      # ⇒-letp: as ⇐-letp, but the body is inferred and its type must not
      # mention the two components (Subst.strengthen2).
      {m, {:letp, e, t}} ->
        with {:ok, {e_ty, eu}} <- infer(k, book, rs, gamma, m, e),
             {:ok, {a1, b1}} <- view_prod(k, book, e_ty, names_of(rs, gamma)),
             {:ok, {t_ty, [ub, ua | tus]}} <-
               infer(
                 k,
                 book,
                 push_name(push_name(ext_rec(ext_rec(rs, false, false), false, false), "a"), "b"),
                 ext(ext(gamma, :affine, a1), :affine, Subst.wk(b1)),
                 m,
                 t
               ),
             {:ok, c} <- Subst.strengthen2(t_ty),
             :ok <- check_bound(m, :affine, ub),
             :ok <- check_bound(m, :affine, ua),
             {:ok, uses} <- combine(m, eu, tus) do
          {:ok, {c, uses}}
        end

      # ⇒-unf
      {m, {:unf, seed, f}} ->
        with {:ok, {s_ty, seed_u}} <- infer(k, book, rs, gamma, m, seed),
             {:ok, {ft, fu}} <- infer(k, book, rs, gamma, m, f),
             {:ok, {q, s1, body}} <- view_pi(k, book, ft, names_of(rs, gamma)),
             :ok <- conv(k, book, names_of(rs, gamma), s1, s_ty),
             {:ok, seed_u} <-
               if(m != :spec and Grade.kernel_qty(q) == :reuse,
                 do: reuse_arg_uses(k, book, s_ty, seed_u),
                 else: {:ok, seed_u}
               ),
             {:ok, {a, s2}} <- view_prod(k, book, Subst.inst(body, seed), names_of(rs, gamma)),
             :ok <- conv(k, book, names_of(rs, gamma), s2, s_ty),
             :ok <- check_unfold(k, book, m, rs, f),
             :ok <- check_step_captures(k, book, gamma, m, fu),
             {:ok, uses} <- combine(m, seed_u, fu) do
          {:ok, {{:nu, {:prod, Subst.wk(a), {:var, 0}}}, uses}}
        end

      # ⇒-ucons. The same step an unfold checks: a bare ν substitutes the
      # scrutinee's type for Y, and an applied family (Always, ~)
      # substitutes ν F for Y and keeps the indices.
      {m, {:ucons, s}} ->
        with {:ok, {tt, u}} <- infer(k, book, rs, gamma, m, s),
             {:ok, {goal, _fam}} <- unf_step(k, book, rs, gamma, tt, tt) do
          {:ok, {goal, u}}
        end

      # ⇒-i64 / ⇒-f32ty / ⇒-tensor
      {m, :i64} when m in [:run, :evidence] ->
        {:error, "no promotion: I64 is an erased term"}

      {m, :f32ty} when m in [:run, :evidence] ->
        {:error, "no promotion: F32 is an erased term"}

      {m, {:tensor, _, _}} when m in [:run, :evidence] ->
        {:error, "no promotion: Tensor is an erased term"}

      {:spec, :i64} ->
        {:ok, {:typ, u0s(n)}}

      {:spec, :f32ty} ->
        {:ok, {:typ, u0s(n)}}

      {:spec, {:tensor, d, s}} ->
        with :ok <- check_ty(k, book, rs, gamma, d),
             :ok <- nx_dtype_ok(k, book, d),
             {:ok, _} <- check(k, book, rs, gamma, :spec, s, :i64) do
          {:ok, {:typ, u0s(n)}}
        end

      # ⇒-addi / ⇒-muli
      {m, {:addi, x, y}} ->
        with {:ok, xu} <- check(k, book, rs, gamma, m, x, :i64),
             {:ok, yu} <- check(k, book, rs, gamma, m, y, :i64),
             {:ok, uses} <- combine(m, xu, yu) do
          {:ok, {:i64, uses}}
        end

      {m, {:muli, x, y}} ->
        with {:ok, xu} <- check(k, book, rs, gamma, m, x, :i64),
             {:ok, yu} <- check(k, book, rs, gamma, m, y, :i64),
             {:ok, uses} <- combine(m, xu, yu) do
          {:ok, {:i64, uses}}
        end

      # ⇒-addt
      {m, {:addt, t, u}} ->
        with {:ok, {tt, tu}} <- infer(k, book, rs, gamma, m, t),
             {:ok, tt1} <- whnf(k, book, tt) do
          case tt1 do
            {:tensor, d, s} ->
              with {:ok, uu} <- check(k, book, rs, gamma, m, u, {:tensor, d, s}),
                   {:ok, uses} <- combine(m, tu, uu) do
                {:ok, {{:tensor, d, s}, uses}}
              end

            t1 ->
              {:error, "addt expected a Tensor, got #{Print.term(t1, names_of(rs, gamma))}"}
          end
        end

      # ⇒-toi64
      {m, {:toi64, n1}} ->
        with {:ok, u} <- check(k, book, rs, gamma, m, n1, :nat),
             do: {:ok, {:i64, u}}

      # ⇒-packi
      {m, {:packi, x, y}} ->
        with {:ok, xu} <- check(k, book, rs, gamma, m, x, :i64),
             {:ok, yu} <- check(k, book, rs, gamma, m, y, :i64),
             {:ok, uses} <- combine(m, xu, yu) do
          {:ok, {{:tensor, :i64, i64two()}, uses}}
        end

      # ⇒-word. Types are spec-only. Operations are allowed in every mode.
      {m, {:word, op, ts}} ->
        infer_word(k, book, rs, gamma, m, op, ts, n)

      # ⇒-f32. Mirrors Muro.Check.inferF32. No clause reduces an operator.
      {m, {:f32, op, ts}} ->
        infer_f32(k, book, rs, gamma, m, op, ts, n)

      {_, t1} ->
        {:error, "cannot infer #{shown(rs, gamma, t1)}"}
    end
  end

  # ⇒-f32. A literal's bits pass finite?. The other operators only check
  # their arguments. Comparisons infer nullary WBool. Mirrors inferF32.
  defp infer_f32(k, book, rs, gamma, m, op, ts, n) do
    case {op, ts} do
      {{:flit, b}, []} ->
        if Muro.F32.finite?(b),
          do: {:ok, {:f32ty, u0s(n)}},
          else: {:error, "f32 literal is not finite"}

      {{:flit, _}, _} ->
        {:error, "f32 literal takes no arguments"}

      {op1, [t]} when op1 in [:fneg, :frsqrt] ->
        with {:ok, u} <- check(k, book, rs, gamma, m, t, :f32ty),
             do: {:ok, {:f32ty, u}}

      {op1, _} when op1 in [:fneg, :frsqrt] ->
        {:error, "f32 operator takes one argument"}

      {op1, [x, y]} when op1 in [:fadd, :fsub, :fmul, :fdiv, :fmin, :fmax] ->
        f32_two(k, book, rs, gamma, m, x, y, :f32ty)

      {op1, [x, y]} when op1 in [:flt, :fle] ->
        f32_two(k, book, rs, gamma, m, x, y, {:word, :bool, []})

      {op1, _} when op1 in [:fadd, :fsub, :fmul, :fdiv, :fmin, :fmax, :flt, :fle] ->
        {:error, "f32 operator takes two arguments"}

      _ ->
        {:error, "cannot infer an f32 operator"}
    end
  end

  defp f32_two(k, book, rs, gamma, m, x, y, result) do
    with {:ok, ux} <- check(k, book, rs, gamma, m, x, :f32ty),
         {:ok, uy} <- check(k, book, rs, gamma, m, y, :f32ty),
         {:ok, uses} <- combine(m, ux, uy) do
      {:ok, {result, uses}}
    end
  end

  # ⇒-word. Types are spec-only. Operations are allowed in every mode.
  # Mirrors Muro.Check.inferWord.
  defp infer_word(k, book, rs, gamma, m, op, ts, n) do
    case {op, m, ts} do
      {{:ty, :i64}, _, _} ->
        {:error, "I64 is the i64 former"}

      {{:ty, _}, m1, _} when m1 in [:run, :evidence] ->
        {:error, "no promotion: a word type is an erased term"}

      {{:ty, _}, :spec, []} ->
        {:ok, {:typ, u0s(n)}}

      {{:ty, _}, _, _} ->
        {:error, "U8, U32, and U64 take no arguments"}

      {{:lit, kx, _}, _, []} ->
        {:ok, {Word.word_ty(kx), u0s(n)}}

      {{:lit, _, _}, _, _} ->
        {:error, "a word literal takes no arguments"}

      {{:of, kx}, _, [t]} ->
        with {:ok, u} <- check(k, book, rs, gamma, m, t, :nat) do
          {:ok, {Word.word_ty(kx), u}}
        end

      {{:of, _}, _, _} ->
        {:error, "ofNat takes one Nat"}

      {:ton, _, [t]} ->
        word_ton(k, book, rs, gamma, m, t)

      {:ton, _, _} ->
        {:error, "toNat takes one word"}

      {:add, _, ts1} ->
        word_bin(k, book, rs, gamma, m, ts1, &Word.word_ty/1)

      {:sub, _, ts1} ->
        word_bin(k, book, rs, gamma, m, ts1, &Word.word_ty/1)

      {:mul, _, ts1} ->
        word_bin(k, book, rs, gamma, m, ts1, &Word.word_ty/1)

      {:and, _, ts1} ->
        word_bin(k, book, rs, gamma, m, ts1, &Word.word_ty/1)

      {:or, _, ts1} ->
        word_bin(k, book, rs, gamma, m, ts1, &Word.word_ty/1)

      {:xor, _, ts1} ->
        word_bin(k, book, rs, gamma, m, ts1, &Word.word_ty/1)

      {:cadd, _, ts1} ->
        word_bin(k, book, rs, gamma, m, ts1, &Word.opt_ty/1)

      {:csub, _, ts1} ->
        word_bin(k, book, rs, gamma, m, ts1, &Word.opt_ty/1)

      {:cmul, _, ts1} ->
        word_bin(k, book, rs, gamma, m, ts1, &Word.opt_ty/1)

      {:div, _, ts1} ->
        word_bin(k, book, rs, gamma, m, ts1, &Word.opt_ty/1)

      {:rem, _, ts1} ->
        word_bin(k, book, rs, gamma, m, ts1, &Word.opt_ty/1)

      {:eq, _, ts1} ->
        word_bin(k, book, rs, gamma, m, ts1, fn _ -> Word.bool_ty() end)

      {:lt, _, ts1} ->
        word_bin(k, book, rs, gamma, m, ts1, fn _ -> Word.bool_ty() end)

      {:le, _, ts1} ->
        word_bin(k, book, rs, gamma, m, ts1, fn _ -> Word.bool_ty() end)

      {:not, _, [t]} ->
        word_una(k, book, rs, gamma, m, t, &Word.word_ty/1)

      {:not, _, _} ->
        {:error, "noti takes one word"}

      {:shl, _, [x, n1]} ->
        word_shift(k, book, rs, gamma, m, x, n1)

      {:shl, _, _} ->
        {:error, "shli takes a word and a Nat"}

      {:shr, _, [x, n1]} ->
        word_shift(k, book, rs, gamma, m, x, n1)

      {:shr, _, _} ->
        {:error, "shri takes a word and a Nat"}

      {{:cast, kd}, _, [t]} ->
        word_cast(k, book, rs, gamma, m, kd, t)

      {{:cast, _}, _, _} ->
        {:error, "a cast takes one word"}

      {:bool, m1, _} when m1 in [:run, :evidence] ->
        {:error, "no promotion: a word type is an erased term"}

      {:bool, :spec, []} ->
        {:ok, {:typ, u0s(n)}}

      {:bool, _, _} ->
        {:error, "WBool takes no arguments"}

      {true, _, []} ->
        {:ok, {Word.bool_ty(), u0s(n)}}

      {true, _, _} ->
        {:error, "wtrue takes no arguments"}

      {false, _, []} ->
        {:ok, {Word.bool_ty(), u0s(n)}}

      {false, _, _} ->
        {:error, "wfalse takes no arguments"}

      {:opt, m1, _} when m1 in [:run, :evidence] ->
        {:error, "no promotion: a word type is an erased term"}

      {:opt, :spec, [a]} ->
        with :ok <- check_ty(k, book, rs, gamma, a) do
          {:ok, {:typ, u0s(n)}}
        end

      {:opt, _, _} ->
        {:error, "Opt takes one type"}

      {{:optk, _}, m1, _} when m1 in [:run, :evidence] ->
        {:error, "no promotion: a word type is an erased term"}

      {{:optk, _}, :spec, []} ->
        {:ok, {:typ, u0s(n)}}

      {{:optk, _}, _, _} ->
        {:error, "Opt takes no arguments"}

      {:some, _, [t]} ->
        case word_una(k, book, rs, gamma, m, t, &Word.opt_ty/1) do
          {:ok, _} = ok ->
            ok

          {:error, "machine integer operation expects a machine integer"} ->
            {:error, "wsome requires an expected Opt type"}

          {:error, "constructor requires an expected data type"} ->
            {:error, "wsome requires an expected Opt type"}

          other ->
            other
        end

      {:some, _, _} ->
        {:error, "wsome takes one word"}

      # wlink is checked against the goal (⇐-wlink). It has no inferred type.
      {:link, _, _} ->
        {:error, "wlink requires an expected type"}

      # wlaw is checked against the goal (⇐-wlaw). It has no inferred type.
      {:law, _, _} ->
        {:error, "wlaw requires an expected type"}

      {:none, _, _} ->
        {:error, "wnone requires an expected Opt type"}
    end
  end

  defp word_kind!(ty) do
    case Word.kind_of_ty(ty) do
      {:ok, kx} -> {:ok, kx}
      :error -> {:error, "machine integer operation expects a machine integer"}
    end
  end

  defp word_bin(k, book, rs, gamma, m, [x, y], result) do
    with {:ok, {tx, ux}} <- infer(k, book, rs, gamma, m, x),
         {:ok, tx1} <- whnf(k, book, tx),
         {:ok, kx} <- word_kind!(tx1),
         {:ok, uy} <- check(k, book, rs, gamma, m, y, Word.word_ty(kx)),
         {:ok, uses} <- combine(m, ux, uy) do
      {:ok, {result.(kx), uses}}
    end
  end

  defp word_bin(_, _, _, _, _, _, _), do: {:error, "word operation takes two machine integers"}

  defp word_una(k, book, rs, gamma, m, t, result) do
    with {:ok, {ty, u}} <- infer(k, book, rs, gamma, m, t),
         {:ok, ty1} <- whnf(k, book, ty),
         {:ok, kx} <- word_kind!(ty1) do
      {:ok, {result.(kx), u}}
    end
  end

  defp word_ton(k, book, rs, gamma, m, t) do
    with {:ok, {ty, u}} <- infer(k, book, rs, gamma, m, t),
         {:ok, ty1} <- whnf(k, book, ty),
         {:ok, _} <- word_kind!(ty1) do
      {:ok, {:nat, u}}
    end
  end

  defp word_cast(k, book, rs, gamma, m, kd, t) do
    with {:ok, {ty, u}} <- infer(k, book, rs, gamma, m, t),
         {:ok, ty1} <- whnf(k, book, ty),
         {:ok, _} <- word_kind!(ty1) do
      {:ok, {Word.word_ty(kd), u}}
    end
  end

  defp word_shift(k, book, rs, gamma, m, x, n1) do
    with {:ok, {tx, ux}} <- infer(k, book, rs, gamma, m, x),
         {:ok, tx1} <- whnf(k, book, tx),
         {:ok, kx} <- word_kind!(tx1),
         {:ok, un} <- check(k, book, rs, gamma, m, n1, :nat),
         {:ok, uses} <- combine(m, ux, un) do
      {:ok, {Word.word_ty(kx), uses}}
    end
  end

  # An application f a in evidence mode whose head is an evidence
  # definition instantiates a theorem: the argument is still checked in
  # the mode of the application, but its uses are not computational and
  # are discarded (Agda: Env.appUses / evidCall).
  defp evid_call?(book, :evidence, f) do
    case elem(apps(f), 0) do
      {:def, name} ->
        case lookup_def(book, name) do
          {:ok, %{mode: :evidence}} -> true
          _ -> false
        end

      _ ->
        false
    end
  end

  defp evid_call?(_book, _m, _f), do: false

  defp app_uses(book, m, f, fu, au) do
    if evid_call?(book, m, f), do: {:ok, fu}, else: combine(m, fu, au)
  end

  defp infer_arg_named(k, book, rs, gamma, m, q, a_ty, x_name, fu, arg, f, app_node) do
    case infer_arg(k, book, rs, gamma, m, q, a_ty, fu, arg, f) do
      {:error, msg} ->
        {:error,
         enrich_empty_arg(
           k,
           book,
           names_of(rs, gamma),
           callee_name(f),
           x_name,
           nil,
           a_ty,
           a_ty,
           [],
           msg,
           app_node
         )}

      other ->
        other
    end
  end

  defp callee_name({:def, name}), do: name
  defp callee_name({:app, f, _}), do: callee_name(f)
  defp callee_name({:ann, t, _}), do: callee_name(t)
  defp callee_name(_), do: nil

  defp view_pi_named(k, book, t, names) do
    with {:ok, t1} <- whnf(k, book, t) do
      case t1 do
        {:pi, q, a, x, b} -> {:ok, {q, a, x, b}}
        _ -> {:error, "expected a function type, got #{Print.term(t1, names)}"}
      end
    end
  end

  defp infer_arg(k, book, rs, gamma, m, {:grade, _, _} = q, a, fu, arg, f) do
    infer_arg(k, book, rs, gamma, m, Grade.kernel_qty(q), a, fu, arg, f)
  end

  defp infer_arg(k, book, rs, gamma, m, :erased, a, fu, arg, _f) do
    with {:ok, _} <- check(k, book, rs, gamma, :spec, arg, a) do
      if m in [:run, :evidence], do: {:ok, fu}, else: {:ok, u0s(nctx(gamma))}
    end
  end

  defp infer_arg(k, book, rs, gamma, m, :affine, a, fu, arg, f) do
    with {:ok, au} <- check(k, book, rs, gamma, m, arg, a),
         do: app_uses(book, m, f, fu, au)
  end

  # Mark m1 has the affine quantity (Arrow.qty-affine): one use of the
  # argument, not erased and not scaled.
  defp infer_arg(k, book, rs, gamma, m, :linear, a, fu, arg, f) do
    infer_arg(k, book, rs, gamma, m, :affine, a, fu, arg, f)
  end

  defp infer_arg(k, book, rs, gamma, m, :reuse, a, fu, arg, f) do
    with {:ok, au} <- check(k, book, rs, gamma, m, arg, a),
         {:ok, au1} <- reuse_arg_uses(k, book, a, au),
         do: app_uses(book, m, f, fu, au1)
  end

  # A type is Type, a kind Π (x : A) → K, or a small type (⇒ Type).
  # Kinds are not small: Π (x : A) → Type is wf but has no type.
  # Syntax-directed, as ⊢ wf: a kind is recognised by its shape, anything
  # else must infer a type convertible to Type. (Reducing first would
  # accept terms that merely reduce to Type or to a kind, such as
  # (λ (x : Nat) → Type) 0, which have no derivation.)
  defp check_ty(k, book, rs, gamma, a) do
    case a do
      # type-Type
      :typ ->
        :ok

      # type-pi
      {:pi, q, a1, x, b} ->
        with :ok <- check_ty(k, book, rs, gamma, a1),
             do: check_ty(k, book, push_name(ext_rec(rs, false, false), x), ext(gamma, q, a1), b)

      # type-el
      a1 ->
        with {:ok, {t, _}} <- infer(k, book, rs, gamma, :spec, a1),
             do: conv(k, book, names_of(rs, gamma), t, :typ)
    end
  end

  defp check(k, book, rs, gamma, mode, e, a),
    do: check_at_rec(k, book, clear_next(rs), gamma, mode, e, a)

  defp check_at_rec(k, book, rs, gamma, mode, e, a) do
    case e do
      {:hole, loc} ->
        {:error, Print.hole_message(loc, gamma, names_of(rs, gamma), a)}

      # ⇐-lam
      {:lam, q, a_ann, x, t} ->
        case view_pi(k, book, a, names_of(rs, gamma)) do
          {:ok, {q1, a1, b}} ->
            with :ok <- qty_agree(q, q1),
                 :ok <- check_ty(k, book, rs, gamma, a_ann),
                 :ok <- conv(k, book, names_of(rs, gamma), a_ann, a1),
                 :ok <-
                   if(Grade.kernel_qty(q) == :reuse,
                     do: guard_copy(k, book, a1),
                     else: :ok
                   ),
                 :ok <- not_ivl(k, book, b),
                 {:ok, [u0 | us]} <-
                   check_at_rec(
                     k,
                     book,
                     push_name(lam_rec(rs), x),
                     ext(gamma, q, a1),
                     mode,
                     t,
                     b
                   ),
                 :ok <- check_bound(mode, q, u0) do
              {:ok, us}
            end

          {:error, _} ->
            infer_conv(k, book, rs, gamma, mode, e, a)
        end

      # ⇐-refl; not in run, so run code never builds a proof
      :rfl when mode == :run ->
        {:error, "no promotion: refl in run mode"}

      :rfl ->
        with {:ok, {sort, x, y}} <- view_id(k, book, a, names_of(rs, gamma)),
             :ok <- float_id_ok(k, book, sort),
             :ok <- conv(k, book, names_of(rs, gamma), x, y),
             do: {:ok, u0s(nctx(gamma))}

      # ⇐-plam; not in run, so run code never builds a path
      {:plam, _, _} when mode == :run ->
        {:error, "no promotion: path abstraction in run mode"}

      {:plam, x, t} ->
        names = names_of(rs, gamma)
        gamma_i = ext(gamma, :reuse, :ivl)

        with {:ok, {a_fib, a0, a1}} <- view_path(k, book, a, names),
             :ok <- float_id_ok(k, book, a_fib),
             {:ok, [u0 | us]} <-
               check(
                 k,
                 book,
                 push_name(ext_rec(rs, false, false), x),
                 gamma_i,
                 mode,
                 t,
                 a_fib
               ),
             :ok <- check_bound(mode, :reuse, u0),
             :ok <-
               conv_or_bdry(
                 k,
                 book,
                 names,
                 Subst.inst(t, :i0),
                 fn -> bdry(k, book, gamma_i, Subst.inst_sigma(:i0), t) end,
                 a0
               ),
             :ok <-
               conv_or_bdry(
                 k,
                 book,
                 names,
                 Subst.inst(t, :i1),
                 fn -> bdry(k, book, gamma_i, Subst.inst_sigma(:i1), t) end,
                 a1
               ) do
          {:ok, us}
        end

      # ⇐-tinc; not in run
      {:tinc, _} when mode == :run ->
        {:error, "no promotion: tinc in run mode"}

      {:tinc, x} ->
        with {:ok, a_elem} <- view_trunc(k, book, a, names_of(rs, gamma)) do
          check(k, book, rs, gamma, mode, x, a_elem)
        end

      # ⇐-tsquash; not in run
      {:tsquash, _, _, _} when mode == :run ->
        {:error, "no promotion: tsquash in run mode"}

      {:tsquash, x, y, r} ->
        with {:ok, a_elem} <- view_trunc(k, book, a, names_of(rs, gamma)),
             {:ok, xu} <- check(k, book, rs, gamma, mode, x, {:trunc, a_elem}),
             {:ok, yu} <- check(k, book, rs, gamma, mode, y, {:trunc, a_elem}),
             {:ok, ru} <- check(k, book, rs, gamma, mode, r, :ivl) do
          combine(mode, combine_alt(mode, xu, yu), ru)
        end

      # ⇐-qcls; not in run
      {:qcls, _} when mode == :run ->
        {:error, "no promotion: qcls in run mode"}

      {:qcls, x} ->
        with {:ok, {a_elem, _}} <- view_quot(k, book, a, names_of(rs, gamma)) do
          check(k, book, rs, gamma, mode, x, a_elem)
        end

      # ⇐-qeq; not in run
      {:qeq, _, _, _, _} when mode == :run ->
        {:error, "no promotion: qeq in run mode"}

      {:qeq, x, y, rel, r} ->
        with {:ok, {a_elem, r_rel}} <- view_quot(k, book, a, names_of(rs, gamma)),
             {:ok, xu} <- check(k, book, rs, gamma, mode, x, a_elem),
             {:ok, yu} <- check(k, book, rs, gamma, mode, y, a_elem),
             {:ok, relu} <- check(k, book, rs, gamma, mode, rel, {:app, {:app, r_rel, x}, y}),
             {:ok, ru} <- check(k, book, rs, gamma, mode, r, :ivl) do
          combine(mode, combine_alt(mode, combine_alt(mode, xu, yu), relu), ru)
        end

      # ⇐-qsquash; not in run
      {:qsquash, _, _, _} when mode == :run ->
        {:error, "no promotion: qsquash in run mode"}

      {:qsquash, p, q, r} ->
        names = names_of(rs, gamma)

        with {:ok, {q_line, x, y}} <- view_path(k, book, a, names),
             {:ok, {a1, r1}} <- view_quot(k, book, q_line, ["_" | names]),
             {:ok, a_elem} <- Subst.strengthen(a1),
             {:ok, r_rel} <- Subst.strengthen(r1),
             p_ty = {:pathp, "_", Subst.wk({:quot, a_elem, r_rel}), x, y},
             {:ok, pu} <- check(k, book, rs, gamma, mode, p, p_ty),
             {:ok, qu} <- check(k, book, rs, gamma, mode, q, p_ty),
             {:ok, ru} <- check(k, book, rs, gamma, mode, r, :ivl) do
          combine(mode, combine_alt(mode, pu, qu), ru)
        end

      # ⇐-pair
      {:pair, x, y} ->
        with {:ok, {a1, b1}} <- view_prod(k, book, a, names_of(rs, gamma)),
             :ok <- not_ivl(k, book, a1),
             :ok <- not_ivl(k, book, b1),
             {:ok, au} <- check(k, book, rs, gamma, mode, x, a1),
             {:ok, bu} <- check(k, book, rs, gamma, mode, y, b1),
             do: combine(mode, au, bu)

      # ⇐-letp: the scrutinee is inferred and read as a product; the body
      # is checked under two affine binders (a at 1, b at 0) against the
      # expected type weakened twice; each binder's uses are bounded and
      # the rest combined with the scrutinee's.
      {:letp, e, t} ->
        with {:ok, {e_ty, eu}} <- infer(k, book, rs, gamma, mode, e),
             {:ok, {a1, b1}} <- view_prod(k, book, e_ty, names_of(rs, gamma)),
             {:ok, [ub, ua | tus]} <-
               check(
                 k,
                 book,
                 push_name(push_name(ext_rec(ext_rec(rs, false, false), false, false), "a"), "b"),
                 ext(ext(gamma, :affine, a1), :affine, Subst.wk(b1)),
                 mode,
                 t,
                 Subst.wk(Subst.wk(a))
               ),
             :ok <- check_bound(mode, :affine, ub),
             :ok <- check_bound(mode, :affine, ua),
             do: combine(mode, eu, tus)

      # ⇐-unf. Bare ν substitutes the seed for Y (Stream). An applied
      # family substitutes ν F for Y and applies the indices, so the
      # recursive component is the predicate at the tail. A λ step at a
      # declared family is refused: write the instantiated pair. At a bare
      # stream, a seed that infers is ⇐-unf, and a seed that does not
      # infer is checked at the annotation (⇐-unfA).
      {:unf, seed, {:lam, q, a_ann, x, t}} ->
        case infer(k, book, rs, gamma, mode, seed) do
          {:ok, {s_ty, seed_u}} ->
            with :ok <- conv(k, book, names_of(rs, gamma), a_ann, s_ty),
                 {:ok, {goal, fam}} <- unf_step(k, book, rs, gamma, a, s_ty),
                 :ok <- refuse_fam_lam(fam),
                 :ok <- bare_stream(k, book, fam, a),
                 :ok <-
                   if(Grade.kernel_qty(q) == :reuse, do: guard_copy(k, book, s_ty), else: :ok),
                 {:ok, seed_u} <-
                   if(mode != :spec and Grade.kernel_qty(q) == :reuse,
                     do: reuse_arg_uses(k, book, s_ty, seed_u),
                     else: {:ok, seed_u}
                   ),
                 {:ok, [u0 | us]} <-
                   check(
                     k,
                     book,
                     push_name(ext_rec(step_rec(rs, fam), false, false), x),
                     ext(gamma, q, s_ty),
                     mode,
                     t,
                     Subst.wk(goal)
                   ),
                 :ok <- check_bound(mode, q, u0),
                 :ok <- check_unfold(k, book, mode, rs, {:lam, q, a_ann, x, t}),
                 :ok <- check_step_captures(k, book, gamma, mode, us),
                 do: combine(mode, seed_u, us)

          {:error, _} ->
            with {:ok, seed_u} <- check(k, book, rs, gamma, mode, seed, a_ann),
                 {:ok, {goal, fam}} <- unf_step(k, book, rs, gamma, a, a_ann),
                 :ok <- refuse_fam_lam(fam),
                 :ok <- bare_stream(k, book, fam, a),
                 :ok <-
                   if(Grade.kernel_qty(q) == :reuse, do: guard_copy(k, book, a_ann), else: :ok),
                 {:ok, seed_u} <-
                   if(mode != :spec and Grade.kernel_qty(q) == :reuse,
                     do: reuse_arg_uses(k, book, a_ann, seed_u),
                     else: {:ok, seed_u}
                   ),
                 {:ok, [u0 | us]} <-
                   check(
                     k,
                     book,
                     push_name(ext_rec(step_rec(rs, fam), false, false), x),
                     ext(gamma, q, a_ann),
                     mode,
                     t,
                     Subst.wk(goal)
                   ),
                 :ok <- check_bound(mode, q, u0),
                 :ok <- check_unfold(k, book, mode, rs, {:lam, q, a_ann, x, t}),
                 :ok <- check_step_captures(k, book, gamma, mode, us),
                 do: combine(mode, seed_u, us)
        end

      # A declared family takes the instantiated pair, checked at the
      # family product (⇐-unfS when the seed infers). A seed that does
      # not infer is checked at the head of that product (⇐-unfC). A
      # bare stream still takes a step at the Π, and a seed that does
      # not infer there keeps the inference error.
      {:unf, seed, f} ->
        case infer(k, book, rs, gamma, mode, seed) do
          {:ok, {s_ty, seed_u}} ->
            with {:ok, {goal, fam}} <- unf_step(k, book, rs, gamma, a, s_ty),
                 :ok <- bare_stream(k, book, fam, a),
                 {:ok, fu} <- check_unf_step(k, book, rs, gamma, mode, f, s_ty, goal, fam),
                 :ok <- check_unfold(k, book, mode, rs, f),
                 :ok <- if(fam, do: :ok, else: check_step_captures(k, book, gamma, mode, fu)),
                 do: combine(mode, seed_u, fu)

          {:error, infer_err} ->
            case fam_goal(k, book, rs, gamma, a) do
              {:ok, goal} ->
                with {:ok, {head_ty, _tail}} <-
                       view_prod(k, book, goal, names_of(rs, gamma)),
                     {:ok, seed_u} <- check(k, book, rs, gamma, mode, seed, head_ty),
                     {:ok, fu} <-
                       check_unf_step(k, book, rs, gamma, mode, f, head_ty, goal, true),
                     :ok <- check_unfold(k, book, mode, rs, f),
                     do: combine(mode, seed_u, fu)

              _ ->
                {:error, infer_err}
            end
        end

      # ⇐-wnone. The expected type is Opt, after whnf.
      {:word, :none, []} ->
        with {:ok, t1} <- whnf(k, book, a) do
          case t1 do
            {:word, {:optk, _}, []} ->
              {:ok, u0s(nctx(gamma))}

            {:word, :opt, [ty]} ->
              case is_data(k, book, ty) do
                {:ok, true} -> {:ok, u0s(nctx(gamma))}
                {:ok, false} -> {:error, "wnone requires an expected Opt type"}
                err -> err
              end

            _ ->
              {:error, "wnone requires an expected Opt type"}
          end
        end

      # ⇐-wsome / ⇐-wsomeD. The expected type is Opt, after whnf.
      # The payload is checked at that Opt's argument.
      {:word, :some, [t]} ->
        with {:ok, t1} <- whnf(k, book, a) do
          case t1 do
            {:word, {:optk, kd}, []} ->
              check_wsome_at(k, book, rs, gamma, mode, t, Word.word_ty(kd))

            {:word, :opt, [ty]} ->
              case is_data(k, book, ty) do
                {:ok, true} -> check_wsome_at(k, book, rs, gamma, mode, t, ty)
                {:ok, false} -> wsome_conv(k, book, rs, gamma, mode, t, a)
                err -> err
              end

            _ ->
              wsome_conv(k, book, rs, gamma, mode, t, a)
          end
        end

      # ⇐-wlink. Checked, not inferred. The hypothesis is used once.
      {:word, :link, [h]} ->
        if mode == :run do
          {:error, "no promotion: wlink in run mode"}
        else
          case infer(k, book, rs, gamma, mode, h) do
            {:ok, {h_ty, uses}} ->
              kind_of = fn t -> spec_word_kind(k, book, rs, gamma, t) end

              case WordLink.accept(book, kind_of, h_ty, a) do
                :ok -> {:ok, uses}
                {:error, msg} -> {:error, msg}
              end

            {:error, _} = err ->
              err
          end
        end

      {:word, :link, _} ->
        {:error, "wlink takes one proof"}

      # ⇐-wlaw. Checked, not inferred. The goal is the statement.
      {:word, :law, []} ->
        if mode == :run do
          {:error, "no promotion: wlaw in run mode"}
        else
          case WordLaw.accept(a) do
            :ok -> {:ok, u0s(nctx(gamma))}
            {:error, msg} -> {:error, msg}
          end
        end

      {:word, :law, _} ->
        {:error, "wlaw takes no arguments"}

      # ⇐-ctor / ⇐-conv
      _ ->
        case {view_data(k, book, a, names_of(rs, gamma)), ctor_spine(book, e)} do
          {{:ok, {_d, dname, params, idxs}}, {:ok, {dname2, _ci, _args}}}
          when dname == dname2 ->
            expected = Subst.apps_from({:def, dname}, params ++ idxs)
            check_ctor_app(k, book, rs, gamma, mode, dname, params, e, expected)

          _ ->
            infer_conv(k, book, rs, gamma, mode, e, a)
        end
    end
  end

  # Infer the payload of wsome and convert Opt of its word kind to the
  # expected type. A payload that is not a machine integer, and a
  # constructor with no expected data type, are both "wsome requires an
  # expected Opt type". This does not infer the wsome term itself
  # (Agda: wsomeConv).
  defp wsome_conv(k, book, rs, gamma, mode, t, expected) do
    case infer(k, book, rs, gamma, mode, t) do
      {:error, "machine integer operation expects a machine integer"} ->
        {:error, "wsome requires an expected Opt type"}

      {:error, "constructor requires an expected data type"} ->
        {:error, "wsome requires an expected Opt type"}

      {:error, _} = err ->
        err

      {:ok, {tp, u}} ->
        with {:ok, tp1} <- whnf(k, book, tp) do
          case Word.kind_of_ty(tp1) do
            {:ok, kx} ->
              with :ok <- conv(k, book, names_of(rs, gamma), Word.opt_ty(kx), expected) do
                {:ok, u}
              end

            :error ->
              {:error, "wsome requires an expected Opt type"}
          end
        end
    end
  end

  # The payload of wsome, at the Opt's argument. A constructor whose
  # family is not that argument is a conversion failure: the Opt is
  # already present. A constructor of that family keeps the error from
  # its fields.
  defp check_wsome_at(k, book, rs, gamma, mode, t, expected) do
    case check(k, book, rs, gamma, mode, t, expected) do
      {:error, "constructor requires an expected data type"} = err ->
        wsome_ctor_conv(k, book, rs, gamma, t, expected, err)

      other ->
        other
    end
  end

  defp wsome_ctor_conv(k, book, rs, gamma, t, expected, err) do
    case ctor_spine(book, t) do
      {:ok, {dname, _ci, _args}} ->
        if same_family?(k, book, expected, dname) do
          err
        else
          want = Print.term(expected, names_of(rs, gamma))
          {:error, "cannot convert #{dname} ≁ #{want}"}
        end

      _ ->
        err
    end
  end

  defp same_family?(k, book, expected, dname) do
    case view_data(k, book, expected, []) do
      {:ok, {_d, name, _ps, _is}} -> name == dname
      _ -> false
    end
  end

  defp spec_word_kind(k, book, rs, gamma, t) do
    case infer(k, book, rs, gamma, :spec, t) do
      {:error, msg} ->
        if out_of_fuel?(msg), do: {:error, msg}, else: {:ok, nil}

      {:ok, {ty, _}} ->
        with {:ok, ty1} <- whnf(k, book, ty) do
          case Word.kind_of_ty(ty1) do
            {:ok, kx} -> {:ok, kx}
            :error -> {:ok, nil}
          end
        end
    end
  end

  # ⇐-conv: infer, then convert to the expected type.
  # A Bytes is a Slice. The two types do not convert the other way,
  # and neither converts to String or Atom.
  defp infer_conv(k, book, rs, gamma, mode, e, a) do
    with {:ok, {b, u}} <- infer(k, book, rs, gamma, mode, e),
         {:ok, got} <- whnf(k, book, b),
         {:ok, exp} <- whnf(k, book, a) do
      if got == :bytes and exp == :slice do
        {:ok, u}
      else
        with :ok <- conv(k, book, names_of(rs, gamma), b, a), do: {:ok, u}
      end
    end
  end

  defp check_kan(_k, _book, _rs, gamma, _mode, base)
       when base in [:nat, :unit, :empty, :f32ty, {:word, :bool, []}],
       do: {:ok, u0s(length(gamma))}

  defp check_kan(_k, book, rs, gamma, _mode, {:def, n}) do
    if data_name?(book, n),
      do: {:ok, u0s(length(gamma))},
      else:
        {:error,
         "coe requires a Kan fibrant type family, got #{Print.term({:def, n}, names_of(rs, gamma))}"}
  end

  defp check_kan(k, book, rs, gamma, m, {:prod, b, c}) do
    with {:ok, ub} <- check_kan(k, book, rs, gamma, m, b),
         {:ok, uc} <- check_kan(k, book, rs, gamma, m, c),
         do: combine(m, ub, uc)
  end

  defp check_kan(k, book, rs, gamma, m, {:pi, q, b, x, c} = ty) do
    kq = Grade.kernel_qty(q)

    if kq == :erased do
      {:error,
       "coe requires a Kan fibrant type family, got #{Print.term(ty, names_of(rs, gamma))}"}
    else
      copy_ok = if kq == :reuse, do: guard_copy(k, book, b), else: :ok
      rs_x = push_name(ext_rec(rs, false, false), x)
      gamma_x = ext(gamma, kq, b)

      with :ok <- copy_ok,
           {:ok, ub} <- check_kan(k, book, rs, gamma, m, b),
           {:ok, [bc | uc]} <- check_kan(k, book, rs_x, gamma_x, m, c),
           {:ok, bc_tot} <- coe_pi_use(m, kq, bc),
           :ok <- check_bound(m, kq, bc_tot),
           do: combine(m, coe_pi_dom_uses(kq, ub), uc)
    end
  end

  defp check_kan(k, book, rs, gamma, m, {:pathp, j, b, a0, a1}) do
    rs_j = push_name(ext_rec(rs, false, false), j)
    gamma_j = ext(gamma, :reuse, :ivl)

    with {:ok, [bb | ub]} <- check_kan(k, book, rs_j, gamma_j, m, b),
         :ok <- check_bound(m, :reuse, bb),
         {:ok, u0} <- check(k, book, rs, gamma, m, a0, Subst.inst(b, :i0)),
         {:ok, u1} <- check(k, book, rs, gamma, m, a1, Subst.inst(b, :i1)),
         do: combine(m, ub, combine_alt(m, u0, u1))
  end

  defp check_kan(k, book, rs, gamma, m, {:trunc, b}) do
    check_kan(k, book, rs, gamma, m, b)
  end

  defp check_kan(_k, _book, rs, gamma, _mode, a) do
    {:error, "coe requires a Kan fibrant type family, got #{Print.term(a, names_of(rs, gamma))}"}
  end

  # coePi always consumes the Π binder once via `f (coe s r B x)`, so any
  # computational use of that binder in the codomain's PathP endpoints
  # combines with that call use before check_bound.
  defp coe_pi_use(:spec, _kq, _bc), do: {:ok, :u0}
  defp coe_pi_use(_m, :reuse, bc), do: add_use(:uw, bc)
  defp coe_pi_use(_m, _kq, bc), do: add_use(:u1, bc)

  # When coercing across Π (+x : B) → C, coePi passes `coe s r B x` to a
  # reusable parameter of f and substitutes `coeFillDom s B` for uses of x
  # in C. Scaling domain uses by scale_omega mirrors Muro.Env.coePiDomUses
  # (matching reuse_arg_uses on non-Data domains and leaving all-zero Data
  # domain vectors unchanged).
  defp coe_pi_dom_uses(:reuse, ub), do: scale_omega(ub)
  defp coe_pi_dom_uses(_kq, ub), do: ub

  defp conv_or_bdry(k, book, names, u1, u2_fn, v) do
    case conv(k, book, names, u1, v) do
      :ok ->
        :ok

      {:error, msg} ->
        if out_of_fuel?(msg), do: {:error, msg}, else: conv(k, book, names, u2_fn.(), v)
    end
  end

  defp conv_or_bdry2(k, book, names, u1, u2_fn, v1, v2_fn) do
    case conv(k, book, names, u1, v1) do
      :ok ->
        :ok

      {:error, msg} ->
        if out_of_fuel?(msg), do: {:error, msg}, else: conv(k, book, names, u2_fn.(), v2_fn.())
    end
  end

  defp syn_eq_db({:pi, q, a1, _, b1}, {:pi, q, a2, _, b2}),
    do: syn_eq_db(a1, a2) and syn_eq_db(b1, b2)

  defp syn_eq_db({:lam, q, a1, _, b1}, {:lam, q, a2, _, b2}),
    do: syn_eq_db(a1, a2) and syn_eq_db(b1, b2)

  defp syn_eq_db({:pathp, _, a1, l1, r1}, {:pathp, _, a2, l2, r2}),
    do: syn_eq_db(a1, a2) and syn_eq_db(l1, l2) and syn_eq_db(r1, r2)

  defp syn_eq_db({:plam, _, t1}, {:plam, _, t2}), do: syn_eq_db(t1, t2)

  defp syn_eq_db({:coe, r1, s1, _, a1, e1}, {:coe, r2, s2, _, a2, e2}),
    do: syn_eq_db(r1, r2) and syn_eq_db(s1, s2) and syn_eq_db(a1, a2) and syn_eq_db(e1, e2)

  defp syn_eq_db(
         {:hcom, r1, s1, _, a1, x1, _, u01, _, u11, _, c1},
         {:hcom, r2, s2, _, a2, x2, _, u02, _, u12, _, c2}
       ) do
    syn_eq_db(r1, r2) and syn_eq_db(s1, s2) and syn_eq_db(a1, a2) and syn_eq_db(x1, x2) and
      syn_eq_db(u01, u02) and syn_eq_db(u11, u12) and syn_eq_db(c1, c2)
  end

  defp syn_eq_db(t1, t2)
       when is_tuple(t1) and is_tuple(t2) and tuple_size(t1) == tuple_size(t2) do
    Enum.zip(Tuple.to_list(t1), Tuple.to_list(t2))
    |> Enum.all?(fn {x, y} -> syn_eq_db(x, y) end)
  end

  defp syn_eq_db([x | xs], [y | ys]), do: syn_eq_db(x, y) and syn_eq_db(xs, ys)
  defp syn_eq_db(a, b), do: a == b

  # Project neutral path applications `p @ i0 ↦ u0` and `p @ i1 ↦ u1`
  # along an endpoint substitution `tau` (Agda: Check.bdry).
  defp bdry(k, book, gamma_p, tau, u) do
    case u do
      {:var, x} ->
        tau.(x)

      :typ ->
        :typ

      {:pi, q, a, x, b} ->
        {:pi, q, bdry(k, book, gamma_p, tau, a), x,
         bdry(k, book, ext(gamma_p, q, a), Subst.lifts(tau), b)}

      {:lam, q, a, x, b} ->
        {:lam, q, bdry(k, book, gamma_p, tau, a), x,
         bdry(k, book, ext(gamma_p, q, a), Subst.lifts(tau), b)}

      {:app, f, a} ->
        {:app, bdry(k, book, gamma_p, tau, f), bdry(k, book, gamma_p, tau, a)}

      :nat ->
        :nat

      :ze ->
        :ze

      {:nat, n} when is_integer(n) ->
        {:nat, n}

      {:su, v} ->
        {:su, bdry(k, book, gamma_p, tau, v)}

      :unit ->
        :unit

      :one ->
        :one

      :empty ->
        :empty

      {:mdata, e, p, bs} ->
        {:mdata, bdry(k, book, gamma_p, tau, e), Subst.sub(Subst.lifts(tau), p),
         bdry_mdata_bs(k, book, gamma_p, tau, e, bs)}

      {tag, e, p, bs} when tag in [:mwbool, :mopt] ->
        {tag, bdry(k, book, gamma_p, tau, e), Subst.sub(Subst.lifts(tau), p),
         Enum.map(bs, fn {n, ar, b} ->
           {n, ar, bdry(k, book, ext_dummy(gamma_p, ar), Subst.lifts_n(tau, ar), b)}
         end)}

      {:matom, e, p, bs} ->
        {:matom, bdry(k, book, gamma_p, tau, e), Subst.sub(Subst.lifts(tau), p),
         Enum.map(bs, fn {n, b} -> {n, bdry(k, book, gamma_p, tau, b)} end)}

      {:mnat, e, p, z, s} ->
        gamma_n = ext(gamma_p, :affine, :nat)
        tau1 = Subst.lifts(tau)

        {:mnat, bdry(k, book, gamma_p, tau, e), bdry(k, book, gamma_n, tau1, p),
         bdry(k, book, gamma_p, tau, z), bdry(k, book, gamma_n, tau1, s)}

      {:memp, e, p} ->
        {:memp, bdry(k, book, gamma_p, tau, e),
         bdry(k, book, ext(gamma_p, :affine, :empty), Subst.lifts(tau), p)}

      {:munit, e, p, v} ->
        {:munit, bdry(k, book, gamma_p, tau, e),
         bdry(k, book, ext(gamma_p, :affine, :unit), Subst.lifts(tau), p),
         bdry(k, book, gamma_p, tau, v)}

      {:idt, a, x, y} ->
        {:idt, bdry(k, book, gamma_p, tau, a), bdry(k, book, gamma_p, tau, x),
         bdry(k, book, gamma_p, tau, y)}

      :rfl ->
        :rfl

      {:rwt, e, p, v} ->
        {:rwt, bdry(k, book, gamma_p, tau, e), Subst.sub(Subst.lifts(tau), p),
         bdry(k, book, gamma_p, tau, v)}

      {:def, n} ->
        {:def, n}

      {:ann, e, a} ->
        {:ann, bdry(k, book, gamma_p, tau, e), bdry(k, book, gamma_p, tau, a)}

      {:prod, a, b} ->
        {:prod, bdry(k, book, gamma_p, tau, a), bdry(k, book, gamma_p, tau, b)}

      {:pair, a, b} ->
        {:pair, bdry(k, book, gamma_p, tau, a), bdry(k, book, gamma_p, tau, b)}

      {:ucons, s} ->
        {:ucons, bdry(k, book, gamma_p, tau, s)}

      :ivl ->
        :ivl

      :i0 ->
        :i0

      :i1 ->
        :i1

      {:pathp, x, a, a0, a1} ->
        {:pathp, x, bdry(k, book, ext(gamma_p, :reuse, :ivl), Subst.lifts(tau), a),
         bdry(k, book, gamma_p, tau, a0), bdry(k, book, gamma_p, tau, a1)}

      {:plam, x, v} ->
        {:plam, x, bdry(k, book, ext(gamma_p, :reuse, :ivl), Subst.lifts(tau), v)}

      {:papp, p0, r0} ->
        p1 = bdry(k, book, gamma_p, tau, p0)
        r1 = bdry(k, book, gamma_p, tau, r0)

        case whnf(k, book, r1) do
          {:ok, :i0} -> bdry_end(true, k, book, gamma_p, tau, p0, p1, r1)
          {:ok, :i1} -> bdry_end(false, k, book, gamma_p, tau, p0, p1, r1)
          _ -> {:papp, p1, r1}
        end

      {:coe, r0, s0, i, a0, e0} ->
        r1 = bdry(k, book, gamma_p, tau, r0)
        s1 = bdry(k, book, gamma_p, tau, s0)
        a1 = bdry(k, book, ext(gamma_p, :reuse, :ivl), Subst.lifts(tau), a0)
        e1 = bdry(k, book, gamma_p, tau, e0)
        if syn_eq_db(r1, s1), do: e1, else: {:coe, r1, s1, i, a1, e1}

      {:hcom, r0, s0, j, a0, x0, k0, u00, k1, u10, jc, c0} ->
        gamma_i = ext(gamma_p, :reuse, :ivl)
        ltau = Subst.lifts(tau)
        r1 = bdry(k, book, gamma_p, tau, r0)
        s1 = bdry(k, book, gamma_p, tau, s0)
        a1 = bdry(k, book, gamma_i, ltau, a0)
        x1 = bdry(k, book, gamma_p, tau, x0)
        u01 = bdry(k, book, gamma_i, ltau, u00)
        u11 = bdry(k, book, gamma_i, ltau, u10)
        c1 = bdry(k, book, gamma_i, ltau, c0)

        if syn_eq_db(r1, s1) do
          bdry_hcom_sub(k, book, gamma_p, gamma_i, tau, x0, c0, Subst.inst(c1, x1))
        else
          case whnf(k, book, x1) do
            {:ok, :i0} ->
              bdry_hcom_sub(k, book, gamma_p, gamma_i, tau, s0, u00, Subst.inst(u01, s1))

            {:ok, :i1} ->
              bdry_hcom_sub(k, book, gamma_p, gamma_i, tau, s0, u10, Subst.inst(u11, s1))

            _ ->
              {:hcom, r1, s1, j, a1, x1, k0, u01, k1, u11, jc, c1}
          end
        end

      {:trunc, a0} ->
        {:trunc, bdry(k, book, gamma_p, tau, a0)}

      {:tinc, a0} ->
        {:tinc, bdry(k, book, gamma_p, tau, a0)}

      {:tsquash, x0, y0, r0} ->
        x1 = bdry(k, book, gamma_p, tau, x0)
        y1 = bdry(k, book, gamma_p, tau, y0)
        r1 = bdry(k, book, gamma_p, tau, r0)

        case whnf(k, book, r1) do
          {:ok, :i0} -> x1
          {:ok, :i1} -> y1
          _ -> {:tsquash, x1, y1, r1}
        end

      {:trec, a0, b0, h0, f0, e0} ->
        {:trec, bdry(k, book, gamma_p, tau, a0), bdry(k, book, gamma_p, tau, b0),
         bdry(k, book, gamma_p, tau, h0), bdry(k, book, gamma_p, tau, f0),
         bdry(k, book, gamma_p, tau, e0)}

      {:quot, a0, r0} ->
        {:quot, bdry(k, book, gamma_p, tau, a0), bdry(k, book, gamma_p, tau, r0)}

      {:qcls, a0} ->
        {:qcls, bdry(k, book, gamma_p, tau, a0)}

      {:qeq, a0, b0, rel0, r0} ->
        a1 = bdry(k, book, gamma_p, tau, a0)
        b1 = bdry(k, book, gamma_p, tau, b0)
        rel1 = bdry(k, book, gamma_p, tau, rel0)
        r1 = bdry(k, book, gamma_p, tau, r0)

        case whnf(k, book, r1) do
          {:ok, :i0} -> {:qcls, a1}
          {:ok, :i1} -> {:qcls, b1}
          _ -> {:qeq, a1, b1, rel1, r1}
        end

      {:qsquash, p0, q0, r0} ->
        p1 = bdry(k, book, gamma_p, tau, p0)
        q1 = bdry(k, book, gamma_p, tau, q0)
        r1 = bdry(k, book, gamma_p, tau, r0)

        case whnf(k, book, r1) do
          {:ok, :i0} -> p1
          {:ok, :i1} -> q1
          _ -> {:qsquash, p1, q1, r1}
        end

      {:qind, a0, r0, b0, h0, f0, resp0, e0} ->
        {:qind, bdry(k, book, gamma_p, tau, a0), bdry(k, book, gamma_p, tau, r0),
         bdry(k, book, gamma_p, tau, b0), bdry(k, book, gamma_p, tau, h0),
         bdry(k, book, gamma_p, tau, f0), bdry(k, book, gamma_p, tau, resp0),
         bdry(k, book, gamma_p, tau, e0)}

      {:pdiscr, b0, p0} ->
        {:pdiscr, bdry(k, book, gamma_p, tau, b0), bdry(k, book, gamma_p, tau, p0)}

      other ->
        Subst.sub(tau, other)
    end
  end

  defp bdry_hcom_sub(k, book, gamma_p, gamma_i, tau, e0, u0, fallback) do
    case check(k, book, neutral_rec(gamma_p), gamma_p, :spec, e0, :ivl) do
      {:ok, _} -> bdry(k, book, gamma_i, Subst.cons_sigma(Subst.sub(tau, e0), tau), u0)
      _ -> fallback
    end
  end

  defp bdry_end(end0?, k, book, gamma_p, tau, p0, p1, r1) do
    with {:ok, {et, _}} <- infer(k, book, neutral_rec(gamma_p), gamma_p, :spec, p0),
         {:ok, {_a, u0, u1}} <- view_path(k, book, et, []) do
      Subst.sub(tau, if(end0?, do: u0, else: u1))
    else
      _ -> {:papp, p1, r1}
    end
  end

  defp bdry_mdata_bs(k, book, gamma_p, tau, e, bs) do
    with {:ok, ty} <- scrut_ty(book, k, gamma_p, :spec, e),
         {:ok, {d, _dname, params, _idxs}} <- view_data(k, book, ty, []) do
      Enum.map(bs, fn {cname, ar, b} ->
        gamma1 =
          with c when not is_nil(c) <- Enum.find(d.ctors, &(&1.name == cname)),
               {:ok, rest} <- inst_params(k, book, c.type, params) do
            tel_gamma(gamma_p, rest)
          else
            _ -> ext_dummy(gamma_p, ar)
          end

        {cname, ar, bdry(k, book, gamma1, Subst.lifts_n(tau, ar), b)}
      end)
    else
      _ ->
        Enum.map(bs, fn {cname, ar, b} ->
          {cname, ar, bdry(k, book, ext_dummy(gamma_p, ar), Subst.lifts_n(tau, ar), b)}
        end)
    end
  end

  defp ext_dummy(gamma, 0), do: gamma
  defp ext_dummy(gamma, n) when n > 0, do: ext_dummy(ext(gamma, :affine, :unit), n - 1)

  defp byte_ty, do: {:word, {:ty, :u8}, []}
  defp len_ty, do: {:word, {:ty, :u64}, []}
  defp bool_ty, do: {:word, :bool, []}
  defp byte_opt_ty, do: {:word, :opt, [byte_ty()]}
  defp maybe_byte_slice, do: {:app, {:def, "Maybe"}, {:prod, byte_ty(), :slice}}

  defp fold_fun(ty) do
    {:pi, :affine, byte_ty(), "_", {:pi, :affine, :slice, "_", {:pi, :affine, ty, "_", ty}}}
  end

  defp buf_elem_kind(k, book, ty) do
    with {:ok, t1} <- whnf(k, book, ty) do
      case buf_elem_of(t1) do
        {:ok, ek} -> {:ok, ek}
        :error -> {:error, "Buf element type must be U8, U32, U64, or I64"}
      end
    end
  end

  defp view_buf(k, book, ty, op) do
    with {:ok, t1} <- whnf(k, book, ty) do
      case t1 do
        {:bufty, e} ->
          with {:ok, ek} <- buf_elem_kind(k - 1, book, e) do
            {:ok, ek, Word.word_ty(ek)}
          end

        _ ->
          {:error, "#{op} expects a Buf"}
      end
    end
  end

  defp guard_withbuf_result(k, book, r) do
    case is_data(k, book, r) do
      {:ok, true} -> :ok
      {:ok, false} -> {:error, "withBuf result type must be Data (cannot contain a buffer)"}
      {:error, _} = err -> err
    end
  end

  defp withbuf_fun_qty(_k, _book, _rs, _gamma, _m, {:lam, q, _, _, _}) do
    {:ok, if(Grade.kernel_qty(q) in [:affine, :linear], do: q, else: :affine)}
  end

  defp withbuf_fun_qty(k, book, rs, gamma, m, {:ann, t, a}) do
    case whnf(k, book, a) do
      {:ok, {:pi, q, _, _, _}} ->
        {:ok, if(Grade.kernel_qty(q) in [:affine, :linear], do: q, else: :affine)}

      {:error, @out_of_fuel} = err ->
        err

      _ ->
        withbuf_fun_qty(k, book, rs, gamma, m, t)
    end
  end

  defp withbuf_fun_qty(k, book, rs, gamma, m, f) do
    case infer(k, book, rs, gamma, m, f) do
      {:ok, {fty, _fu}} ->
        case whnf(k, book, fty) do
          {:ok, {:pi, q, _, _, _}} ->
            {:ok, if(Grade.kernel_qty(q) in [:affine, :linear], do: q, else: :affine)}

          {:error, @out_of_fuel} = err ->
            err

          _ ->
            {:ok, :affine}
        end

      {:error, @out_of_fuel} = err ->
        err

      {:error, _} ->
        {:ok, :affine}
    end
  end

  defp check_step_captures(_k, _book, _gamma, :spec, _uses), do: :ok

  defp check_step_captures(k, book, gamma, _mode, uses) do
    Enum.zip(gamma, uses)
    |> Enum.reduce_while(:ok, fn
      {{_q, _ty}, :u0}, :ok ->
        {:cont, :ok}

      {{q, ty}, _u}, :ok ->
        if Grade.kernel_qty(q) == :reuse do
          {:cont, :ok}
        else
          case step_capture_data?(k, book, ty) do
            {:ok, true} ->
              {:cont, :ok}

            {:ok, false} ->
              case contains_buf_ty(k, book, ty, MapSet.new()) do
                {:ok, true} ->
                  {:halt,
                   {:error,
                    "cannot capture a buffer inside a repeated step (thread it through the accumulator)"}}

                {:ok, false} ->
                  {:halt,
                   {:error,
                    "cannot capture a non-Data value inside a repeated step (thread it through the accumulator or pass a + reusable value)"}}

                {:error, _} = err ->
                  {:halt, err}
              end

            {:error, _} = err ->
              {:halt, err}
          end
        end
    end)
  end

  defp step_capture_data?(k, book, ty) do
    case is_data(k, book, ty) do
      {:ok, true} ->
        {:ok, true}

      {:ok, false} ->
        case whnf(k, book, ty) do
          {:ok, :atom} -> {:ok, true}
          {:ok, _} -> {:ok, false}
          err -> err
        end

      err ->
        err
    end
  end

  defp contains_buf_ty(0, _book, _ty, _seen), do: {:error, @out_of_fuel}

  defp contains_buf_ty(k, book, ty, seen) do
    with {:ok, t1} <- whnf(k, book, ty) do
      {h, as} = apps(t1)
      k = k - 1

      case h do
        {:bufty, _} ->
          {:ok, true}

        {:prod, a, b} when as == [] ->
          any_buf_ty(k, book, [a, b], seen)

        {:word, :opt, [a]} when as == [] ->
          contains_buf_ty(k, book, a, seen)

        {:nu, f} when as == [] ->
          contains_buf_ty(k, book, f, seen)

        {:def, n} ->
          case lookup_data(book, n) do
            {:ok, d} ->
              np = length(d.params)
              params = Enum.take(as, np)

              case any_buf_ty(k, book, params, seen) do
                {:ok, true} ->
                  {:ok, true}

                {:ok, false} ->
                  if MapSet.member?(seen, n) or length(as) < np do
                    {:ok, false}
                  else
                    ctors_contain_buf(k, book, d.ctors, params, MapSet.put(seen, n))
                  end

                err ->
                  err
              end

            _ ->
              {:ok, false}
          end

        _ ->
          {:ok, false}
      end
    end
  end

  defp any_buf_ty(_k, _book, [], _seen), do: {:ok, false}

  defp any_buf_ty(k, book, [a | as], seen) do
    case contains_buf_ty(k, book, a, seen) do
      {:ok, true} -> {:ok, true}
      {:ok, false} -> any_buf_ty(k, book, as, seen)
      err -> err
    end
  end

  defp ctors_contain_buf(_k, _book, [], _params, _seen), do: {:ok, false}

  defp ctors_contain_buf(k, book, [c | cs], params, seen) do
    case inst_params(k, book, c.type, params) do
      {:ok, rest} ->
        case tel_contains_buf(k, book, rest, seen) do
          {:ok, true} -> {:ok, true}
          {:ok, false} -> ctors_contain_buf(k, book, cs, params, seen)
          err -> err
        end

      {:error, @out_of_fuel} = err ->
        err

      {:error, _} ->
        {:ok, false}
    end
  end

  defp tel_contains_buf(0, _book, _t, _seen), do: {:error, @out_of_fuel}

  defp tel_contains_buf(k, book, t, seen) do
    with {:ok, t1} <- whnf(k, book, t) do
      case t1 do
        {:pi, q, a, _x, b} ->
          if Grade.kernel_qty(q) == :erased do
            tel_contains_buf(k - 1, book, b, seen)
          else
            case contains_buf_ty(k - 1, book, a, seen) do
              {:ok, true} -> {:ok, true}
              {:ok, false} -> tel_contains_buf(k - 1, book, b, seen)
              err -> err
            end
          end

        _ ->
          {:ok, false}
      end
    end
  end

  # -- signature -------------------------------------------------------------

  defp fail_at(d, part, result) do
    case result do
      {:error, e} ->
        loc = err_loc_for(d, part, e)
        {:error, "#{Print.loc_prefix(loc)}#{d.name} #{part}: #{e}"}

      other ->
        _ = Process.delete(@err_term_key)
        other
    end
  end

  defp err_loc_for(d, "body", e) do
    base_loc = Map.get(d, :loc)

    case Process.delete(@err_term_key) do
      {^e, target_app} ->
        case find_arg_loc(Map.get(d, :body), Map.get(d, :body_span), target_app) do
          {:ok, {line, col}} -> merge_loc_file(base_loc, line, col)
          :error -> base_loc
        end

      _ ->
        base_loc
    end
  end

  defp err_loc_for(d, _part, _e) do
    _ = Process.delete(@err_term_key)
    Map.get(d, :loc)
  end

  defp merge_loc_file({file, _, _}, line, col) when is_binary(file), do: {file, line, col}
  defp merge_loc_file(_, line, col), do: {line, col}

  defp find_arg_loc(term, {_, [_, {arg_loc, _}]}, target) when term == target do
    {:ok, arg_loc}
  end

  defp find_arg_loc({:plam, _, t}, {_loc, [_dom_kid, body_kid]}, target) do
    find_arg_loc(t, body_kid, target)
  end

  defp find_arg_loc(term, {_loc, kids}, target) when is_list(kids) do
    children = Ast.db_children(term)

    if length(children) == length(kids) do
      Enum.zip(children, kids)
      |> Enum.find_value(:error, fn {child, kid} ->
        case find_arg_loc(child, kid, target) do
          {:ok, _} = found -> found
          :error -> nil
        end
      end)
    else
      :error
    end
  end

  defp find_arg_loc(_term, _span, _target), do: :error

  @doc """
  Check one definition of a de Bruijn book. `fuel` bounds reduction; running
  out is an error (`out of fuel …`), not a verdict.
  """
  def check_def(book, d, fuel \\ @fuel)

  # The other end is `Muro.Session.dual`. An omitted mark is the named
  # session's mark. A written mark that disagrees is refused. A cycle
  # of duals has no protocol.
  def check_def(book, %{kind: :session, name: name} = d, _fuel) do
    loc = Print.loc_prefix(Map.get(d, :loc))

    with :ok <- Muro.Session.decl_ok(d, book) do
      params = Map.get(d, :params, [])

      # A parameterised declaration is the template. It is opened at a use.
      # `dual` and `seen` still resolve, including a forward `dual`.
      if params != [] and not match?({:dual, _}, d.proto) and
           not match?({:seen, _, _, _}, d.proto) do
        :ok
      else
        case resolve_session(book, name, MapSet.new()) do
          {:ok, session} ->
            case Muro.Session.proto_ok(session.proto, book) do
              :ok -> :ok
              {:error, msg} -> {:error, "#{loc}#{name}: #{msg}"}
            end

          {:error, msg} ->
            {:error, "#{loc}#{name}: #{msg}"}
        end
      end
    else
      {:error, msg} -> {:error, "#{loc}#{name}: #{msg}"}
    end
  end

  # Muro.Session.decide, then `finishes` when the session is `%1`. The
  # evidence an evidence payload owes is decided there.
  # A protocol mismatch is reported before an abandoned linear channel.
  def check_def(book, %{kind: :conform, name: name, session: sname, proc: proc} = d, _fuel) do
    with {:ok, session} <- open_session(book, sname),
         :ok <- session_sits(book, session, proc, Map.get(d, :steps)) do
      :ok
    else
      {:error, at, msg} -> {:error, "#{Print.loc_prefix(at)}#{name}: #{msg}"}
      {:error, msg} -> {:error, "#{Print.loc_prefix(Map.get(d, :loc))}#{name}: #{msg}"}
    end
  end

  # A place is ambient or a node name. The node name is a string.
  def check_def(_book, %{kind: :place}, _fuel), do: :ok

  # A scheme is spec. `fixed` names a place declared in the book.
  def check_def(book, %{kind: :scheme, name: name, scheme: scheme} = d, _fuel) do
    case resolve_scheme(book, scheme) do
      {:ok, _} ->
        :ok

      {:error, msg} ->
        {:error, "#{Print.loc_prefix(Map.get(d, :loc))}#{name}: #{msg}"}
    end
  end

  # Muro.Place.conform. The stated mark is stay or cross. A mark whose
  # boundary disagrees with `bounds` is refused. A move is evidence.
  def check_def(book, %{kind: :move, mark: mark, scheme: sname, place: pname} = d, _fuel) do
    loc = Print.loc_prefix(Map.get(d, :loc))

    with {:ok, scheme} <- fetch_scheme(book, sname),
         {:ok, resolved} <- resolve_scheme(book, scheme.scheme),
         {:ok, placed} <- fetch_place(book, pname) do
      actual = Place.conform(resolved, placed.place)

      if actual == mark do
        :ok
      else
        {:error, "#{loc}expected #{actual}"}
      end
    else
      {:error, msg} -> {:error, "#{loc}#{msg}"}
    end
  end

  # Muro.Located. The endpoint is the session's mark, its protocol, and
  # the scheme. Spec holds that. The scheme's place must resolve.
  def check_def(book, %{kind: :endpoint, name: name, session: sname, scheme: sch} = d, _fuel) do
    loc = Print.loc_prefix(Map.get(d, :loc))

    with {:ok, _} <- open_session(book, sname),
         {:ok, scheme} <- fetch_scheme(book, sch),
         {:ok, _} <- resolve_scheme(book, scheme.scheme) do
      :ok
    else
      {:error, msg} -> {:error, "#{loc}#{name}: #{msg}"}
    end
  end

  # Muro.Located.Sits. The process conforms, and `%1` finishes, before the
  # move is checked. The stated mark is stay or cross. A mark whose
  # boundary disagrees with `Place.conform` is refused. A reading is evidence.
  def check_def(
        book,
        %{kind: :read, name: name, mark: mark, endpoint: ename, place: pname, proc: proc} = d,
        _fuel
      ) do
    loc = Print.loc_prefix(Map.get(d, :loc))

    with {:ok, endpoint} <- fetch_endpoint(book, ename),
         {:ok, session} <- fetch_session(book, endpoint.session),
         {:ok, scheme} <- fetch_scheme(book, endpoint.scheme),
         {:ok, resolved} <- resolve_scheme(book, scheme.scheme),
         {:ok, placed} <- fetch_place(book, pname),
         :ok <- session_sits(book, session, proc, Map.get(d, :steps)),
         :ok <- move_sits(resolved, placed.place, mark) do
      :ok
    else
      {:error, at, msg} -> {:error, "#{Print.loc_prefix(at)}#{name}: #{msg}"}
      {:error, msg} -> {:error, "#{loc}#{name}: #{msg}"}
    end
  end

  # Where a party of a description sits. The description expands, and
  # the place is declared. A party with no session may still sit.
  # A seat is spec.
  def check_def(book, %{kind: :seat, name: name, place: pname, talk: talk} = d, _fuel) do
    loc = Print.loc_prefix(Map.get(d, :loc))

    with {:ok, _} <- resolve_talk_name(book, talk, MapSet.new()),
         {:ok, _} <- fetch_place(book, pname) do
      :ok
    else
      {:error, msg} -> {:error, "#{loc}#{name}: #{msg}"}
    end
  end

  # The boundary is `Place.decide` of the two places. Both seats are
  # that description, and the parties have a session, before the
  # stated mark is checked. The payload stays on the session. Evidence.
  def check_def(
        book,
        %{kind: :link, name: name, mark: mark, left: left, right: right, talk: talk} = d,
        _fuel
      ) do
    loc = Print.loc_prefix(Map.get(d, :loc))

    with {:ok, l} <- fetch_seat(book, left),
         {:ok, r} <- fetch_seat(book, right),
         :ok <- one_description(l.talk, r.talk, talk),
         {:ok, tree} <- resolve_talk_name(book, talk, MapSet.new()),
         {:ok, _} <- Muro.Talk.seen(l.party, r.party, tree),
         {:ok, lp} <- fetch_place(book, l.place),
         {:ok, rp} <- fetch_place(book, r.place),
         :ok <- boundary_sits(lp.place, rp.place, mark) do
      :ok
    else
      {:error, msg} -> {:error, "#{loc}#{name}: #{msg}"}
    end
  end

  # Projection. A choreography is spec. The lines are the binary
  # session of each ordered pair of roles.
  def check_def(book, %{kind: :choreography, name: name} = d, _fuel) do
    case Muro.Choreo.check_decl(d, book) do
      {:ok, lines} ->
        {:choreo, lines}

      {:error, msg} ->
        {:error, "#{Print.loc_prefix(Map.get(d, :loc))}#{name}: #{msg}"}
    end
  end

  # The description expands. A name that refers to itself has no
  # description. A party with no session is refused on the session.
  # A talk is spec.
  def check_def(book, %{kind: :talk, name: name, body: body} = d, _fuel) do
    case expand_talk(book, body, MapSet.new([name])) do
      {:ok, _} ->
        :ok

      {:error, msg} ->
        {:error, "#{Print.loc_prefix(Map.get(d, :loc))}#{name}: #{msg}"}
    end
  end

  # Muro.Meet.decide when no buffer is written. Both names are processes.
  # The protocol of one is the other end of the other, and then the
  # payload types meet. A protocol that is not the other end is reported
  # before a type they do not share. `buffer N` is Muro.Async: the same
  # processes across two queues of that length. Those protocols need not
  # be dual. Each side still has to conform.
  def check_def(book, %{kind: :meet, name: name, left: left, right: right} = d, _fuel) do
    # One entry per book check. A temporal declaration reads the outcome
    # recorded from this call and does not enter here again.
    Muro.Explore.note(:meeting, name)
    loc = Print.loc_prefix(Map.get(d, :loc))

    with {:ok, lp} <- fetch_process(book, left),
         {:ok, rp} <- fetch_process(book, right),
         :ok <- guard_sits(book, lp, left),
         :ok <- guard_sits(book, rp, right),
         {:ok, l} <- process_session(book, lp),
         {:ok, r} <- process_session(book, rp),
         :ok <- Muro.Fail.arms(book, d, lp, rp) do
      case meet_ends(book, l, r, left, right, Map.get(d, :buffer)) do
        {:ok, graph} -> {:graph, name, l.session, graph}
        {:error, msg} -> {:error, "#{loc}#{name}: #{msg}"}
      end
    else
      {:error, msg} -> {:error, "#{loc}#{name}: #{msg}"}
    end
  end

  # Standalone check of one temporal declaration. It checks the named
  # meeting once, then decides the formula. `check_sig/2` does not use
  # this clause: the meeting was already checked, and the declaration
  # reads that recorded outcome. Fuel does not reduce a formula.
  def check_def(book, %{kind: :temporal, meeting: meeting, formula: formula} = d, fuel) do
    case relies_status(book, d) do
      {:error, msg} ->
        temporal_report(d, {:error, msg})

      :ok ->
        case find_family(book, meeting) do
          nil ->
            temporal_report(d, Muro.Temporal.judge(book, d, fuel))

          family ->
            verdict = Muro.Family.judge_formula(book, family, formula)
            temporal_report(d, verdict, family_extra_notes(book, family, d, verdict))
        end
    end
  end

  # Standalone check of one family. `check_sig/2` does not use this
  # clause: the meeting was already checked, and the declaration reads
  # that recorded outcome. The family graph is built for a temporal
  # declaration, not for the family itself.
  def check_def(book, %{kind: :family} = d, fuel) do
    family_report(d, Muro.Family.check_decl(book, d, fuel))
  end

  # A contract is not an evidence term. The closed list decides it.
  def check_def(book, %{kind: :contract} = d, _fuel), do: Muro.Contract.check(book, d)

  # Host representation. No kernel term. `Muro.Repr` is the contract.
  def check_def(book, %{kind: :repr} = d, _fuel), do: Repr.check_entry(book, d)

  def check_def(book, %{kind: :data} = d, fuel), do: check_data(book, d, fuel)

  # Muro.Linear. The function is evidence. A linear endpoint is used
  # once. An affine endpoint is used at most once. The body is not a term.
  def check_def(book, %{kind: :relay} = d, _fuel), do: check_relay(book, d)

  # A list of directed moves is a legal prefix of a session from a
  # position. The message already names the prefix and the move.
  def check_def(book, %{kind: :prefix} = d, _fuel) do
    case Muro.Prefix.judge(book, d) do
      :ok -> :ok
      {:error, msg} -> {:error, msg}
    end
  end

  # An axiom is evidence. It has a type and no body. It does not unfold.
  # A tag other than evidence is refused. A hole in the type is still
  # an unsolved goal.
  def check_def(book, %{kind: :axiom, name: name, mode: mode, type: ty} = d, k) do
    if mode == :evidence do
      with :ok <- fail_at(d, "type", check_ty(k, book, empty_rec(), [], ty)),
           :ok <- fail_at(d, "grade", grade_type(mode, ty)) do
        :ok
      end
    else
      {:error, "#{Print.loc_prefix(Map.get(d, :loc))}#{name}: an axiom is evidence"}
    end
  end

  # An open param is an assumption: the type is checked, and there is no
  # body to unfold. `params: :open` is the only way one reaches this clause.
  def check_def(book, %{kind: :param, mode: mode, type: ty} = d, k) do
    with :ok <- fail_at(d, "type", check_ty(k, book, empty_rec(), [], ty)),
         :ok <- fail_at(d, "type", run_decl(k, book, mode, ty)),
         :ok <- fail_at(d, "grade", grade_type(mode, ty)) do
      :ok
    end
  end

  def check_def(book, %{mode: mode, type: ty, body: body} = d, k) do
    with :ok <- fail_at(d, "type", check_ty(k, book, empty_rec(), [], ty)),
         :ok <- fail_at(d, "type", run_decl(k, book, mode, ty)),
         {:ok, _} <- fail_at(d, "body", check_body(k, book, d)),
         :ok <- fail_at(d, "grade", grade_of(d)),
         :ok <-
           fail_at(
             d,
             "productivity",
             check_nu(k, book, MapSet.put(component(book, d.name), d.name), mode, ty, body)
           ) do
      :ok
    end
  end

  defp family_report(%{name: name} = d, result) do
    loc = Print.loc_prefix(Map.get(d, :loc))

    case result do
      :ok -> {:note, Muro.Family.line(d)}
      {:notes, lines} when is_list(lines) -> {:notes, [Muro.Family.line(d) | lines]}
      {:error, msg} -> {:error, "#{loc}#{name}: #{msg}"}
      {:error, at, msg} -> {:error, "#{Print.loc_prefix(at)}#{name}: #{msg}"}
    end
  end

  defp find_family(book, name) do
    Enum.find(book, &match?(%{kind: :family, name: ^name}, &1))
  end

  defp temporal_report(d, result, extra_notes \\ [])

  defp temporal_report(%{name: name} = d, result, extra_notes) do
    loc = Print.loc_prefix(Map.get(d, :loc))

    case result do
      # The line is the count. For a family that count is the fixed
      # script at one retry: a model hypothesis, not data-independence.
      # The sentence stands beside the count in the manual. A meeting
      # uses this same line, and that count is the proved graph.
      {:ok, n, m} ->
        holds = "temporal #{name}: holds in #{n} reachable states, #{transitions(m)}"
        report_notes(d, holds, extra_notes)

      # `--family-search cone`: the formula held on a smaller model of
      # the family. The line says so, since that count is not the full
      # search.
      {:smaller, n, m} ->
        holds =
          "temporal #{name}: holds in #{n} reachable states of its smaller model, " <>
            transitions(m)

        report_notes(d, holds, extra_notes)

      # Discharged by a proved Agda lemma over the unified family step
      # relation (`agda/Muro/Family/Unified.agda`), for any number of
      # keys and instances, with no family graph search.
      {:lemma, lemma} ->
        holds = "temporal #{name}: holds by the hold rule (#{lemma})"
        report_notes(d, holds, extra_notes)

      # `judge: false`: the formula was walked and not decided, so the
      # check prints no count for it.
      :not_judged ->
        :ok

      {:error, msg} ->
        {:error, "#{loc}#{name}: #{msg}"}
    end
  end

  defp report_notes(%{name: name} = d, holds, extra_notes) do
    relies =
      case Map.get(d, :relies) do
        nil -> []
        entry -> ["#{name}: depends on contract #{Muro.Contract.spell(entry)}"]
      end

    case relies ++ extra_notes do
      [] -> {:note, holds}
      more -> {:notes, [holds | more]}
    end
  end

  defp family_extra_notes(book, family, d, verdict) do
    case verdict do
      {:ok, _, _} ->
        case Muro.Family.instance_count_note(book, family, d) do
          nil -> []
          note -> [note]
        end

      {:smaller, _, _} ->
        case Muro.Family.instance_count_note(book, family, d) do
          nil -> []
          note -> [note]
        end

      _ ->
        []
    end
  end

  # `relies` names a waiver the family declared. A widening mark is not
  # one of those, and a meeting has no contract to rely on. The message
  # has no declaration name: `temporal_report/2` adds it.
  defp relies_status(book, %{meeting: meeting} = d) do
    case Map.get(d, :relies) do
      nil -> :ok
      entry -> relies_declared(book, meeting, entry)
    end
  end

  defp relies_status(_book, _d), do: :ok

  defp relies_declared(book, meeting, entry) do
    case find_family(book, meeting) do
      nil ->
        {:error, "a formula over a meeting does not rely on a contract"}

      family ->
        if Muro.Contract.declared?(book, family.name, entry) do
          :ok
        else
          {:error,
           "assumes contract #{Muro.Contract.spell(entry)}, which #{family.name} does not declare"}
        end
    end
  end

  defp transitions(1), do: "1 transition"
  defp transitions(m) when is_integer(m) and m > 1, do: "#{m} transitions"

  defp meet_ends(book, l, r, _left, _right, nil) do
    with :ok <- other_end(l.proto, r.proto) do
      case Muro.Meet.graph(l.proc, r.proc, book, l.proto, {l.steps, r.steps}) do
        {:ok, graph} -> {:ok, graph}
        {{:error, msg}, _graph} -> {:error, msg}
      end
    end
  end

  defp meet_ends(book, l, r, left, right, k) when is_integer(k) do
    case Muro.Async.recorded(l.proc, r.proc, book, k, left, right, {l.steps, r.steps}) do
      {:ok, graph} -> {:ok, graph}
      {:error, msg, _graph} -> {:error, msg}
    end
  end

  # The meeting is not a second report of a process that already failed.
  defp guard_sits(book, defn, name) do
    case sits_participant(book, defn) do
      :ok -> :ok
      _ -> {:error, "skipped because #{name} does not conform"}
    end
  end

  defp sits_participant(book, %{kind: :conform, session: sname, proc: proc} = d) do
    case open_session(book, sname) do
      {:ok, session} -> session_sits(book, session, proc, Map.get(d, :steps))
      err -> err
    end
  end

  defp sits_participant(book, %{kind: :read, endpoint: ename, proc: proc} = d) do
    with {:ok, endpoint} <- fetch_endpoint(book, ename),
         {:ok, session} <- fetch_session(book, endpoint.session) do
      session_sits(book, session, proc, Map.get(d, :steps))
    end
  end

  # `%1` is Mark lin. An unmarked session, and `%0`, are affine.
  defp linear_session?(session), do: Map.get(session, :mult, :affine) == :linear

  # Conforms, then Ends when the session is `%1`. A protocol mismatch is
  # reported before an abandoned channel. Mirrors `held` and `finished`.
  defp session_sits(book, session, proc, steps) do
    with :ok <- check_proc_vars(proc, MapSet.new(), book, steps),
         :ok <- Muro.Session.proc_ok(proc) do
      case Muro.Session.conform_at(proc, session.proto, book, steps) do
        :ok ->
          if linear_session?(session) and Muro.Session.finishes(proc) == :no do
            {:error, "linear channel abandoned"}
          else
            :ok
          end

        {:error, at, msg} when not is_nil(at) ->
          {:error, at, msg}

        {:error, _at, msg} ->
          {:error, msg}
      end
    end
  end

  # Check that all variables used in a process are bound.
  # A constructor of a declared data type is not a variable.
  defp check_proc_vars(proc, ctx, book, span)

  defp check_proc_vars(:done, _ctx, _book, _span), do: :ok
  defp check_proc_vars(:stop, _ctx, _book, _span), do: :ok

  defp check_proc_vars({:put, _ty, val, p}, ctx, book, span) do
    with :ok <- check_val_vars(val, ctx, book, Muro.Session.step_at(span)),
         do: check_proc_vars(p, ctx, book, Muro.Session.step_down(span, 0))
  end

  defp check_proc_vars({:get, _ty, name, p}, ctx, book, span) do
    # Anonymous binder _ doesn't add to context
    new_ctx = if name == :_, do: ctx, else: MapSet.put(ctx, name)
    check_proc_vars(p, new_ctx, book, Muro.Session.step_down(span, 0))
  end

  defp check_proc_vars({:pick0, p}, ctx, book, span),
    do: check_proc_vars(p, ctx, book, Muro.Session.step_down(span, 0))

  defp check_proc_vars({:pick1, p}, ctx, book, span),
    do: check_proc_vars(p, ctx, book, Muro.Session.step_down(span, 0))

  defp check_proc_vars({:cover, p, q}, ctx, book, span) do
    with :ok <- check_proc_vars(p, ctx, book, Muro.Session.step_down(span, 0)),
         do: check_proc_vars(q, ctx, book, Muro.Session.step_down(span, 1))
  end

  defp check_proc_vars({:iget, name, p, q}, ctx, book, span) do
    ctx1 = if name == :_, do: ctx, else: MapSet.put(ctx, name)

    with :ok <- check_proc_vars(p, ctx1, book, Muro.Session.step_down(span, 0)),
         do: check_proc_vars(q, ctx1, book, Muro.Session.step_down(span, 1))
  end

  # A recursion variable is not a payload. The value context is unchanged.
  defp check_proc_vars({:rec, _name, body}, ctx, book, span),
    do: check_proc_vars(body, ctx, book, Muro.Session.step_down(span, 0))

  defp check_proc_vars({:on_fail, recv, reason, arm}, ctx, book, span) do
    with :ok <- check_proc_vars(recv, ctx, book, span) do
      ctx1 =
        case reason do
          {_ty, name} -> MapSet.put(ctx, name)
          _ -> ctx
        end

      check_proc_vars(arm, ctx1, book, Muro.Session.step_down(span, 0))
    end
  end

  defp check_proc_vars({:call, _name}, _ctx, _book, _span), do: :ok

  # The scrutinee is the value `get` just bound. Each arm is that continuation.
  # A named arm's binders are in scope in its body.
  defp check_proc_vars({:match, name, arms}, ctx, book, span) do
    if MapSet.member?(ctx, name) do
      arms
      |> Enum.with_index()
      |> Enum.reduce_while(:ok, fn {arm, i}, :ok ->
        case check_arm_vars(arm, ctx, book, Muro.Session.step_down(span, i)) do
          :ok -> {:cont, :ok}
          err -> {:halt, err}
        end
      end)
    else
      at_step(span, "match does not cover the received value")
    end
  end

  defp check_arm_vars({:arm, _ctor, binders, body}, ctx, book, span) when is_list(binders) do
    ctx1 = Enum.reduce(binders, ctx, &MapSet.put(&2, &1))
    check_proc_vars(body, ctx1, book, span)
  end

  defp check_arm_vars({:prod, _, _} = arm, ctx, book, span) do
    ctx1 = Enum.reduce(Muro.Session.arm_binders(arm), ctx, &MapSet.put(&2, &1))
    check_proc_vars(body_of(arm), ctx1, book, span)
  end

  defp check_arm_vars(arm, ctx, book, span), do: check_proc_vars(arm, ctx, book, span)

  defp body_of({:prod, _, body}), do: body

  # A bound name is in scope. An unbound name is in scope when it is a
  # constructor. Conformance then decides whether that constructor
  # inhabits the payload.
  defp check_val_vars(val, ctx, book, at)

  defp check_val_vars({:var, name}, ctx, book, at) do
    label = ctor_label(name)

    cond do
      MapSet.member?(ctx, name) -> :ok
      ctor_name?(book, label) -> :ok
      run_def?(book, label) -> :ok
      evidence_def?(book, label) -> at_step(at, "evidence is not a value")
      term_def?(book, label) -> at_step(at, "#{label} is not a run definition")
      true -> at_step(at, "unbound variable #{name}")
    end
  end

  defp check_val_vars({:con, name, args}, ctx, book, at) when is_list(args) do
    cond do
      ctor_name?(book, name) or run_def?(book, name) ->
        Enum.reduce_while(args, :ok, fn arg, :ok ->
          case check_val_vars(arg, ctx, book, at) do
            :ok -> {:cont, :ok}
            err -> {:halt, err}
          end
        end)

      evidence_def?(book, name) ->
        at_step(at, "evidence is not a value")

      term_def?(book, name) ->
        at_step(at, "#{name} is not a run definition")

      true ->
        at_step(at, "unbound variable #{name}")
    end
  end

  defp check_val_vars({:nat, _}, _ctx, _book, _at), do: :ok
  defp check_val_vars(:b0, _ctx, _book, _at), do: :ok
  defp check_val_vars(:b1, _ctx, _book, _at), do: :ok
  defp check_val_vars(:tt, _ctx, _book, _at), do: :ok

  defp check_val_vars({:tup, a, b}, ctx, book, at) do
    with :ok <- check_val_vars(a, ctx, book, at), do: check_val_vars(b, ctx, book, at)
  end

  defp check_val_vars({:rec, fields}, ctx, book, at) when is_list(fields) do
    Enum.reduce_while(fields, :ok, fn {_name, val}, :ok ->
      case check_val_vars(val, ctx, book, at) do
        :ok -> {:cont, :ok}
        err -> {:halt, err}
      end
    end)
  end

  defp check_val_vars({:rep, ix, elem}, ctx, book, at) do
    with :ok <- check_val_vars(ix, ctx, book, at), do: check_val_vars(elem, ctx, book, at)
  end

  defp check_val_vars(_, _ctx, _book, _at), do: :ok

  # `at` is a `{line, col}` of the step, or a span, or nil for the definition.
  defp at_step(%{at: at}, msg), do: at_step(at, msg)

  defp at_step({line, col}, msg) when is_integer(line) and is_integer(col),
    do: {:error, {line, col}, msg}

  defp at_step({file, line, col}, msg) when is_binary(file), do: {:error, {file, line, col}, msg}
  defp at_step(_, msg), do: {:error, msg}

  defp evidence_def?(book, name) do
    Enum.any?(book, fn d ->
      Map.get(d, :name) == name and Map.get(d, :mode) == :evidence and term_def?(d)
    end)
  end

  defp ctor_label(name) when is_atom(name), do: Atom.to_string(name)
  defp ctor_label(name) when is_binary(name), do: name
  defp ctor_label(_), do: ""

  # The boundary is `Place.conform`. The payload stays on the session.
  defp move_sits(scheme, place, mark) do
    actual = Place.conform(scheme, place)

    if actual == mark do
      :ok
    else
      {:error, "expected #{actual}"}
    end
  end

  # Ground the declared sessions, then `Muro.Linear.check`. A closed
  # endpoint function is its declared type. Its body is not unfolded.
  defp check_relay(book, %{name: name, type: ty, body: body} = d) do
    loc = Print.loc_prefix(Map.get(d, :loc))

    with {:ok, protos} <- session_protos(book),
         relays = relay_types(book, protos),
         {:ok, ty} <- Muro.Linear.ground_ty(protos, ty),
         {:ok, body} <- Muro.Linear.ground_tm(protos, body),
         :ok <- Muro.Linear.check(relays, ty, body) do
      :ok
    else
      {:error, msg} -> {:error, "#{loc}#{name}: #{msg}"}
    end
  end

  defp session_protos(book) do
    Enum.reduce_while(book, {:ok, %{}}, fn
      %{kind: :session, name: name} = s, {:ok, acc} ->
        if Map.get(s, :params, []) != [] do
          {:cont, {:ok, Map.put(acc, name, :arity)}}
        else
          case fetch_session(book, name) do
            {:ok, %{proto: proto}} -> {:cont, {:ok, Map.put(acc, name, proto)}}
            {:error, msg} -> {:halt, {:error, msg}}
          end
        end

      _, acc ->
        {:cont, acc}
    end)
  end

  defp relay_types(book, protos) do
    Enum.flat_map(book, fn
      %{kind: :relay, name: name, type: ty} ->
        case Muro.Linear.ground_ty(protos, ty) do
          {:ok, gty} -> [{name, gty}]
          _ -> []
        end

      _ ->
        []
    end)
  end

  defp fetch_session(book, name), do: resolve_session(book, name, MapSet.new())

  # Walk `dual` to a protocol. The mark of an omitted dual is the mark
  # at the end of that walk. `dual (dual S)` is `S`. A `seen` session is
  # the protocol one party has with another in the description. Its mark
  # is the mark written on the session. The talk cycle is its own set.
  defp resolve_session(book, name, seen) do
    if MapSet.member?(seen, name) do
      {:error, "dual cycle"}
    else
      case Enum.find(book, &(Map.get(&1, :kind) == :session and &1.name == name)) do
        nil ->
          {:error, "unknown session #{name}"}

        %{proto: {:dual, other}} = s ->
          with {:ok, base} <- resolve_dual_target(book, other, MapSet.put(seen, name)),
               {:ok, mark} <- agreed_mark(s.mult, base.mult) do
            {:ok, %{s | proto: Muro.Session.dual(base.proto), mult: mark, params: []}}
          end

        %{proto: {:seen, p, q, talk}} = s ->
          resolve_seen(book, s, p, q, talk)

        s ->
          cond do
            Map.get(s, :params, []) != [] ->
              {:error, "wrong number of session arguments"}

            true ->
              case Muro.Session.elaborate(s, book) do
                {:ok, proto} -> {:ok, %{s | proto: proto}}
                {:error, _} = err -> err
              end
          end
      end
    end
  end

  # `dual ping` may name a later session. `dual (stream 0)` opens that call.
  # A `seen` name is a talk, or a choreography. The error stays
  # `unknown talk` when it is neither, which is the message a missing
  # description already had.
  defp resolve_seen(book, session, p, q, name) do
    cond do
      Enum.any?(book, &(Map.get(&1, :kind) == :talk and &1.name == name)) ->
        with {:ok, tree} <- resolve_talk_name(book, name, MapSet.new()),
             {:ok, proto} <- Muro.Talk.seen(p, q, tree) do
          {:ok, %{session | proto: proto}}
        end

      Enum.any?(book, &(Map.get(&1, :kind) == :choreography and &1.name == name)) ->
        %{roles: roles, body: body} =
          Enum.find(book, &(Map.get(&1, :kind) == :choreography and &1.name == name))

        case Muro.Choreo.session(roles, body, p, q, book) do
          {:ok, proto} -> {:ok, %{session | proto: proto}}
          {:error, msg} -> {:error, msg}
        end

      true ->
        {:error, "unknown talk #{name}"}
    end
  end

  defp resolve_dual_target(book, name, seen) when is_binary(name) do
    resolve_session(book, name, seen)
  end

  defp resolve_dual_target(book, {:sess, name, args}, _seen) do
    Muro.Session.open_applied(book, name, args)
  end

  defp resolve_dual_target(_book, _, _), do: {:error, "unknown session"}

  @doc false
  def open_session(book, name) when is_binary(name),
    do: resolve_session(book, name, MapSet.new())

  def open_session(book, {:sess, name, args}) do
    Muro.Session.open_applied(book, name, args)
  end

  def open_session(_book, _other), do: {:error, "unknown session"}

  # Names expand before `seen`. Two names of one body are one description.
  # The stack is the talks currently being expanded, not the dual walk.
  defp resolve_talk_name(book, name, stack) do
    if MapSet.member?(stack, name) do
      {:error, "talk cycle"}
    else
      case Enum.find(book, &(Map.get(&1, :kind) == :talk and &1.name == name)) do
        nil ->
          {:error, "unknown talk #{name}"}

        %{body: body} ->
          expand_talk(book, body, MapSet.put(stack, name))
      end
    end
  end

  defp expand_talk(_book, :over, _stack), do: {:ok, :over}

  # `say` names one payload type and one continuation. `offer` still
  # has two arms. A name expands to the tree it stands for.
  # The payload is a session payload. A declared data type takes as
  # many arguments as its declaration has parameters.
  defp expand_talk(book, {:say, a, b, ty, t}, stack) do
    with :ok <- Muro.Session.proto_ok({:send, ty, :end}, book),
         {:ok, u} <- expand_talk(book, t, stack) do
      {:ok, {:say, a, b, ty, u}}
    end
  end

  defp expand_talk(book, {:offer, a, b, t0, t1}, stack) do
    with {:ok, u0} <- expand_talk(book, t0, stack),
         {:ok, u1} <- expand_talk(book, t1, stack) do
      {:ok, {:offer, a, b, u0, u1}}
    end
  end

  defp expand_talk(book, {:ref, name}, stack), do: resolve_talk_name(book, name, stack)

  defp agreed_mark(:inherit, mark), do: {:ok, mark}
  defp agreed_mark(mark, mark), do: {:ok, mark}
  defp agreed_mark(_stated, actual), do: {:error, "expected #{show_mark(actual)}"}

  defp show_mark(:linear), do: "%1"
  defp show_mark(:affine), do: "%0"

  # One direction is enough: `dual` is an involution.
  # The first step where the right protocol is not that dual is the refusal.
  defp other_end(proto, other), do: ends_walk(proto, other, [])

  defp ends_walk(left, right, path) do
    if right == Muro.Session.dual(left) do
      :ok
    else
      case peel_ends(left, right) do
        {:one, label, l, r} ->
          ends_walk(l, r, path ++ [label])

        {:two, label, l0, r0, l1, r1} ->
          case ends_walk(l0, r0, path ++ [label, "arm b0"]) do
            :ok -> ends_walk(l1, r1, path ++ [label, "arm b1"])
            err -> err
          end

        {:many, label, pairs} ->
          Enum.reduce_while(pairs, :ok, fn {arm, l, r}, :ok ->
            case ends_walk(l, r, path ++ [label, "arm #{arm}"]) do
              :ok -> {:cont, :ok}
              err -> {:halt, err}
            end
          end)

        :diff ->
          {:error, proto_diverged(left, right, path)}
      end
    end
  end

  defp proto_diverged(left, right, path) do
    where = if path == [], do: "", else: " after " <> Enum.join(path, ", ")

    "diverged#{where}: left: #{Muro.Session.step_proto(left)}; right: #{Muro.Session.step_proto(right)}; protocol: #{Muro.Session.show_proto(left)}"
  end

  defp peel_ends({:send, a, s}, {:recv, a, t}), do: {:one, "send #{pay_atom(a)}", s, t}
  defp peel_ends({:recv, a, s}, {:send, a, t}), do: {:one, "recv #{pay_atom(a)}", s, t}

  defp peel_ends({:dsend, x, a, {:case, sl, arms}}, {:drecv, x, a, {:case, sr, arms2}}) do
    peel_case("send", x, a, sl, sr, arms, arms2)
  end

  defp peel_ends({:drecv, x, a, {:case, sl, arms}}, {:dsend, x, a, {:case, sr, arms2}}) do
    peel_case("recv", x, a, sl, sr, arms, arms2)
  end

  defp peel_ends({:dsend, x, a, s}, {:drecv, x, a, t}), do: {:one, dep_label("send", x, a), s, t}
  defp peel_ends({:drecv, x, a, s}, {:dsend, x, a, t}), do: {:one, dep_label("recv", x, a), s, t}
  defp peel_ends({:esend, x, e, s}, {:erecv, x, e, t}), do: {:one, ev_label("send", x, e), s, t}
  defp peel_ends({:erecv, x, e, s}, {:esend, x, e, t}), do: {:one, ev_label("recv", x, e), s, t}

  defp peel_ends({:choose, s, t}, {:branch, u, v}), do: {:two, "choose", s, u, t, v}
  defp peel_ends({:branch, s, t}, {:choose, u, v}), do: {:two, "branch", s, u, t, v}

  defp peel_ends({:isend, x, s, t}, {:irecv, x, u, v}),
    do: {:two, "send (#{x} : Bit)", s, u, t, v}

  defp peel_ends({:irecv, x, s, t}, {:isend, x, u, v}),
    do: {:two, "recv (#{x} : Bit)", s, u, t, v}

  defp peel_ends({:rec, x, s}, {:rec, x, t}), do: {:one, "rec #{x}", s, t}
  defp peel_ends(_, _), do: :diff

  defp peel_case(dir, x, a, sl, sr, arms, arms2) do
    left = Enum.map(arms, fn {c, s} -> {c, s} end)
    right = Enum.map(arms2, fn {c, s} -> {c, s} end)

    if sl == sr and Enum.map(left, &elem(&1, 0)) == Enum.map(right, &elem(&1, 0)) do
      pairs =
        Enum.zip(left, right)
        |> Enum.map(fn {{c, s}, {_c, t}} -> {c, s, t} end)

      {:many, dep_label(dir, x, a), pairs}
    else
      :diff
    end
  end

  defp pay_atom(ty),
    do: Muro.Session.step_proto({:send, ty, :end}) |> String.replace_prefix("send ", "")

  defp dep_label(dir, x, a), do: "#{dir} (#{x} : #{pay_atom(a)})"

  defp ev_label(dir, x, e),
    do: Muro.Session.step_proto({if(dir == "send", do: :esend, else: :erecv), x, e, :end})

  defp fetch_process(book, name) do
    case Enum.find(book, &(Map.get(&1, :kind) in [:conform, :read] and &1.name == name)) do
      nil -> {:error, "unknown process #{name}"}
      p -> {:ok, p}
    end
  end

  defp process_session(book, %{kind: :conform, name: name, session: sname, proc: proc} = d) do
    with {:ok, session} <- open_session(book, sname) do
      {:ok,
       %{
         name: name,
         proc: proc,
         proto: session.proto,
         steps: Map.get(d, :steps),
         session: session.name
       }}
    end
  end

  defp process_session(book, %{kind: :read, name: name, endpoint: ename, proc: proc} = d) do
    with {:ok, endpoint} <- fetch_endpoint(book, ename),
         {:ok, session} <- open_session(book, endpoint.session) do
      {:ok,
       %{
         name: name,
         proc: proc,
         proto: session.proto,
         steps: Map.get(d, :steps),
         session: session.name
       }}
    end
  end

  defp fetch_endpoint(book, name) do
    case Enum.find(book, &(Map.get(&1, :kind) == :endpoint and &1.name == name)) do
      nil -> {:error, "unknown endpoint #{name}"}
      e -> {:ok, e}
    end
  end

  defp fetch_place(book, name) do
    case Enum.find(book, &(Map.get(&1, :kind) == :place and &1.name == name)) do
      nil -> {:error, "unknown place #{name}"}
      p -> {:ok, p}
    end
  end

  defp fetch_seat(book, name) do
    case Enum.find(book, &(Map.get(&1, :kind) == :seat and &1.name == name)) do
      nil -> {:error, "unknown seat #{name}"}
      s -> {:ok, s}
    end
  end

  # Both seats are the description the link names.
  defp one_description(talk, talk, talk), do: :ok
  defp one_description(_left, _right, _talk), do: {:error, "expected one description"}

  # `decide` of the two places. The same place stays. Two places cross once.
  defp boundary_sits(p, q, mark) do
    actual = Place.decide(p, q)

    if actual == mark do
      :ok
    else
      {:error, "expected #{actual}"}
    end
  end

  defp fetch_scheme(book, name) do
    case Enum.find(book, &(Map.get(&1, :kind) == :scheme and &1.name == name)) do
      nil -> {:error, "unknown scheme #{name}"}
      s -> {:ok, s}
    end
  end

  defp resolve_scheme(_book, :any), do: {:ok, :any}

  defp resolve_scheme(book, {:fixed, pname}) do
    case fetch_place(book, pname) do
      {:ok, %{place: p}} -> {:ok, {:fixed, p}}
      {:error, _} = err -> err
    end
  end

  # A run definition has a run type, used or not (Agda: runDecl).
  defp run_decl(k, book, :run, ty) do
    case run_ty(k, book, ty) do
      {:ok, true} -> :ok
      {:ok, false} -> {:error, "no promotion: a run definition has a spec type"}
      err -> err
    end
  end

  defp run_decl(_k, _book, _mode, _ty), do: :ok

  # Run, evidence, and spec definitions that reach each other are one
  # block and descend on one shared argument (Agda: component).
  defp rec_mode?(mode), do: mode in [:run, :evidence, :spec]

  # A session, a conformance, a place, a scheme, a move, an endpoint, a
  # reading, a meeting, a description, a repr, a seat, and a link have a
  # mode and no term, so they are outside the descent block.
  defp rec_names(book) do
    for %{mode: mode, name: name} = d <- book,
        rec_mode?(mode),
        Map.get(d, :kind) not in [
          :session,
          :conform,
          :place,
          :scheme,
          :move,
          :endpoint,
          :read,
          :meet,
          :temporal,
          :family,
          :contract,
          :talk,
          :choreography,
          :repr,
          :seat,
          :link,
          :relay,
          :param,
          :axiom,
          :prefix
        ],
        do: name
  end

  defp mentions(t), do: mentions(t, []) |> Enum.uniq()

  defp mentions({:def, n}, acc), do: [n | acc]
  defp mentions({:app, f, a}, acc), do: mentions(a, mentions(f, acc))
  defp mentions({:pi, _, a, _, b}, acc), do: mentions(b, mentions(a, acc))
  defp mentions({:lam, _, a, _, t}, acc), do: mentions(t, mentions(a, acc))
  defp mentions({:su, t}, acc), do: mentions(t, acc)
  defp mentions({:prod, a, b}, acc), do: mentions(b, mentions(a, acc))
  defp mentions({:pair, a, b}, acc), do: mentions(b, mentions(a, acc))
  defp mentions({:letp, e, t}, acc), do: mentions(t, mentions(e, acc))
  defp mentions({:unf, s, f}, acc), do: mentions(f, mentions(s, acc))
  defp mentions({:ucons, s}, acc), do: mentions(s, acc)
  defp mentions({:nu, f}, acc), do: mentions(f, acc)
  defp mentions({:bisim, s, t}, acc), do: mentions(t, mentions(s, acc))
  defp mentions({:ann, e, a}, acc), do: mentions(a, mentions(e, acc))
  defp mentions({:idt, a, x, y}, acc), do: mentions(y, mentions(x, mentions(a, acc)))
  defp mentions({:rwt, e, p, t}, acc), do: mentions(t, mentions(p, mentions(e, acc)))
  defp mentions({:pathp, _, a, x, y}, acc), do: mentions(y, mentions(x, mentions(a, acc)))
  defp mentions({:plam, _, t}, acc), do: mentions(t, acc)
  defp mentions({:papp, p, r}, acc), do: mentions(r, mentions(p, acc))

  defp mentions({:coe, r, s, _, a, e}, acc),
    do: mentions(e, mentions(a, mentions(s, mentions(r, acc))))

  defp mentions({:hcom, r, s, _, a, x, _, u0, _, u1, _, c}, acc) do
    mentions(
      c,
      mentions(u1, mentions(u0, mentions(x, mentions(a, mentions(s, mentions(r, acc))))))
    )
  end

  defp mentions({:trunc, a}, acc), do: mentions(a, acc)
  defp mentions({:tinc, a}, acc), do: mentions(a, acc)
  defp mentions({:tsquash, x, y, r}, acc), do: mentions(r, mentions(y, mentions(x, acc)))

  defp mentions({:trec, a, b, h, f, e}, acc) do
    mentions(e, mentions(f, mentions(h, mentions(b, mentions(a, acc)))))
  end

  defp mentions({:quot, a, r}, acc), do: mentions(r, mentions(a, acc))
  defp mentions({:qcls, a}, acc), do: mentions(a, acc)

  defp mentions({:qeq, a, b, rel, r}, acc),
    do: mentions(r, mentions(rel, mentions(b, mentions(a, acc))))

  defp mentions({:qsquash, p, q, r}, acc), do: mentions(r, mentions(q, mentions(p, acc)))

  defp mentions({:qind, a, r, b, h, f, resp, e}, acc) do
    mentions(
      e,
      mentions(resp, mentions(f, mentions(h, mentions(b, mentions(r, mentions(a, acc))))))
    )
  end

  defp mentions({:pdiscr, b, p}, acc), do: mentions(p, mentions(b, acc))

  defp mentions({:tensor, d, s}, acc), do: mentions(s, mentions(d, acc))
  defp mentions({:addi, x, y}, acc), do: mentions(y, mentions(x, acc))
  defp mentions({:muli, x, y}, acc), do: mentions(y, mentions(x, acc))
  defp mentions({:addt, t, u}, acc), do: mentions(u, mentions(t, acc))
  defp mentions({:toi64, t}, acc), do: mentions(t, acc)
  defp mentions({:packi, x, y}, acc), do: mentions(y, mentions(x, acc))

  defp mentions({:word, _, args}, acc),
    do: Enum.reduce(args, acc, fn t, acc -> mentions(t, acc) end)

  defp mentions({:f32, _, args}, acc),
    do: Enum.reduce(args, acc, fn t, acc -> mentions(t, acc) end)

  defp mentions({:scat, a, b}, acc), do: mentions(b, mentions(a, acc))
  defp mentions({:slen, a}, acc), do: mentions(a, acc)
  defp mentions({:seq, a, b}, acc), do: mentions(b, mentions(a, acc))
  defp mentions({:bcat, a, b}, acc), do: mentions(b, mentions(a, acc))
  defp mentions({:blen, a}, acc), do: mentions(a, acc)
  defp mentions({:beq, a, b}, acc), do: mentions(b, mentions(a, acc))
  defp mentions({:xlen, a}, acc), do: mentions(a, acc)
  defp mentions({:xeq, a, b}, acc), do: mentions(b, mentions(a, acc))
  defp mentions({:bget, a, b}, acc), do: mentions(b, mentions(a, acc))
  defp mentions({:aget, a, b}, acc), do: mentions(b, mentions(a, acc))
  defp mentions({:btil, a, b}, acc), do: mentions(b, mentions(a, acc))
  defp mentions({:baft, a, b}, acc), do: mentions(b, mentions(a, acc))
  defp mentions({:bunc, a}, acc), do: mentions(a, acc)
  defp mentions({:sbytes, a}, acc), do: mentions(a, acc)
  defp mentions({:bsub, a, b, c}, acc), do: mentions(c, mentions(b, mentions(a, acc)))

  defp mentions({tag, ty, z, f, s}, acc) when tag in [:bfold, :afold],
    do: mentions(s, mentions(f, mentions(z, mentions(ty, acc))))

  defp mentions({:bufty, e}, acc), do: mentions(e, acc)

  defp mentions({:withbuf, e, n, i, r, f}, acc),
    do: mentions(f, mentions(r, mentions(i, mentions(n, mentions(e, acc)))))

  defp mentions({:buflen, b}, acc), do: mentions(b, acc)
  defp mentions({:bufget, b, i}, acc), do: mentions(i, mentions(b, acc))
  defp mentions({:bufset, b, i, v}, acc), do: mentions(v, mentions(i, mentions(b, acc)))
  defp mentions({:bufswap, b, i, v}, acc), do: mentions(v, mentions(i, mentions(b, acc)))

  defp mentions({:matom, e, p, bs}, acc) do
    acc = mentions(p, mentions(e, acc))
    Enum.reduce(bs, acc, fn {_, b}, acc -> mentions(b, acc) end)
  end

  defp mentions({:mdata, e, p, bs}, acc) do
    acc = mentions(p, mentions(e, acc))
    Enum.reduce(bs, acc, fn {_, _, b}, acc -> mentions(b, acc) end)
  end

  defp mentions({tag, e, p, bs}, acc) when tag in [:mwbool, :mopt] do
    acc = mentions(p, mentions(e, acc))
    Enum.reduce(bs, acc, fn {_, _, b}, acc -> mentions(b, acc) end)
  end

  defp mentions({:mnat, e, p, z, s}, acc),
    do: mentions(s, mentions(z, mentions(p, mentions(e, acc))))

  defp mentions({:memp, e, p}, acc), do: mentions(p, mentions(e, acc))

  defp mentions({:munit, e, p, u}, acc), do: mentions(u, mentions(p, mentions(e, acc)))

  defp mentions(_, acc), do: acc

  # The descent block is the strongly connected component of `name` in
  # the call graph: j is in it when `name` reaches j and j reaches `name`.
  # Kosaraju builds every component in one walk. A path-visited search
  # re-explores every route through a dag, so a run that only calls a wide
  # chain still spent seconds deciding that its block is itself.
  @comp_key {__MODULE__, :components}

  defp component(book, name) do
    map =
      case Process.get(@comp_key) do
        {:for, ^book, map} ->
          map

        _ ->
          map = scc_map(book)
          Process.put(@comp_key, {:for, book, map})
          map
      end

    Map.get(map, name, MapSet.new())
  end

  defp scc_map(book) do
    names = Enum.uniq(rec_names(book))
    edges = call_edges(book, names)

    Enum.reduce(kosaraju(names, edges), %{}, fn comp, acc ->
      set = MapSet.new(comp)
      Enum.reduce(comp, acc, &Map.put(&2, &1, set))
    end)
  end

  @doc false
  def descent_block(book, name) when is_list(book), do: component(book, name)

  # The previous path-visited search, for tests. It is the same
  # mutual-reachability set, and it is not used by the checker.
  @doc false
  def descent_block_by_paths(book, name) when is_list(book) do
    names = Enum.uniq(rec_names(book))
    edges = call_edges(book, names)

    names
    |> Enum.filter(fn j -> path_reaches?(edges, name, j) and path_reaches?(edges, j, name) end)
    |> MapSet.new()
  end

  defp path_reaches?(edges, src, tgt), do: path_walk(edges, src, tgt, MapSet.new())

  defp path_walk(_edges, cur, tgt, _vis) when cur == tgt, do: true

  defp path_walk(edges, cur, tgt, vis) do
    if MapSet.member?(vis, cur) do
      false
    else
      vis = MapSet.put(vis, cur)
      Enum.any?(Map.get(edges, cur, []), &path_walk(edges, &1, tgt, vis))
    end
  end

  # The first rec-mode entry of a name, as `Enum.find` on the book.
  # A later entry with the same name is not the callee body.
  defp call_edges(book, names) do
    set = MapSet.new(names)

    first =
      Enum.reduce(book, %{}, fn d, acc ->
        name = d[:name]

        if name != nil and rec_mode?(d[:mode]) and not Map.has_key?(acc, name) do
          Map.put(acc, name, d)
        else
          acc
        end
      end)

    Map.new(names, fn n ->
      callees =
        case Map.get(first, n) do
          nil ->
            []

          d ->
            d
            |> Map.get(:body)
            |> mentions()
            |> Enum.filter(&MapSet.member?(set, &1))
        end

      {n, callees}
    end)
  end

  # Decreasing finish time, then one transpose walk per component.
  defp kosaraju(names, edges) do
    rev = reverse_edges(names, edges)

    {order, _vis} =
      Enum.reduce(names, {[], MapSet.new()}, fn n, {ord, vis} ->
        if MapSet.member?(vis, n), do: {ord, vis}, else: finish_from(n, edges, ord, vis)
      end)

    {_vis, comps} =
      Enum.reduce(order, {MapSet.new(), []}, fn n, {vis, acc} ->
        if MapSet.member?(vis, n) do
          {vis, acc}
        else
          {comp, vis} = assign_from(n, rev, vis)
          {vis, [comp | acc]}
        end
      end)

    comps
  end

  defp reverse_edges(names, edges) do
    empty = Map.new(names, &{&1, []})

    Enum.reduce(edges, empty, fn {n, cs}, rev ->
      Enum.reduce(cs, rev, fn c, rev -> Map.update!(rev, c, &[n | &1]) end)
    end)
  end

  defp finish_from(start, edges, ord, vis) do
    finish([{:enter, start}], edges, ord, vis)
  end

  defp finish([], _edges, ord, vis), do: {ord, vis}

  defp finish([{:exit, n} | stack], edges, ord, vis),
    do: finish(stack, edges, [n | ord], vis)

  defp finish([{:enter, n} | stack], edges, ord, vis) do
    if MapSet.member?(vis, n) do
      finish(stack, edges, ord, vis)
    else
      vis = MapSet.put(vis, n)
      kids = for m <- Map.get(edges, n, []), do: {:enter, m}
      finish(kids ++ [{:exit, n} | stack], edges, ord, vis)
    end
  end

  defp assign_from(start, rev, vis), do: assign([start], rev, vis, [])

  defp assign([], _rev, vis, comp), do: {comp, vis}

  defp assign([n | stack], rev, vis, comp) do
    if MapSet.member?(vis, n) do
      assign(stack, rev, vis, comp)
    else
      vis = MapSet.put(vis, n)
      assign(Map.get(rev, n, []) ++ stack, rev, vis, [n | comp])
    end
  end

  # The candidate assignments of the block: a non-erased position for each
  # member, members in book order, the first member's choice first. Empty
  # when a member has none (Agda: sharedArgs, choices).
  defp shared_positions(book, block) do
    case block_members(book, block) do
      [] -> []
      members -> members |> Enum.map(&{&1.name, arg_positions(&1.type, 0)}) |> choices()
    end
  end

  defp choices([]), do: [%{}]

  defp choices([{name, ps} | rest]) do
    tails = choices(rest)
    for p <- ps, t <- tails, do: Map.put(t, name, p)
  end

  # Last index of each name, which is what `Map.new` kept when the same
  # name occurred twice. A name the block does not mention is absent.
  defp book_order(book, block) do
    order = book_facts(book).order

    Enum.reduce(block, %{}, fn name, acc ->
      case Map.fetch(order, name) do
        {:ok, i} -> Map.put(acc, name, i)
        :error -> acc
      end
    end)
  end

  # `check_body` asks for the block's members on every definition. The
  # index is one walk of the book. Filtering the book each time was
  # quadratic in the number of definitions.
  @facts_key {__MODULE__, :book_facts}

  defp book_facts(book) do
    case Process.get(@facts_key) do
      {:for, ^book, facts} ->
        facts

      _ ->
        facts = build_book_facts(book)
        Process.put(@facts_key, {:for, book, facts})
        facts
    end
  end

  defp build_book_facts(book) do
    {order, recs} =
      Enum.reduce(Enum.with_index(book), {%{}, %{}}, fn {d, i}, {order, recs} ->
        name = d[:name]

        order = if name == nil, do: order, else: Map.put(order, name, i)

        recs =
          if name != nil and rec_mode?(d[:mode]) do
            Map.update(recs, name, [{i, d}], &[{i, d} | &1])
          else
            recs
          end

        {order, recs}
      end)

    recs = Map.new(recs, fn {name, xs} -> {name, Enum.reverse(xs)} end)
    %{order: order, recs: recs}
  end

  # Rec-mode entries of the block, in book order. The same entries
  # `Enum.filter` of the book returned.
  defp block_members(book, block) do
    recs = book_facts(book).recs

    block
    |> Enum.flat_map(fn name -> Map.get(recs, name, []) end)
    |> Enum.sort_by(&elem(&1, 0))
    |> Enum.map(&elem(&1, 1))
  end

  defp all_ok?(k, book, block, order, poss) do
    Enum.all?(block_members(book, block), fn d ->
      match?(
        {:ok, _},
        check_at_rec(k, book, def_rec(d.name, poss, block, order), [], d.mode, d.body, d.type)
      )
    end)
  end

  defp find_pos(_k, _book, _block, _order, []), do: nil

  defp find_pos(k, book, block, order, [poss | rest]) do
    if all_ok?(k, book, block, order, poss),
      do: poss,
      else: find_pos(k, book, block, order, rest)
  end

  defp mutual_block?(block), do: MapSet.size(block) > 1

  defp choose_positions(k, book, block, order, pss) do
    case find_pos(k, book, block, order, pss) do
      nil -> if mutual_block?(block), do: [], else: pss
      poss -> [poss]
    end
  end

  # No assignment works for a block of two or more. The first candidate is
  # checked so its error is the one reported. A success there is still an
  # error: that member passed under an assignment another member fails
  # (Agda: refuseShared).
  defp refuse_shared(at, [poss | _]) do
    case at.(poss) do
      {:error, msg} -> {:error, msg}
      {:ok, _} -> {:error, @no_descent}
    end
  end

  defp singleton_member?(book, block, d) do
    case block_members(book, block) do
      [member] -> member == d
      _ -> false
    end
  end

  # The body is checked under the first assignment that works for the
  # whole block. A single definition keeps its later candidates, and the
  # first failure is the one reported. A block of two or more with no such
  # assignment is refused. A definition with no self-call passes the first
  # attempt. The assignment only affects the descent check, so a type
  # error is the same for every one (Agda: checkBody). Spec descends on
  # the same positions as run and evidence.
  defp check_body(k, book, %{name: name, mode: mode, type: ty, body: body} = d) do
    _ = Process.delete(@err_term_key)
    block = if(rec_mode?(mode), do: component(book, name), else: MapSet.new([name]))
    order = book_order(book, block)

    shared =
      if rec_mode?(mode),
        do: shared_positions(book, block),
        else: Enum.map(arg_positions(ty, 0), &%{name => &1})

    # For a unique non-mutual definition, `choose_positions/5` checks `d`
    # with the exact same `check_at_rec/7` calls that the `at`/`retry_body`
    # loop below makes, discarding the result only to re-run it. Skip that
    # duplicate pass while keeping shared-assignment selection for mutual
    # blocks and duplicate names.
    positions =
      if rec_mode?(mode) and (mutual_block?(block) or not singleton_member?(book, block, d)) do
        choose_positions(k, book, block, order, shared)
      else
        shared
      end

    at = fn poss ->
      check_at_rec(k, book, def_rec(name, poss, block, order), [], mode, body, ty)
    end

    cond do
      rec_mode?(mode) and mutual_block?(block) and shared != [] and positions == [] ->
        refuse_shared(at, shared)

      positions == [] ->
        at.(Map.new(block, &{&1, 0}))

      true ->
        [p | ps] = positions

        case at.(p) do
          {:ok, u} -> {:ok, u}
          {:error, msg} -> retry_body(at, msg, ps)
        end
    end
  end

  defp retry_body(_at, msg, []), do: {:error, msg}

  defp retry_body(at, msg, [p | ps]) do
    case at.(p) do
      {:ok, u} -> {:ok, u}
      {:error, _} -> retry_body(at, msg, ps)
    end
  end

  @graphs_key {__MODULE__, :meeting_graphs}
  @temporal_key {__MODULE__, :temporal_lines}
  @choreo_key {__MODULE__, :choreo_lines}
  @axiom_key {__MODULE__, :axiom_lines}
  # Dependency lines of a refused book. `axiom_lines/0` stays empty so
  # the plain command does not print them. The JSON report reads these
  # so an accepted declaration that depends on an axiom is not `proved`.
  @axiom_kept_key {__MODULE__, :axiom_lines_kept}
  @verdict_key {__MODULE__, :family_verdicts}

  # A public table, deleted in `after` even when `fun` raises or exits.
  # The calling process, and any process it starts that is given `tid`,
  # may read and write fold results for `book`. Tests use this to pin
  # fuel and unfold in the key and to check that the table does not leak.
  @doc false
  def with_fold_memo(book, fun) when is_list(book) and is_function(fun, 1) do
    # The atom is a debug name only: without `named_table`, each call
    # gets its own tid, and two concurrent checks do not collide.
    memo = :ets.new(:muro_fold_memo, [:set, :public, read_concurrency: true])
    prev = Process.put(@memo_key, {:for, book, memo})

    try do
      fun.(memo)
    after
      :ets.delete(memo)

      if prev == nil do
        Process.delete(@memo_key)
      else
        Process.put(@memo_key, prev)
      end
    end
  end

  @doc false
  def begin_meeting_graphs, do: Process.put(@graphs_key, %{})

  @doc false
  def take_meeting_graphs do
    graphs = Process.get(@graphs_key, %{})
    Process.delete(@graphs_key)
    graphs
  end

  @doc false
  def stamp_meeting_graphs(book, graphs) when is_list(book) and is_map(graphs) do
    Enum.map(book, fn
      %{kind: :meet, name: name} = d ->
        case Map.get(graphs, name) do
          {session, g} when is_binary(session) and is_map(g) ->
            Map.merge(d, %{graph: g, session: session})

          _ ->
            d
        end

      d ->
        d
    end)
  end

  @doc false
  def check_hook(fun) when is_function(fun, 0) do
    :persistent_term.put({__MODULE__, :hook}, fun)
    :ok
  end

  def check_hook(nil) do
    :persistent_term.erase({__MODULE__, :hook})
    :ok
  end

  defp note_check do
    case :persistent_term.get({__MODULE__, :hook}, nil) do
      fun when is_function(fun, 0) -> fun.()
      _ -> :ok
    end
  end

  @doc """
  Success lines of the keyed families and temporal declarations in the
  book just checked, in book order. Empty when that check was refused,
  or when the book has neither.
  """
  def temporal_lines, do: Process.get(@temporal_key, [])

  @doc """
  The verdict of each temporal declaration over a keyed or choreography
  family in the book just checked, by declaration name:
  `{:ok, states, transitions}`, the triple `Muro.Family.judge_formula/5`
  returned. Every one holds, since a formula that fails refuses the
  book. Empty when that check was refused, when the book has no such
  formula, and when the check ran with `judge: false`.
  `Muro.emit_family_json/2` reads it so the hold graph JSON does not
  search the family again.
  """
  def family_verdicts, do: Process.get(@verdict_key, %{})

  @doc """
  Projection lines of the choreographies in the book just checked, in
  book order. Empty when that check was refused, or when the book has
  no choreography.
  """
  def choreo_lines, do: Process.get(@choreo_key, [])

  @doc """
  Dependency lines of the book just checked, in book order.

  Each line is `<name>: depends on <File.axiom>`. The lines are the
  definitions the entry file reaches. Empty when that check was
  refused, or when none of those definitions depend on an axiom. An
  axiom is not listed as depending on itself. An imported definition
  the entry file does not reach is absent. A refused book still keeps
  those lines for the JSON report, in `kept_axiom_lines/0`.
  """
  def axiom_lines, do: Process.get(@axiom_key, [])

  # Lines `axiom_lines/0` would have returned for a book the checker
  # refused. Reading them clears the slot.
  @doc false
  def kept_axiom_lines do
    lines = Process.get(@axiom_kept_key, [])
    Process.delete(@axiom_kept_key)
    lines
  end

  @doc """
  Check a named book. Options: `fuel: n` (default `default_fuel/0`).

  Each definition other than a temporal declaration or a keyed family
  is checked against the whole book, with that same fuel. Those
  definitions share a process in groups, one group for each scheduler
  that has work, and the group receives the book once. `:ok` means
  every definition checked. `{:error, msg}` is every failure, in book
  order, separated by a blank line. Fuel is the only bound; a
  definition is not cut off by a wall-clock timeout.
  A family that checks, and a temporal declaration that holds, each add
  one line to `temporal_lines/0`, in book order.

  Each meeting is checked once. That walk records the source
  configuration graph the explorer draws, and it is not run again for
  the drawing. When a temporal declaration names the meeting, the
  compiled configuration graph is explored once and shared by every
  declaration of that meeting. A meeting that does not check is
  skipped, and its compiled graph is not explored. A family reads that
  same recorded outcome and does not walk the meeting again. A temporal
  declaration over a family reads that same check. When the family does
  not check, the formula is `skipped because <family> does not check`
  and is not walked. A well-formed `always`, `eventually`, or
  `leads_to` explores the family graph once per family, after every
  formula of that family has been walked, and shares it. An ill-formed
  formula does not explore it.
  Under `--family-search cone`, `family_prep/4` builds no shared graph.
  It prepares a lazy search, and each cut builds its own smaller model
  when a property of that cut is decided, with the full search built
  only when a property needs it. Once the full search is built and
  fits, every later formula of the family is decided on it, and later
  cuts build
  no smaller model.
  """
  def check_sig(named_book, opts \\ []) do
    case sig_work(named_book, opts) do
      :ok -> :ok
      {:error, message} -> {:error, message}
      {:failures, items} -> {:error, Enum.map_join(items, "\n\n", & &1.message)}
    end
  end

  # Every declaration is judged. The list is each one that failed, in
  # book order, so a caller can tell a named requirement from any other
  # failure. One declaration still stops at its own first error. The
  # joined text `check_sig/2` returns is these messages.
  @doc false
  def failure_report(named_book, opts \\ []) do
    case sig_work(named_book, opts) do
      :ok -> :ok
      {:error, message} -> {:error, message}
      {:failures, items} -> {:failures, items}
    end
  end

  defp sig_work(named_book, opts) do
    note_check()
    Process.delete(@temporal_key)
    Process.delete(@choreo_key)
    Process.delete(@axiom_key)
    Process.delete(@axiom_kept_key)
    Process.delete(@verdict_key)
    fuel = Keyword.get(opts, :fuel, @fuel)
    # `params: :open` keeps unsupplied params as assumptions. The default
    # refuses them. Only `Muro.Load` passes `:open`, and only when the
    # exunit entry points asked for it.
    db_opts = if Keyword.get(opts, :params) == :open, do: [params: :open], else: []
    doc_items = Muro.Doc.failures_at(named_book)

    case Ast.book_to_db(named_book, [{:hidden, :collect} | db_opts]) do
      {:error, message} ->
        if doc_items == [] do
          {:error, message}
        else
          errors = conversion_failures(message, named_book)
          {:failures, order_failures(errors, doc_items)}
        end

      {:ok, book, hidden_errors} ->
        indexed = Enum.with_index(book)

        {late, defs} =
          Enum.split_with(indexed, fn {d, _} ->
            match?(%{kind: :temporal}, d) or match?(%{kind: :family}, d)
          end)

        {temps, fams} = Enum.split_with(late, fn {d, _} -> match?(%{kind: :temporal}, d) end)

        # One descent-block map for every definition. A task would
        # otherwise rebuild the call graph for its group.
        comps = scc_map(book)

        # The fold results of this book, shared by the tasks and dropped
        # with the table when the definitions are done, including when a
        # task exits. The table is unnamed (`named_table` is not set), so
        # two `check_sig` calls in the same VM do not clash.
        def_slots =
          with_fold_memo(book, fn memo ->
            check_def_slots(book, defs, fuel, comps, memo, hidden_errors)
          end)

        meetings = recorded_meetings(defs, def_slots)
        temp_slots = temporal_slots(book, temps, meetings, hidden_errors)

        {fam_slots, verdicts} =
          family_slots(book, fams, temps, meetings, judge?(opts), hidden_errors)

        slots =
          (def_slots ++ temp_slots ++ fam_slots)
          |> Enum.sort_by(&elem(&1, 0))

        outcomes = Enum.map(slots, &elem(&1, 1))

        decl_items =
          Enum.flat_map(slots, fn {i, outcome} ->
            case outcome do
              {:error, msg} -> [failure_item(book, i, msg)]
              _ -> []
            end
          end)

        {axiom_items, axiom_lines} =
          case Muro.Axiom.classify(book, entry: Keyword.get(opts, :entry)) do
            {:ok, lines} -> {[], lines}
            {:error, items, lines} -> {items, lines}
          end

        items =
          order_failures(
            place_items(decl_items, slots, named_book) ++ place_axioms(axiom_items, named_book),
            doc_items
          )

        notes =
          Enum.flat_map(outcomes, fn
            {:note, line} -> [line]
            {:notes, lines} when is_list(lines) -> lines
            _ -> []
          end)

        choreos =
          for {:choreo, lines} <- outcomes, line <- lines do
            line
          end

        if items == [] do
          graphs = for {:graph, name, session, g} <- outcomes, do: {name, {session, g}}
          prev = Process.get(@graphs_key, %{})
          Process.put(@graphs_key, Map.merge(prev, Map.new(graphs)))
          if notes != [], do: Process.put(@temporal_key, notes)
          if choreos != [], do: Process.put(@choreo_key, choreos)
          if axiom_lines != [], do: Process.put(@axiom_key, axiom_lines)
          if verdicts != %{}, do: Process.put(@verdict_key, verdicts)
          :ok
        else
          # Keep the lines. A run that reaches an axiom is a failure.
          # An accepted declaration that reaches one must stay unknown
          # in the JSON report when this book is refused for any reason.
          if axiom_lines != [], do: Process.put(@axiom_kept_key, axiom_lines)
          {:failures, items}
        end
    end
  end

  # Declaration failures in book order, each with the position of its
  # declaration in the book that still has its doc clauses.
  defp place_items(decl_items, slots, named_book) do
    positions = stripped_positions(named_book)
    failed = for {i, {:error, _}} <- slots, do: i
    Enum.zip_with(decl_items, failed, fn item, i -> {Map.get(positions, i, i), item} end)
  end

  # An axiom failure carries the position of the run that reaches the
  # axiom, so it sorts with the declarations, not after them.
  defp place_axioms(axiom_items, named_book) do
    Enum.map(axiom_items, fn item -> {decl_position(named_book, item.name), item} end)
  end

  # Index in the book with doc clauses of each declaration of the book
  # without them, by the latter's index.
  defp stripped_positions(named_book) do
    named_book
    |> Enum.with_index()
    |> Enum.reject(fn {d, _} -> Map.get(d, :kind) == :doc end)
    |> Enum.with_index()
    |> Map.new(fn {{_, at}, i} -> {i, at} end)
  end

  defp decl_position(named_book, name) do
    named_book
    |> Enum.with_index()
    |> Enum.find_value(length(named_book), fn {d, at} ->
      if Map.get(d, :kind) != :doc and is_binary(name) and Map.get(d, :name) == name, do: at
    end)
  end

  # A conversion error stops at its first cause. Each line of the
  # message is placed at the first declaration whose location prefix
  # starts that line and that no earlier line took. A line that names
  # no declaration keeps the position of the line before it.
  defp conversion_failures(message, named_book) do
    prefixes =
      named_book
      |> Enum.with_index()
      |> Enum.flat_map(fn {d, at} ->
        case conversion_prefix(d) do
          "" -> []
          prefix -> [{prefix, at}]
        end
      end)

    {placed, _} =
      message
      |> String.split("\n")
      |> Enum.reject(&(&1 == ""))
      |> Enum.map_reduce({prefixes, 0}, fn line, {left, prev} ->
        found = Enum.find_index(left, fn {prefix, _} -> String.starts_with?(line, prefix) end)

        case found do
          nil ->
            {{prev, %{name: nil, kind: nil, message: line}}, {left, prev}}

          k ->
            {_, at} = Enum.at(left, k)
            {{at, %{name: nil, kind: nil, message: line}}, {Enum.drop(left, k + 1), at}}
        end
      end)

    placed
  end

  defp conversion_prefix(%{prelude: true, loc: {line, col}})
       when is_integer(line) and is_integer(col),
       do: "prelude:#{line}:#{col}: "

  defp conversion_prefix(d), do: Muro.Print.loc_prefix(Map.get(d, :loc))

  # One stable ordering for every failure of the user book: declaration
  # failures, axiom failures, and doc refusals, each by the position of
  # its own declaration or clause in the book. Failures of one
  # declaration keep their order. Prelude definitions follow the user
  # book, so their failures follow it too.
  defp order_failures(placed, doc_items) do
    (placed ++ doc_items)
    |> Enum.sort_by(&elem(&1, 0))
    |> Enum.map(&elem(&1, 1))
  end

  # One group per scheduler, and no empty group. Sending the book to a
  # fresh process once per definition copied a term the size of the book
  # that many times, so a book of independent definitions checked in
  # quadratic time. A group checks in book order, on one copy of the book,
  # and the results are joined in that same order.
  defp check_def_slots(_book, [], _fuel, _comps, _memo, _hidden_errors), do: []

  defp check_def_slots(book, defs, fuel, comps, memo, hidden_errors) do
    chunks = def_chunks(defs)

    chunks
    |> Task.async_stream(
      fn chunk ->
        Process.put(@comp_key, {:for, book, comps})
        Process.put(@memo_key, {:for, book, memo})

        for {d, i} <- chunk do
          case Map.fetch(hidden_errors, i) do
            {:ok, msg} ->
              {i,
               {:error,
                "#{Print.loc_prefix(Map.get(d, :loc))}#{Muro.Ast.Visibility.decl_label(d)}#{msg}"}}

            :error ->
              {i, check_def(book, d, fuel)}
          end
        end
      end,
      ordered: true,
      timeout: :infinity,
      max_concurrency: length(chunks)
    )
    |> Enum.flat_map(fn
      {:ok, slots} -> slots
      {:exit, reason} -> exit(reason)
    end)
  end

  defp def_chunks(defs) do
    workers = min(max(System.schedulers_online(), 1), length(defs))
    size = div(length(defs) + workers - 1, workers)
    Enum.chunk_every(defs, size)
  end

  defp failure_item(book, i, msg) do
    d = Enum.at(book, i)
    name = if is_map(d), do: Map.get(d, :name), else: nil
    name = if is_binary(name), do: name, else: nil
    kind = if is_map(d), do: Map.get(d, :kind), else: nil
    %{name: name, kind: kind, message: msg}
  end

  defp recorded_meetings(defs, def_slots) do
    defs
    |> Enum.zip(def_slots)
    |> Enum.flat_map(fn
      {{%{kind: :meet, name: name}, _i}, {_j, outcome}} -> [{name, outcome}]
      _ -> []
    end)
    |> Map.new()
  end

  defp temporal_slots(_book, [], _meetings, _hidden_errors), do: []

  defp temporal_slots(book, temps, meetings, hidden_errors) do
    over_meet = Enum.reject(temps, fn {%{meeting: meeting}, _i} -> find_family(book, meeting) end)

    prepared =
      over_meet
      |> Enum.reject(fn {_d, i} -> Map.has_key?(hidden_errors, i) end)
      |> Enum.map(fn {%{meeting: meeting}, _i} -> meeting end)
      |> Enum.uniq()
      |> Map.new(fn name ->
        {name, Muro.Temporal.prepare(book, name, recorded_status(meetings, name))}
      end)

    meet_slots =
      Enum.map(over_meet, fn {d, i} ->
        outcome =
          case Map.fetch(hidden_errors, i) do
            {:ok, msg} ->
              temporal_report(d, {:error, msg})

            :error ->
              case relies_status(book, d) do
                :ok ->
                  temporal_report(
                    d,
                    Muro.Temporal.judge_prepared(book, d, Map.fetch!(prepared, d.meeting))
                  )

                {:error, msg} ->
                  temporal_report(d, {:error, msg})
              end
          end

        {i, outcome}
      end)

    meet_slots
  end

  # One search for every well-formed formula on this family. The
  # formulas are walked first. An ill-formed formula does not build
  # the graph. `eventually` and `leads_to` read the same search.
  defp family_prep(book, family, :ok, decls, hidden_errors) do
    if Muro.Family.Graph.search_mode() == :cone do
      Muro.Family.Graph.cone_prep(book, family)
    else
      full_prep(book, family, decls, hidden_errors)
    end
  end

  defp family_prep(_book, _family, _status, _decls, _hidden_errors), do: :skip

  defp full_prep(book, family, decls, hidden_errors) do
    formulas =
      for {%{meeting: name, formula: formula} = d, i} <- decls,
          name == family.name,
          not Map.has_key?(hidden_errors, i),
          relies_status(book, d) == :ok,
          do: formula

    if Muro.Family.needs_graph?(book, family, formulas) do
      Muro.Family.Graph.prepare(book, family)
    else
      :skip
    end
  end

  # One family at a time: its check, one search for every well-formed
  # formula on it, each formula, then the `for every key` obligation on
  # that same search. The search is dropped before the next family, so
  # a book holds one family graph at a time. `judge?` false is
  # `muro emit --backend family-json --no-judge`: a formula is walked
  # and not decided, and the obligation is not searched.
  defp family_slots(book, fams, temps, meetings, judge?, hidden_errors) do
    by_family =
      temps
      |> Enum.flat_map(fn {%{meeting: name}, _i} = slot ->
        case find_family(book, name) do
          nil -> []
          family -> [{family.name, slot}]
        end
      end)
      |> Enum.group_by(&elem(&1, 0), &elem(&1, 1))

    {slots, verdicts, _done} =
      Enum.reduce(fams, {[], %{}, MapSet.new()}, fn {d, i}, {slots, verdicts, done} ->
        status =
          case Map.fetch(hidden_errors, i) do
            {:ok, msg} -> {:error, msg}
            :error -> Muro.Family.check(book, d, recorded_status(meetings, d.meeting))
          end

        # A second declaration of one name reads the formulas once.
        decls =
          if MapSet.member?(done, d.name) or find_family(book, d.name) != d,
            do: [],
            else: Map.get(by_family, d.name, [])

        prep = if judge?, do: family_prep(book, d, status, decls, hidden_errors), else: :unjudged
        {formula_slots, found} = formula_slots(book, d, status, prep, decls, hidden_errors)
        result = if status == :ok, do: Muro.Family.discharge(book, d, prep), else: status
        slot = {i, family_report(d, result)}
        if match?({:cone, _}, prep), do: Muro.Family.Graph.cone_release(prep)
        if match?({:ok, _}, prep) or match?({:cone, _}, prep), do: :erlang.garbage_collect()

        {[slot | Enum.reverse(formula_slots, slots)], Map.merge(verdicts, found),
         MapSet.put(done, d.name)}
      end)

    {Enum.reverse(slots), verdicts}
  end

  defp formula_slots(book, family, status, prep, decls, hidden_errors) do
    Enum.map_reduce(decls, %{}, fn {d, i}, found ->
      verdict =
        case Map.fetch(hidden_errors, i) do
          {:ok, msg} ->
            {:error, msg}

          :error ->
            case relies_status(book, d) do
              :ok -> judge(book, family, d.formula, status, prep)
              {:error, msg} -> {:error, msg}
            end
        end

      found =
        if match?({:ok, _, _}, verdict) or match?({:lemma, _}, verdict),
          do: Map.put(found, d.name, verdict),
          else: found

      {{i, temporal_report(d, verdict, family_extra_notes(book, family, d, verdict))}, found}
    end)
  end

  defp judge(book, family, formula, status, :unjudged) do
    case Muro.Family.formula_ok(book, family, formula, status) do
      :ok -> :not_judged
      {:error, _} = err -> err
    end
  end

  defp judge(book, family, formula, status, prep) do
    Muro.Family.judge_formula(book, family, formula, status, prep)
  end

  defp judge?(opts), do: Keyword.get(opts, :judge, true) != false

  defp recorded_status(meetings, name) do
    case Map.get(meetings, name, :absent) do
      :absent -> :absent
      :ok -> :ok
      {:note, _} -> :ok
      {:notes, _} -> :ok
      {:graph, _, _, _} -> :ok
      {:error, _} -> :unchecked
    end
  end

  defp rwt_mode(:spec), do: :spec
  defp rwt_mode(_), do: :evidence

  defp match_arity(bs, ctors) do
    if length(bs) == length(ctors) do
      :ok
    else
      {:error, "match branch count does not match constructors"}
    end
  end

  defp dty_type(params, indices) do
    idx_pis =
      Enum.reduce(Enum.reverse(indices), :typ, fn {q, x, a}, acc ->
        {:pi, q, a, x, acc}
      end)

    Enum.reduce(Enum.reverse(params), idx_pis, fn {q, x, _a}, acc ->
      {:pi, q, :typ, x, acc}
    end)
  end

  defp inst_params(_k, _book, t, []), do: {:ok, t}

  defp inst_params(k, book, t, [p | ps]) do
    case whnf(k, book, t) do
      {:ok, {:pi, _, _, _, b}} -> inst_params(k, book, Subst.inst(b, p), ps)
      {:ok, _} -> {:error, "constructor type has too few parameter binders"}
      err -> err
    end
  end

  # ⇐-ctor: a constructor spine against the data type dname at params. The
  # spine is walked from the head (Agda: inferCtorSpine): the constructor's
  # type instantiated at the parameters, then one Π per argument; an erased
  # field is checked in spec and contributes no uses.
  defp infer_ctor_spine(k, book, _rs, gamma, _m, dname, params, {:def, cname}) do
    case lookup_ctor(book, cname) do
      {:ok, {_d, dn, _ci, c}} when dn == dname ->
        with {:ok, rest} <- inst_params(k, book, c.type, params),
             do: {:ok, {rest, u0s(nctx(gamma)), %{cname: cname, raw: rest, bindings: [], idx: 0}}}

      {:ok, _} ->
        {:error, "constructor of another data type"}

      err ->
        err
    end
  end

  defp infer_ctor_spine(k, book, rs, gamma, m, dname, params, {:app, f, a} = app_node) do
    with {:ok, {ty, fu, meta}} <- infer_ctor_spine(k, book, rs, gamma, m, dname, params, f),
         {:ok, ty1} <- whnf(k, book, ty) do
      case ty1 do
        {:pi, q, a_ty, field_name, b} ->
          {raw_a_ty, raw_x, raw_b} =
            case meta.raw do
              {:pi, _, ra, rx, rb} -> {ra, rx, rb}
              _ -> {a_ty, field_name, nil}
            end

          case check(k, book, rs, gamma, field_mode(q, m), a, a_ty) do
            {:ok, au} ->
              with {:ok, au1} <- field_uses(k, book, q, a_ty, au),
                   {:ok, uses} <- combine_arg(q, m, au1, fu) do
                meta1 = %{
                  meta
                  | raw: raw_b,
                    bindings: [{raw_x, a} | meta.bindings],
                    idx: meta.idx + 1
                }

                {:ok, {Subst.inst(b, a), uses, meta1}}
              end

            {:error, msg} ->
              {:error,
               enrich_empty_arg(
                 k,
                 book,
                 names_of(rs, gamma),
                 meta.cname,
                 field_name,
                 meta.idx,
                 raw_a_ty,
                 a_ty,
                 meta.bindings,
                 msg,
                 app_node
               )}
          end

        _ ->
          {:error, "too many constructor arguments"}
      end
    end
  end

  defp infer_ctor_spine(_k, _book, _rs, _gamma, _m, _dname, _params, _e),
    do: {:error, "not a constructor spine"}

  defp enrich_empty_arg(
         k,
         book,
         outer_names,
         head_name,
         field_name,
         idx,
         raw_ty,
         inst_ty,
         bindings,
         msg,
         app_node
       ) do
    if is_binary(msg) and String.starts_with?(msg, "cannot convert ") and
         match?({:ok, :empty}, whnf(k, book, inst_ty)) do
      field_label =
        cond do
          is_binary(field_name) and field_name != "_" -> "field #{field_name}"
          is_integer(idx) -> "field #{idx}"
          true -> "argument"
        end

      prefix = if is_binary(head_name), do: "#{head_name} #{field_label}", else: field_label
      bnames = Enum.map(bindings, &elem(&1, 0))
      constraint_str = Print.term(raw_ty, bnames ++ outer_names)

      free =
        free_db_vars(raw_ty, 0, length(bindings), MapSet.new())
        |> MapSet.to_list()
        |> Enum.sort(:desc)
        |> Enum.flat_map(fn bi ->
          case Enum.at(bindings, bi) do
            {bn, arg_tm} when is_binary(bn) and bn != "_" ->
              ["#{bn} = #{Print.term(arg_tm, outer_names)}"]

            _ ->
              []
          end
        end)

      enriched =
        case free do
          [] -> "#{prefix}: #{constraint_str} is false (#{msg})"
          vals -> "#{prefix}: #{constraint_str} is false at #{Enum.join(vals, ", ")} (#{msg})"
        end

      Process.put(@err_term_key, {enriched, app_node})
      enriched
    else
      msg
    end
  end

  defp free_db_vars({:var, i}, d, limit, acc) when is_integer(i) do
    rel = i - d
    if rel >= 0 and rel < limit, do: MapSet.put(acc, rel), else: acc
  end

  defp free_db_vars({:pi, _, a, _, b}, d, limit, acc) do
    acc = free_db_vars(a, d, limit, acc)
    free_db_vars(b, d + 1, limit, acc)
  end

  defp free_db_vars({:lam, _, a, _, b}, d, limit, acc) do
    acc = free_db_vars(a, d, limit, acc)
    free_db_vars(b, d + 1, limit, acc)
  end

  defp free_db_vars({:mnat, e, p, z, s}, d, limit, acc) do
    acc = free_db_vars(e, d, limit, acc)
    acc = free_db_vars(p, d + 1, limit, acc)
    acc = free_db_vars(z, d, limit, acc)
    free_db_vars(s, d + 1, limit, acc)
  end

  defp free_db_vars({:memp, e, p}, d, limit, acc) do
    acc = free_db_vars(e, d, limit, acc)
    free_db_vars(p, d + 1, limit, acc)
  end

  defp free_db_vars({:munit, e, p, u}, d, limit, acc) do
    acc = free_db_vars(e, d, limit, acc)
    acc = free_db_vars(p, d + 1, limit, acc)
    free_db_vars(u, d, limit, acc)
  end

  defp free_db_vars({:matom, e, p, bs}, d, limit, acc) do
    acc = free_db_vars(e, d, limit, acc)
    acc = free_db_vars(p, d + 1, limit, acc)
    Enum.reduce(bs, acc, fn {_, b}, a -> free_db_vars(b, d, limit, a) end)
  end

  defp free_db_vars({tag, e, p, bs}, d, limit, acc) when tag in [:mdata, :mwbool, :mopt] do
    acc = free_db_vars(e, d, limit, acc)
    acc = free_db_vars(p, d + 1, limit, acc)
    Enum.reduce(bs, acc, fn {_, ar, b}, a -> free_db_vars(b, d + ar, limit, a) end)
  end

  defp free_db_vars({:letp, e, b}, d, limit, acc) do
    acc = free_db_vars(e, d, limit, acc)
    free_db_vars(b, d + 2, limit, acc)
  end

  defp free_db_vars({:rwt, e, p, b}, d, limit, acc) do
    acc = free_db_vars(e, d, limit, acc)
    acc = free_db_vars(p, d + 1, limit, acc)
    free_db_vars(b, d, limit, acc)
  end

  defp free_db_vars({:nu, f}, d, limit, acc), do: free_db_vars(f, d + 1, limit, acc)

  defp free_db_vars({:pathp, _, a, a0, a1}, d, limit, acc) do
    acc = free_db_vars(a, d + 1, limit, acc)
    acc = free_db_vars(a0, d, limit, acc)
    free_db_vars(a1, d, limit, acc)
  end

  defp free_db_vars({:plam, _, t}, d, limit, acc), do: free_db_vars(t, d + 1, limit, acc)

  defp free_db_vars({:coe, r, s, _, a, e}, d, limit, acc) do
    acc = free_db_vars(r, d, limit, acc)
    acc = free_db_vars(s, d, limit, acc)
    acc = free_db_vars(a, d + 1, limit, acc)
    free_db_vars(e, d, limit, acc)
  end

  defp free_db_vars({:hcom, r, s, _, a, x, _, u0, _, u1, _, c}, d, limit, acc) do
    acc = free_db_vars(r, d, limit, acc)
    acc = free_db_vars(s, d, limit, acc)
    acc = free_db_vars(a, d + 1, limit, acc)
    acc = free_db_vars(x, d, limit, acc)
    acc = free_db_vars(u0, d + 1, limit, acc)
    acc = free_db_vars(u1, d + 1, limit, acc)
    free_db_vars(c, d + 1, limit, acc)
  end

  defp free_db_vars(t, d, limit, acc) do
    Enum.reduce(Ast.db_children(t), acc, fn c, a -> free_db_vars(c, d, limit, a) end)
  end

  # Agda's fieldUses: a + field scales as a + argument does.
  defp field_uses(k, book, {:grade, _, _} = q, a_ty, au),
    do: field_uses(k, book, Grade.kernel_qty(q), a_ty, au)

  defp field_uses(k, book, :reuse, a_ty, au), do: reuse_arg_uses(k, book, a_ty, au)
  defp field_uses(_k, _book, _q, _a_ty, au), do: {:ok, au}

  defp field_mode({:grade, _, _} = q, m), do: field_mode(Grade.kernel_qty(q), m)
  defp field_mode(:erased, _m), do: :spec
  defp field_mode(_q, m), do: m

  defp combine_arg({:grade, _, _} = q, m, au, fu),
    do: combine_arg(Grade.kernel_qty(q), m, au, fu)

  defp combine_arg(:erased, :spec, _au, fu), do: {:ok, u0s(length(fu))}
  defp combine_arg(:erased, _m, _au, fu), do: {:ok, fu}
  defp combine_arg(_q, m, au, fu), do: combine(m, au, fu)

  # After the arguments, the residual telescope must be exhausted and be
  # the expected data type.
  defp check_ctor_app(k, book, rs, gamma, m, dname, params, e, expected) do
    with {:ok, {r, u, _meta}} <- infer_ctor_spine(k, book, rs, gamma, m, dname, params, e),
         {:ok, r1} <- whnf(k, book, r) do
      case r1 do
        {:pi, _, _, _, _} -> {:error, "too few constructor arguments"}
        _ -> with :ok <- conv(k, book, names_of(rs, gamma), r1, expected), do: {:ok, u}
      end
    end
  end

  defp check_atom_arms(k, book, rs, gamma, m, p, bs) do
    wanted = Ast.atoms(book)
    got = Enum.map(bs, fn {n, _} -> n end)

    cond do
      dup = Enum.find(got, fn n -> Enum.count(got, &(&1 == n)) > 1 end) ->
        {:error, "duplicate branch for :#{dup}"}

      missing = Enum.find(wanted, &(&1 not in got)) ->
        {:error, "missing branch for :#{missing}"}

      true ->
        Enum.reduce_while(bs, {:ok, u0s(nctx(gamma))}, fn {name, body}, {:ok, acc} ->
          case check(k, book, rs, gamma, m, body, Subst.inst(p, {:atom, name})) do
            {:ok, u} -> {:cont, {:ok, combine_alt(m, acc, u)}}
            err -> {:halt, err}
          end
        end)
    end
  end

  defp check_branches(_k, _book, _rs, gamma, _m, _dname, _sm, _params, _idxs, _mot, [], []) do
    {:ok, u0s(nctx(gamma))}
  end

  defp check_branches(k, book, rs, gamma, m, dname, sm, params, idxs, mot, [c | cs], bs) do
    with {:ok, rest} <- inst_params(k, book, c.type, params) do
      np = nparams_of(book, dname)

      case clashes(k, book, np, idxs, rest) do
        {:error, e} ->
          {:error, e}

        # a clash: the constructor cannot produce the scrutinee's indices,
        # its branch is consumed and not checked
        {:ok, true} ->
          case bs do
            [] ->
              {:error, "missing branch for #{c.name}"}

            [{bname, ar, _body} | bs1] ->
              case branch_arity(bname, ar, rest) do
                :ok ->
                  check_branches(k, book, rs, gamma, m, dname, sm, params, idxs, mot, cs, bs1)

                err ->
                  err
              end
          end

        {:ok, false} ->
          case bs do
            [] ->
              {:error, "missing branch for #{c.name}"}

            [{bname, ar, body} | bs1] ->
              cond do
                bname != c.name ->
                  {:error, "expected constructor #{c.name}, got #{bname}"}

                true ->
                  case branch_arity(bname, ar, rest) do
                    :ok ->
                      wrapped = wrap_tel(rest, body)

                      with {:ok, u} <-
                             check_br(
                               k,
                               book,
                               rs,
                               gamma,
                               m,
                               dname,
                               c.name,
                               sm,
                               rest,
                               wrapped,
                               mot,
                               []
                             ),
                           {:ok, v} <-
                             check_branches(
                               k,
                               book,
                               rs,
                               gamma,
                               m,
                               dname,
                               sm,
                               params,
                               idxs,
                               mot,
                               cs,
                               bs1
                             ) do
                        {:ok, combine_alt(m, u, v)}
                      end

                    err ->
                      err
                  end
              end
          end
      end
    end
  end

  defp check_branches(_, _, _, _, _, _, _, _, _, _, [], [_ | _]),
    do: {:error, "match branch count does not match constructors"}

  defp check_wbool_arms(k, book, rs, gamma, m, p, bs) do
    specs = [
      {"wtrue", 0, Word.bool_tm(true)},
      {"wfalse", 0, Word.bool_tm(false)}
    ]

    check_word_bs(k, book, rs, gamma, m, p, specs, bs, nil)
  end

  defp check_opt_arms(k, book, rs, gamma, m, p, bs, pay, scrut) do
    specs = [
      {"wsome", 1, pay},
      {"wnone", 0, Word.none_tm()}
    ]

    check_word_bs(k, book, rs, gamma, m, p, specs, bs, scrut)
  end

  defp check_word_bs(_k, _book, _rs, gamma, _m, _p, [], [], _scrut),
    do: {:ok, u0s(nctx(gamma))}

  defp check_word_bs(k, book, rs, gamma, m, p, [{name, ar, target} | specs], bs, scrut) do
    case bs do
      [] ->
        {:error, "missing branch for #{name}"}

      [{bname, bar, body} | rest] ->
        cond do
          bname != name ->
            {:error, "expected constructor #{name}, got #{bname}"}

          bar != ar ->
            {:error, "branch #{bname} binds #{bar} variables, constructor has #{ar} fields"}

          true ->
            with {:ok, u} <-
                   check_word_arm(k, book, rs, gamma, m, p, name, target, body, scrut),
                 {:ok, v} <-
                   check_word_bs(k, book, rs, gamma, m, p, specs, rest, scrut) do
              {:ok, combine_alt(m, u, v)}
            end
        end
    end
  end

  defp check_word_bs(_, _, _, _, _, _, [], [_ | _], _),
    do: {:error, "match branch count does not match constructors"}

  defp check_word_arm(k, book, rs, gamma, m, p, "wsome", pay, body, scrut) do
    pq = pred_qty(gamma, scrut)

    with {:ok, [u0 | us]} <-
           check(
             k,
             book,
             push_name(ext_rec(rs, false, false), "n"),
             ext(gamma, pq, pay),
             m,
             body,
             Subst.mot_some(p)
           ),
         :ok <- check_bound(m, pq, u0) do
      {:ok, us}
    end
  end

  defp check_word_arm(k, book, rs, gamma, m, p, _name, target, body, _scrut) do
    check(k, book, rs, gamma, m, body, Subst.inst(p, target))
  end

  defp wrap_tel({:pi, q, a, x, b}, body), do: {:lam, q, a, x, wrap_tel(b, body)}
  defp wrap_tel(_, body), do: body

  # Erased and non-erased binders both count: wrap_tel adds one λ per Π.
  defp pi_count({:pi, _, _, _, b}), do: 1 + pi_count(b)
  defp pi_count(_), do: 0

  defp branch_arity(bname, ar, rest) do
    n = pi_count(rest)

    if ar == n do
      :ok
    else
      {:error, "branch #{bname} binds #{ar} variables, constructor has #{n} fields"}
    end
  end

  defp nparams_of(book, dname) do
    case lookup_data(book, dname) do
      {:ok, d} -> length(d.params)
      _ -> 0
    end
  end

  # A branch of match against the constructor's telescope ty: one λ per
  # Π, then the body against the motive at the constructor's own target
  # indices and the constructor applied to the arguments (Agda: checkBr /
  # checkBrPi). sm: the scrutinee is a variable a self-call may descend on
  # (scrut_ok), so a field of type D … is smaller; the fields of a
  # computed scrutinee are not smaller than anything.
  defp check_br(k, book, rs, gamma, m, dname, cname, sm, ty, br, mot, args) do
    with {:ok, ty1} <- whnf(k, book, ty) do
      check_br_n(k, book, rs, gamma, m, dname, cname, sm, ty1, br, mot, args)
    end
  end

  defp check_br_n(k, book, rs, gamma, m, dname, cname, sm, ty1, br, mot, args) do
    case ty1 do
      {:pi, q, a, _, b} ->
        case br do
          {:lam, q1, a1, x, t} ->
            rec? = sm and is_d_type?(book, dname, a)
            rs2 = push_name(ext_rec(rs, rec?, rec?), x)
            args1 = Enum.map(args, &Subst.wk/1) ++ [{:var, 0}]

            with :ok <- qty_agree(q, q1),
                 :ok <- check_ty(k, book, rs, gamma, a1),
                 :ok <- conv(k, book, names_of(rs, gamma), a1, a),
                 :ok <- if(Grade.kernel_qty(q) == :reuse, do: guard_copy(k, book, a1), else: :ok),
                 {:ok, [u0 | us]} <-
                   check_br(
                     k,
                     book,
                     rs2,
                     ext(gamma, q, a),
                     m,
                     dname,
                     cname,
                     sm,
                     b,
                     t,
                     Subst.wk(mot),
                     args1
                   ),
                 :ok <- check_bound(m, q, u0) do
              {:ok, us}
            end

          _ ->
            {:error, "match branch expected a λ for a constructor argument"}
        end

      _ ->
        np = nparams_of(book, dname)
        {_, targs} = apps(ty1)
        idxs = Enum.drop(targs, np)
        ctor_tm = Subst.apps_from({:def, cname}, args)
        check(k, book, rs, gamma, m, br, Subst.apps_from(mot, idxs ++ [ctor_tm]))
    end
  end

  defp first_mot_lam(d, dname, params, p) do
    case Map.get(d, :indices, []) do
      [] -> {:lam, :affine, Subst.apps_from({:def, dname}, params), "x", p}
      [{q, x, t} | _] -> {:lam, q, t, x, p}
    end
  end

  defp check_motive(k, book, rs, gamma, d, dname, params, p) do
    case Map.get(d, :indices, []) do
      [] ->
        dty = Subst.apps_from({:def, dname}, params)
        check_ty(k, book, push_name(ext_rec(rs, false, false), "x"), ext(gamma, :affine, dty), p)

      [{q, x, t} | rest] ->
        gamma1 = ext(gamma, q, t)
        args = Enum.map(params, &Subst.wk/1) ++ [{:var, 0}]
        tail = motive_tail(dname, args, rest)

        with {:ok, _} <-
               check(k, book, push_name(ext_rec(rs, false, false), x), gamma1, :spec, p, tail),
             do: :ok
    end
  end

  defp motive_tail(dname, args, []),
    do: {:pi, :affine, Subst.apps_from({:def, dname}, args), "x", :typ}

  defp motive_tail(dname, args, [{q, x, t} | rest]) do
    {:pi, q, t, x, motive_tail(dname, Enum.map(args, &Subst.wk/1) ++ [{:var, 0}], rest)}
  end

  # The index-clash test (Agda: clashes). `{:ok, true}`: some target index
  # of the constructor's telescope tel is a numeral that differs from the
  # scrutinee's index at that position (su against ze, under any number of
  # matching su), so the constructor cannot occur; `{:ok, false}`
  # otherwise. Each comparison reduces both sides, so it spends fuel.
  defp clashes(k, book, np, expected, {:pi, _, _, _, b}),
    do: clashes(k, book, np, expected, b)

  defp clashes(k, book, np, expected, t) do
    with {:ok, t1} <- whnf(k, book, t) do
      {_h, args} = apps(t1)
      clash_idxs(k, book, expected, Enum.drop(args, np))
    end
  end

  defp clash_idxs(_k, _book, [], []), do: {:ok, false}

  defp clash_idxs(k, book, [e | es], [t | ts]) do
    case clash_idx(k, book, e, t) do
      {:ok, true} -> {:ok, true}
      {:ok, false} -> clash_idxs(k, book, es, ts)
      err -> err
    end
  end

  defp clash_idxs(_, _, _, _), do: {:error, "index telescope length mismatch"}

  defp clash_idx(0, _book, _e, _t), do: {:error, @out_of_fuel}

  defp clash_idx(k, book, e, t) do
    with {:ok, e1} <- whnf(k - 1, book, e),
         {:ok, t1} <- whnf(k - 1, book, t) do
      case {Muro.Word.nat_closed(e1), Muro.Word.nat_closed(t1)} do
        {{:ok, n}, {:ok, m}} ->
          {:ok, n != m}

        _ ->
          case {Muro.Word.nat_ctor(e1), Muro.Word.nat_ctor(t1)} do
            {{:su, e2}, {:su, t2}} -> clash_idx(k - 1, book, e2, t2)
            {{:su, _}, :ze} -> {:ok, true}
            {:ze, {:su, _}} -> {:ok, true}
            _ -> {:ok, false}
          end
      end
    end
  end

  # A field is strictly positive in D when a cover of its type does not
  # mention D, or, after unfolding, D is absent, or D is the head of a
  # spine whose arguments do not contain D, or D occurs only to the right
  # of a Π whose domain does not contain D. The cover unfolds each
  # definition at most once and keeps every match branch. A cover that
  # might mention D falls through to the fuelled walk, so a match that
  # reduces to a branch free of D is still accepted, and a field that
  # still does not reduce in the fuel is still refused. A product is
  # positive on both sides. D inside an argument of D is refused.
  # Another data type is not opaque: its parameters are instantiated and
  # every field is held to the same test, so D stored there and placed
  # in a domain is refused. A type already on `seen` is the inductive
  # occurrence. (Agda: mentionsD, posField.)
  defp field_pos?(k, book, dname, t), do: field_pos?(k, book, dname, t, MapSet.new())

  defp field_pos?(0, _book, _dname, _t, _seen), do: false

  defp field_pos?(k, book, dname, t, seen) do
    if mentions_d?(k, book, dname, t, MapSet.new()) do
      field_pos_whnf(k, book, dname, t, seen)
    else
      true
    end
  end

  defp field_pos_whnf(k, book, dname, t, seen) do
    case whnf(k, book, t) do
      {:ok, {:pi, _, a, _, b}} ->
        absent?(k, book, dname, a, seen) and field_pos?(k - 1, book, dname, b, seen)

      {:ok, {:prod, a, b}} ->
        field_pos?(k - 1, book, dname, a, seen) and field_pos?(k - 1, book, dname, b, seen)

      {:ok, t1} ->
        {head, args} = apps(t1)

        cond do
          is_d_type?(book, dname, t1) ->
            Enum.all?(args, &absent?(k, book, dname, &1, seen))

          match?({:def, _}, head) and data_name?(book, elem(head, 1)) ->
            Enum.all?(args, &absent?(k, book, dname, &1, seen)) and
              pos_data?(k - 1, book, dname, seen, elem(head, 1), args)

          true ->
            absent_go?(k - 1, book, dname, t1, seen)
        end

      _ ->
        false
    end
  end

  # j already on the stack is an inductive occurrence, not a fresh copy of D.
  defp pos_data?(0, _book, _dname, _seen, _j, _args), do: false

  defp pos_data?(k, book, dname, seen, j, args) do
    if MapSet.member?(seen, j) do
      true
    else
      case lookup_data(book, j) do
        {:ok, d} ->
          seen = MapSet.put(seen, j)
          params = Enum.take(args, length(d.params))

          Enum.all?(d.ctors, fn c ->
            case inst_params(k, book, c.type, params) do
              {:ok, rest} -> pos_tel?(k, book, dname, seen, rest)
              _ -> false
            end
          end)

        _ ->
          false
      end
    end
  end

  defp pos_tel?(k, book, dname, seen, {:pi, _, a, _, b}),
    do: field_pos?(k, book, dname, a, seen) and pos_tel?(k, book, dname, seen, b)

  defp pos_tel?(_k, _book, _dname, _seen, _), do: true

  defp absent?(0, _book, _dname, _t, _seen), do: false

  defp absent?(k, book, dname, t, seen) do
    if mentions_d?(k, book, dname, t, MapSet.new()) do
      absent_whnf(k, book, dname, t, seen)
    else
      true
    end
  end

  defp absent_whnf(k, book, dname, t, seen) do
    case whnf(k, book, t) do
      {:ok, t1} -> absent_go?(k - 1, book, dname, t1, seen)
      _ -> false
    end
  end

  # True when some finite unfolding of `t` might mention `dname`. False
  # when every match branch, unfolding each definition at most once, is
  # free of it. Fuel 0 is true, so the caller does not take the shortcut.
  # Fuel drops only when a definition is unfolded. Any data type is true:
  # the fuelled walk opens it, and skipping one could hide `dname` in a
  # field. An axiom, a param, and a name with no body are false. They do
  # not unfold to `dname`. A form this walk does not know is true.
  defp mentions_d?(0, _book, _dname, _t, _stack), do: true

  defp mentions_d?(k, book, dname, t, stack), do: mentions_go?(k, book, dname, t, stack)

  defp mentions_any?(k, book, dname, stack, terms),
    do: Enum.any?(terms, &mentions_d?(k, book, dname, &1, stack))

  defp mentions_go?(k, book, dname, {:pi, _, a, _, b}, stack),
    do: mentions_any?(k, book, dname, stack, [a, b])

  defp mentions_go?(k, book, dname, {:prod, a, b}, stack),
    do: mentions_any?(k, book, dname, stack, [a, b])

  defp mentions_go?(k, book, dname, {:lam, _, a, _, t}, stack),
    do: mentions_any?(k, book, dname, stack, [a, t])

  defp mentions_go?(k, book, dname, {:app, f, a}, stack),
    do: mentions_any?(k, book, dname, stack, [f, a])

  defp mentions_go?(k, book, dname, {:pair, a, b}, stack),
    do: mentions_any?(k, book, dname, stack, [a, b])

  defp mentions_go?(k, book, dname, {:idt, a, x, y}, stack),
    do: mentions_any?(k, book, dname, stack, [a, x, y])

  defp mentions_go?(k, book, dname, {:pathp, _, a, x, y}, stack),
    do: mentions_any?(k, book, dname, stack, [a, x, y])

  defp mentions_go?(k, book, dname, {:plam, _, t}, stack),
    do: mentions_d?(k, book, dname, t, stack)

  defp mentions_go?(k, book, dname, {:papp, p, r}, stack),
    do: mentions_any?(k, book, dname, stack, [p, r])

  defp mentions_go?(k, book, dname, {:coe, r, s, _, a, e}, stack),
    do: mentions_any?(k, book, dname, stack, [r, s, a, e])

  defp mentions_go?(k, book, dname, {:hcom, r, s, _, a, x, _, u0, _, u1, _, c}, stack),
    do: mentions_any?(k, book, dname, stack, [r, s, a, x, u0, u1, c])

  defp mentions_go?(k, book, dname, {:trunc, a}, stack),
    do: mentions_d?(k, book, dname, a, stack)

  defp mentions_go?(k, book, dname, {:tinc, a}, stack),
    do: mentions_d?(k, book, dname, a, stack)

  defp mentions_go?(k, book, dname, {:tsquash, x, y, r}, stack),
    do: mentions_any?(k, book, dname, stack, [x, y, r])

  defp mentions_go?(k, book, dname, {:trec, a, b, h, f, e}, stack),
    do: mentions_any?(k, book, dname, stack, [a, b, h, f, e])

  defp mentions_go?(k, book, dname, {:quot, a, r}, stack),
    do: mentions_any?(k, book, dname, stack, [a, r])

  defp mentions_go?(k, book, dname, {:qcls, a}, stack),
    do: mentions_d?(k, book, dname, a, stack)

  defp mentions_go?(k, book, dname, {:qeq, a, b, rel, r}, stack),
    do: mentions_any?(k, book, dname, stack, [a, b, rel, r])

  defp mentions_go?(k, book, dname, {:qsquash, p, q, r}, stack),
    do: mentions_any?(k, book, dname, stack, [p, q, r])

  defp mentions_go?(k, book, dname, {:qind, a, r, b, h, f, resp, e}, stack),
    do: mentions_any?(k, book, dname, stack, [a, r, b, h, f, resp, e])

  defp mentions_go?(k, book, dname, {:pdiscr, b, p}, stack),
    do: mentions_any?(k, book, dname, stack, [b, p])

  defp mentions_go?(k, book, dname, {:ann, e, a}, stack),
    do: mentions_any?(k, book, dname, stack, [e, a])

  defp mentions_go?(k, book, dname, {:su, t}, stack),
    do: mentions_d?(k, book, dname, t, stack)

  defp mentions_go?(k, book, dname, {:letp, e, t}, stack),
    do: mentions_any?(k, book, dname, stack, [e, t])

  defp mentions_go?(k, book, dname, {:nu, f}, stack),
    do: mentions_d?(k, book, dname, f, stack)

  defp mentions_go?(k, book, dname, {:unf, s, f}, stack),
    do: mentions_any?(k, book, dname, stack, [s, f])

  defp mentions_go?(k, book, dname, {:ucons, s}, stack),
    do: mentions_d?(k, book, dname, s, stack)

  defp mentions_go?(k, book, dname, {:matom, e, p, bs}, stack) do
    mentions_any?(k, book, dname, stack, [e, p]) or
      Enum.any?(bs, fn {_, b} -> mentions_d?(k, book, dname, b, stack) end)
  end

  defp mentions_go?(k, book, dname, {:mnat, e, p, z, s}, stack),
    do: mentions_any?(k, book, dname, stack, [e, p, z, s])

  defp mentions_go?(k, book, dname, {:mdata, e, p, bs}, stack) do
    mentions_any?(k, book, dname, stack, [e, p]) or
      Enum.any?(bs, fn {_, _, b} -> mentions_d?(k, book, dname, b, stack) end)
  end

  defp mentions_go?(k, book, dname, {tag, e, p, bs}, stack) when tag in [:mwbool, :mopt] do
    mentions_any?(k, book, dname, stack, [e, p]) or
      Enum.any?(bs, fn {_, _, b} -> mentions_d?(k, book, dname, b, stack) end)
  end

  defp mentions_go?(k, book, dname, {:memp, e, p}, stack),
    do: mentions_any?(k, book, dname, stack, [e, p])

  defp mentions_go?(k, book, dname, {:munit, e, p, u}, stack),
    do: mentions_any?(k, book, dname, stack, [e, p, u])

  defp mentions_go?(k, book, dname, {:rwt, e, p, t}, stack),
    do: mentions_any?(k, book, dname, stack, [e, p, t])

  defp mentions_go?(k, book, dname, {:tensor, d, s}, stack),
    do: mentions_any?(k, book, dname, stack, [d, s])

  defp mentions_go?(k, book, dname, {:addi, a, b}, stack),
    do: mentions_any?(k, book, dname, stack, [a, b])

  defp mentions_go?(k, book, dname, {:muli, a, b}, stack),
    do: mentions_any?(k, book, dname, stack, [a, b])

  defp mentions_go?(k, book, dname, {:addt, t, u}, stack),
    do: mentions_any?(k, book, dname, stack, [t, u])

  defp mentions_go?(k, book, dname, {:toi64, t}, stack),
    do: mentions_d?(k, book, dname, t, stack)

  defp mentions_go?(k, book, dname, {:word, _, args}, stack),
    do: mentions_any?(k, book, dname, stack, args)

  defp mentions_go?(k, book, dname, {:f32, _, args}, stack),
    do: mentions_any?(k, book, dname, stack, args)

  defp mentions_go?(k, book, dname, {:scat, a, b}, stack),
    do: mentions_any?(k, book, dname, stack, [a, b])

  defp mentions_go?(k, book, dname, {:slen, a}, stack),
    do: mentions_d?(k, book, dname, a, stack)

  defp mentions_go?(k, book, dname, {:seq, a, b}, stack),
    do: mentions_any?(k, book, dname, stack, [a, b])

  defp mentions_go?(k, book, dname, {:bcat, a, b}, stack),
    do: mentions_any?(k, book, dname, stack, [a, b])

  defp mentions_go?(k, book, dname, {:blen, a}, stack),
    do: mentions_d?(k, book, dname, a, stack)

  defp mentions_go?(k, book, dname, {:beq, a, b}, stack),
    do: mentions_any?(k, book, dname, stack, [a, b])

  defp mentions_go?(k, book, dname, {:xlen, a}, stack),
    do: mentions_d?(k, book, dname, a, stack)

  defp mentions_go?(k, book, dname, {:xeq, a, b}, stack),
    do: mentions_any?(k, book, dname, stack, [a, b])

  defp mentions_go?(k, book, dname, {:bget, a, b}, stack),
    do: mentions_any?(k, book, dname, stack, [a, b])

  defp mentions_go?(k, book, dname, {:aget, a, b}, stack),
    do: mentions_any?(k, book, dname, stack, [a, b])

  defp mentions_go?(k, book, dname, {:btil, a, b}, stack),
    do: mentions_any?(k, book, dname, stack, [a, b])

  defp mentions_go?(k, book, dname, {:baft, a, b}, stack),
    do: mentions_any?(k, book, dname, stack, [a, b])

  defp mentions_go?(k, book, dname, {:bunc, a}, stack),
    do: mentions_d?(k, book, dname, a, stack)

  defp mentions_go?(k, book, dname, {:sbytes, a}, stack),
    do: mentions_d?(k, book, dname, a, stack)

  defp mentions_go?(k, book, dname, {:bsub, a, b, c}, stack),
    do: mentions_any?(k, book, dname, stack, [a, b, c])

  defp mentions_go?(k, book, dname, {tag, ty, z, f, s}, stack) when tag in [:bfold, :afold],
    do: mentions_any?(k, book, dname, stack, [ty, z, f, s])

  defp mentions_go?(k, book, dname, {:bufty, e}, stack),
    do: mentions_d?(k, book, dname, e, stack)

  defp mentions_go?(k, book, dname, {:withbuf, e, n, i, r, f}, stack),
    do: mentions_any?(k, book, dname, stack, [e, n, i, r, f])

  defp mentions_go?(k, book, dname, {:buflen, b}, stack),
    do: mentions_d?(k, book, dname, b, stack)

  defp mentions_go?(k, book, dname, {:bufget, b, i}, stack),
    do: mentions_any?(k, book, dname, stack, [b, i])

  defp mentions_go?(k, book, dname, {:bufset, b, i, v}, stack),
    do: mentions_any?(k, book, dname, stack, [b, i, v])

  defp mentions_go?(k, book, dname, {:bufswap, b, i, v}, stack),
    do: mentions_any?(k, book, dname, stack, [b, i, v])

  defp mentions_go?(k, book, dname, {:packi, a, b}, stack),
    do: mentions_any?(k, book, dname, stack, [a, b])

  defp mentions_go?(k, book, dname, {:bisim, s, t}, stack),
    do: mentions_any?(k, book, dname, stack, [s, t])

  defp mentions_go?(k, book, dname, {:def, n}, stack) do
    cond do
      n == dname or data_name?(book, n) ->
        true

      MapSet.member?(stack, n) ->
        false

      true ->
        case lookup_def(book, n) do
          {:ok, %{kind: kind}} when kind in [:axiom, :param] ->
            false

          {:ok, %{body: body}} when not is_nil(body) ->
            mentions_d?(k - 1, book, dname, body, MapSet.put(stack, n))

          _ ->
            false
        end
    end
  end

  defp mentions_go?(_k, _book, _dname, t, _stack)
       when t in [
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
              :i64,
              :f32ty,
              :atom,
              :string,
              :bytes,
              :slice
            ],
       do: false

  defp mentions_go?(_k, _book, _dname, {:var, _}, _stack), do: false
  defp mentions_go?(_k, _book, _dname, {:nat, n}, _stack) when is_integer(n), do: false
  defp mentions_go?(_k, _book, _dname, {:atom, _}, _stack), do: false
  defp mentions_go?(_k, _book, _dname, {:slit, _}, _stack), do: false
  defp mentions_go?(_k, _book, _dname, {:blit, _}, _stack), do: false
  defp mentions_go?(_k, _book, _dname, {:hole, _}, _stack), do: false
  defp mentions_go?(_k, _book, _dname, {:ctor, _}, _stack), do: false

  defp mentions_go?(_k, _book, _dname, _t, _stack), do: true

  defp absent_go?(k, book, dname, {:pi, _, a, _, b}, seen),
    do: absent?(k, book, dname, a, seen) and absent?(k, book, dname, b, seen)

  defp absent_go?(k, book, dname, {:prod, a, b}, seen),
    do: absent?(k, book, dname, a, seen) and absent?(k, book, dname, b, seen)

  defp absent_go?(k, book, dname, {:lam, _, a, _, t}, seen),
    do: absent?(k, book, dname, a, seen) and absent?(k, book, dname, t, seen)

  defp absent_go?(k, book, dname, {:app, f, a}, seen),
    do: absent?(k, book, dname, f, seen) and absent?(k, book, dname, a, seen)

  defp absent_go?(k, book, dname, {:pair, a, b}, seen),
    do: absent?(k, book, dname, a, seen) and absent?(k, book, dname, b, seen)

  defp absent_go?(k, book, dname, {:idt, a, x, y}, seen),
    do:
      absent?(k, book, dname, a, seen) and absent?(k, book, dname, x, seen) and
        absent?(k, book, dname, y, seen)

  defp absent_go?(k, book, dname, {:pathp, _, a, x, y}, seen),
    do:
      absent?(k, book, dname, a, seen) and absent?(k, book, dname, x, seen) and
        absent?(k, book, dname, y, seen)

  defp absent_go?(k, book, dname, {:plam, _, t}, seen),
    do: absent?(k, book, dname, t, seen)

  defp absent_go?(k, book, dname, {:papp, p, r}, seen),
    do: absent?(k, book, dname, p, seen) and absent?(k, book, dname, r, seen)

  defp absent_go?(k, book, dname, {:coe, r, s, _, a, e}, seen),
    do:
      absent?(k, book, dname, r, seen) and absent?(k, book, dname, s, seen) and
        absent?(k, book, dname, a, seen) and absent?(k, book, dname, e, seen)

  defp absent_go?(k, book, dname, {:hcom, r, s, _, a, x, _, u0, _, u1, _, c}, seen),
    do:
      absent?(k, book, dname, r, seen) and absent?(k, book, dname, s, seen) and
        absent?(k, book, dname, a, seen) and absent?(k, book, dname, x, seen) and
        absent?(k, book, dname, u0, seen) and absent?(k, book, dname, u1, seen) and
        absent?(k, book, dname, c, seen)

  defp absent_go?(k, book, dname, {:trunc, a}, seen),
    do: absent?(k, book, dname, a, seen)

  defp absent_go?(k, book, dname, {:tinc, a}, seen),
    do: absent?(k, book, dname, a, seen)

  defp absent_go?(k, book, dname, {:tsquash, x, y, r}, seen),
    do:
      absent?(k, book, dname, x, seen) and absent?(k, book, dname, y, seen) and
        absent?(k, book, dname, r, seen)

  defp absent_go?(k, book, dname, {:trec, a, b, h, f, e}, seen),
    do:
      absent?(k, book, dname, a, seen) and absent?(k, book, dname, b, seen) and
        absent?(k, book, dname, h, seen) and absent?(k, book, dname, f, seen) and
        absent?(k, book, dname, e, seen)

  defp absent_go?(k, book, dname, {:quot, a, r}, seen),
    do: absent?(k, book, dname, a, seen) and absent?(k, book, dname, r, seen)

  defp absent_go?(k, book, dname, {:qcls, a}, seen),
    do: absent?(k, book, dname, a, seen)

  defp absent_go?(k, book, dname, {:qeq, a, b, rel, r}, seen),
    do:
      absent?(k, book, dname, a, seen) and absent?(k, book, dname, b, seen) and
        absent?(k, book, dname, rel, seen) and absent?(k, book, dname, r, seen)

  defp absent_go?(k, book, dname, {:qsquash, p, q, r}, seen),
    do:
      absent?(k, book, dname, p, seen) and absent?(k, book, dname, q, seen) and
        absent?(k, book, dname, r, seen)

  defp absent_go?(k, book, dname, {:qind, a, r, b, h, f, resp, e}, seen),
    do:
      absent?(k, book, dname, a, seen) and absent?(k, book, dname, r, seen) and
        absent?(k, book, dname, b, seen) and absent?(k, book, dname, h, seen) and
        absent?(k, book, dname, f, seen) and absent?(k, book, dname, resp, seen) and
        absent?(k, book, dname, e, seen)

  defp absent_go?(k, book, dname, {:pdiscr, b, p}, seen),
    do: absent?(k, book, dname, b, seen) and absent?(k, book, dname, p, seen)

  defp absent_go?(k, book, dname, {:ann, e, a}, seen),
    do: absent?(k, book, dname, e, seen) and absent?(k, book, dname, a, seen)

  defp absent_go?(k, book, dname, {:su, t}, seen), do: absent?(k, book, dname, t, seen)

  defp absent_go?(k, book, dname, {:letp, e, t}, seen),
    do: absent?(k, book, dname, e, seen) and absent?(k, book, dname, t, seen)

  defp absent_go?(k, book, dname, {:nu, f}, seen), do: absent?(k, book, dname, f, seen)

  defp absent_go?(k, book, dname, {:unf, s, f}, seen),
    do: absent?(k, book, dname, s, seen) and absent?(k, book, dname, f, seen)

  defp absent_go?(k, book, dname, {:ucons, s}, seen), do: absent?(k, book, dname, s, seen)

  defp absent_go?(k, book, dname, {:matom, e, p, bs}, seen) do
    absent?(k, book, dname, e, seen) and absent?(k, book, dname, p, seen) and
      Enum.all?(bs, fn {_, b} -> absent?(k, book, dname, b, seen) end)
  end

  # A stuck match still has subterms. Absent only when every one is
  # (Agda: absentGo on mNat, mData, mEmp, mUnit, rwt).
  defp absent_go?(k, book, dname, {:mnat, e, p, z, s}, seen),
    do:
      absent?(k, book, dname, e, seen) and absent?(k, book, dname, p, seen) and
        absent?(k, book, dname, z, seen) and absent?(k, book, dname, s, seen)

  defp absent_go?(k, book, dname, {:mdata, e, p, bs}, seen) do
    absent?(k, book, dname, e, seen) and absent?(k, book, dname, p, seen) and
      Enum.all?(bs, fn {_, _, b} -> absent?(k, book, dname, b, seen) end)
  end

  defp absent_go?(k, book, dname, {tag, e, p, bs}, seen) when tag in [:mwbool, :mopt] do
    absent?(k, book, dname, e, seen) and absent?(k, book, dname, p, seen) and
      Enum.all?(bs, fn {_, _, b} -> absent?(k, book, dname, b, seen) end)
  end

  defp absent_go?(k, book, dname, {:memp, e, p}, seen),
    do: absent?(k, book, dname, e, seen) and absent?(k, book, dname, p, seen)

  defp absent_go?(k, book, dname, {:munit, e, p, u}, seen),
    do:
      absent?(k, book, dname, e, seen) and absent?(k, book, dname, p, seen) and
        absent?(k, book, dname, u, seen)

  defp absent_go?(k, book, dname, {:rwt, e, p, t}, seen),
    do:
      absent?(k, book, dname, e, seen) and absent?(k, book, dname, p, seen) and
        absent?(k, book, dname, t, seen)

  defp absent_go?(k, book, dname, {:tensor, d, s}, seen),
    do: absent?(k, book, dname, d, seen) and absent?(k, book, dname, s, seen)

  defp absent_go?(k, book, dname, {:addi, a, b}, seen),
    do: absent?(k, book, dname, a, seen) and absent?(k, book, dname, b, seen)

  defp absent_go?(k, book, dname, {:muli, a, b}, seen),
    do: absent?(k, book, dname, a, seen) and absent?(k, book, dname, b, seen)

  defp absent_go?(k, book, dname, {:addt, t, u}, seen),
    do: absent?(k, book, dname, t, seen) and absent?(k, book, dname, u, seen)

  defp absent_go?(k, book, dname, {:toi64, t}, seen), do: absent?(k, book, dname, t, seen)

  defp absent_go?(k, book, dname, {:word, _, args}, seen),
    do: Enum.all?(args, &absent?(k, book, dname, &1, seen))

  defp absent_go?(k, book, dname, {:f32, _, args}, seen),
    do: Enum.all?(args, &absent?(k, book, dname, &1, seen))

  defp absent_go?(k, book, dname, {:scat, a, b}, seen),
    do: absent?(k, book, dname, a, seen) and absent?(k, book, dname, b, seen)

  defp absent_go?(k, book, dname, {:slen, a}, seen), do: absent?(k, book, dname, a, seen)

  defp absent_go?(k, book, dname, {:seq, a, b}, seen),
    do: absent?(k, book, dname, a, seen) and absent?(k, book, dname, b, seen)

  defp absent_go?(k, book, dname, {:bcat, a, b}, seen),
    do: absent?(k, book, dname, a, seen) and absent?(k, book, dname, b, seen)

  defp absent_go?(k, book, dname, {:blen, a}, seen), do: absent?(k, book, dname, a, seen)

  defp absent_go?(k, book, dname, {:beq, a, b}, seen),
    do: absent?(k, book, dname, a, seen) and absent?(k, book, dname, b, seen)

  defp absent_go?(k, book, dname, {:xlen, a}, seen), do: absent?(k, book, dname, a, seen)

  defp absent_go?(k, book, dname, {:xeq, a, b}, seen),
    do: absent?(k, book, dname, a, seen) and absent?(k, book, dname, b, seen)

  defp absent_go?(k, book, dname, {:bget, a, b}, seen),
    do: absent?(k, book, dname, a, seen) and absent?(k, book, dname, b, seen)

  defp absent_go?(k, book, dname, {:aget, a, b}, seen),
    do: absent?(k, book, dname, a, seen) and absent?(k, book, dname, b, seen)

  defp absent_go?(k, book, dname, {:btil, a, b}, seen),
    do: absent?(k, book, dname, a, seen) and absent?(k, book, dname, b, seen)

  defp absent_go?(k, book, dname, {:baft, a, b}, seen),
    do: absent?(k, book, dname, a, seen) and absent?(k, book, dname, b, seen)

  defp absent_go?(k, book, dname, {:bunc, a}, seen), do: absent?(k, book, dname, a, seen)
  defp absent_go?(k, book, dname, {:sbytes, a}, seen), do: absent?(k, book, dname, a, seen)

  defp absent_go?(k, book, dname, {:bsub, a, b, c}, seen),
    do:
      absent?(k, book, dname, a, seen) and absent?(k, book, dname, b, seen) and
        absent?(k, book, dname, c, seen)

  defp absent_go?(k, book, dname, {tag, ty, z, f, s}, seen) when tag in [:bfold, :afold],
    do:
      absent?(k, book, dname, ty, seen) and absent?(k, book, dname, z, seen) and
        absent?(k, book, dname, f, seen) and absent?(k, book, dname, s, seen)

  defp absent_go?(k, book, dname, {:bufty, e}, seen), do: absent?(k, book, dname, e, seen)

  defp absent_go?(k, book, dname, {:withbuf, e, n, i, r, f}, seen),
    do:
      absent?(k, book, dname, e, seen) and absent?(k, book, dname, n, seen) and
        absent?(k, book, dname, i, seen) and absent?(k, book, dname, r, seen) and
        absent?(k, book, dname, f, seen)

  defp absent_go?(k, book, dname, {:buflen, b}, seen), do: absent?(k, book, dname, b, seen)

  defp absent_go?(k, book, dname, {:bufget, b, i}, seen),
    do: absent?(k, book, dname, b, seen) and absent?(k, book, dname, i, seen)

  defp absent_go?(k, book, dname, {:bufset, b, i, v}, seen),
    do:
      absent?(k, book, dname, b, seen) and absent?(k, book, dname, i, seen) and
        absent?(k, book, dname, v, seen)

  defp absent_go?(k, book, dname, {:bufswap, b, i, v}, seen),
    do:
      absent?(k, book, dname, b, seen) and absent?(k, book, dname, i, seen) and
        absent?(k, book, dname, v, seen)

  defp absent_go?(k, book, dname, {:packi, a, b}, seen),
    do: absent?(k, book, dname, a, seen) and absent?(k, book, dname, b, seen)

  defp absent_go?(k, book, dname, {:bisim, s, t}, seen),
    do: absent?(k, book, dname, s, seen) and absent?(k, book, dname, t, seen)

  defp absent_go?(k, book, dname, {:def, n}, seen) do
    cond do
      n == dname -> false
      not data_name?(book, n) -> true
      MapSet.member?(seen, n) -> true
      true -> absent_decl?(k, book, dname, MapSet.put(seen, n), n)
    end
  end

  # No subterms: a variable, a sort, a literal, a hole.
  defp absent_go?(_k, _book, _dname, _, _seen), do: true

  defp absent_decl?(k, book, dname, seen, j) do
    case lookup_data(book, j) do
      {:ok, d} ->
        np = length(d.params)

        Enum.all?(d.ctors, fn c ->
          case drop_pis(np, c.type) do
            {:ok, rest} -> absent_tel?(k, book, dname, seen, rest)
            _ -> false
          end
        end)

      _ ->
        false
    end
  end

  defp drop_pis(0, t), do: {:ok, t}
  defp drop_pis(n, {:pi, _, _, _, b}) when n > 0, do: drop_pis(n - 1, b)
  defp drop_pis(_, _), do: :error

  defp absent_tel?(k, book, dname, seen, {:pi, _, a, _, b}),
    do: absent?(k, book, dname, a, seen) and absent_tel?(k, book, dname, seen, b)

  defp absent_tel?(_k, _book, _dname, _seen, _), do: true

  defp check_tel_pos(0, _book, _dname, _np, _ni, _t), do: {:error, @out_of_fuel}

  defp check_tel_pos(k, book, dname, np, ni, {:pi, _, a, _, b}) do
    if field_pos?(k, book, dname, a) do
      check_tel_pos(k - 1, book, dname, np, ni, b)
    else
      {:error, "constructor is not strictly positive"}
    end
  end

  defp check_tel_pos(k, book, dname, np, ni, t) do
    case whnf(k, book, t) do
      {:error, e} ->
        {:error, e}

      {:ok, t1} ->
        {_h, args} = apps(t1)

        cond do
          not is_d_type?(book, dname, t1) ->
            {:error, "constructor does not target the data type"}

          length(args) != np + ni ->
            {:error, "constructor target has the wrong number of arguments"}

          true ->
            :ok
        end
    end
  end

  # Constructor fields must be small types. Parameters are (A : Type) and
  # are skipped; a field of type Type would make the data type a large
  # inductive in Type, and match with motive Type would retract Type into it.
  defp check_ctor_fields(k, book, rs, gamma, np, {:pi, q, a, x, b}) when np > 0,
    do:
      check_ctor_fields(
        k,
        book,
        push_name(ext_rec(rs, false, false), x),
        ext(gamma, q, a),
        np - 1,
        b
      )

  defp check_ctor_fields(_k, _book, _rs, _gamma, np, _t) when np > 0,
    do: {:error, "constructor type has too few parameter binders"}

  defp check_ctor_fields(k, book, rs, gamma, 0, {:pi, q, a, x, b}) do
    with {:ok, _} <- check(k, book, rs, gamma, :spec, a, :typ),
         :ok <- if(Grade.kernel_qty(q) == :reuse, do: guard_copy(k, book, a), else: :ok),
         do:
           check_ctor_fields(
             k,
             book,
             push_name(ext_rec(rs, false, false), x),
             ext(gamma, q, a),
             0,
             b
           )
  end

  defp check_ctor_fields(_k, _book, _rs, _gamma, 0, _t), do: :ok

  defp check_ctor_rest(k, book, dname, np, ni, t), do: skip_params(k, book, dname, np, ni, np, t)

  defp skip_params(k, book, dname, np, ni, 0, t), do: check_tel_pos(k, book, dname, np, ni, t)

  defp skip_params(k, book, dname, np, ni, c, {:pi, _, _, _, b}) when c > 0,
    do: skip_params(k, book, dname, np, ni, c - 1, b)

  defp skip_params(_, _, _, _, _, c, _) when c > 0,
    do: {:error, "constructor type has too few parameter binders"}

  defp check_data(book, %{name: name, params: params, ctors: ctors} = d, k) do
    np = length(params)
    ni = length(Map.get(d, :indices, []))

    checked =
      Enum.reduce_while(ctors, :ok, fn c, :ok ->
        result =
          with :ok <- check_ty(k, book, empty_rec(), [], c.type),
               :ok <- grade_ctor(c.type),
               :ok <- check_ctor_fields(k, book, empty_rec(), [], np, c.type) do
            check_ctor_rest(k, book, name, np, ni, c.type)
          end

        case fail_at(d, "#{c.name} type", result) do
          :ok -> {:cont, :ok}
          err -> {:halt, err}
        end
      end)

    with :ok <- checked, do: fail_at(d, "declaration", unboxed_decl(book, d))
  end

  # `unboxed` is a representation constraint. The term is still `ctor`.
  # A grade pair is erased to affine before emit, so it stays a field.
  defp unboxed_decl(_book, %{unboxed: true, params: [_ | _]}),
    do: {:error, "unboxed data has parameters"}

  defp unboxed_decl(_book, %{unboxed: true, indices: [_ | _]}),
    do: {:error, "unboxed data is indexed"}

  defp unboxed_decl(book, %{unboxed: true, name: name, ctors: ctors}) do
    Enum.reduce_while(ctors, :ok, fn c, :ok ->
      case unboxed_fields(book, c.type, [name]) do
        :ok -> {:cont, :ok}
        err -> {:halt, err}
      end
    end)
  end

  defp unboxed_decl(_book, _d), do: :ok

  defp unboxed_fields(book, {:pi, q, a, _x, b}, stack) do
    if Grade.erase(q) == :erased do
      unboxed_fields(book, b, stack)
    else
      with :ok <- unboxed_type(book, a, stack), do: unboxed_fields(book, b, stack)
    end
  end

  defp unboxed_fields(_book, _ret, _stack), do: :ok

  defp unboxed_type(_book, {:word, {:ty, k}, []}, _stack) when k in [:u8, :u32, :u64], do: :ok
  defp unboxed_type(_book, :i64, _stack), do: :ok
  defp unboxed_type(_book, {:word, :bool, []}, _stack), do: :ok
  defp unboxed_type(_book, :slice, _stack), do: :ok

  defp unboxed_type(book, {:bufty, e}, _stack) do
    case buf_elem_kind(@fuel, book, e) do
      {:ok, _} -> :ok
      _ -> {:error, unboxed_field_msg()}
    end
  end

  defp unboxed_type(_book, {:word, {:optk, k}, []}, _stack) when k in [:u8, :u32, :u64, :i64],
    do: :ok

  defp unboxed_type(_book, {:word, :opt, [a]}, _stack) do
    if unboxed_opt?(a), do: :ok, else: {:error, unboxed_field_msg()}
  end

  defp unboxed_type(book, {:def, name}, stack) do
    cond do
      name in stack ->
        {:error, "unboxed data is recursive"}

      match?({:ok, %{unboxed: true}}, lookup_data(book, name)) ->
        {:ok, %{ctors: ctors}} = lookup_data(book, name)

        Enum.reduce_while(ctors, :ok, fn c, :ok ->
          case unboxed_fields(book, c.type, [name | stack]) do
            :ok -> {:cont, :ok}
            err -> {:halt, err}
          end
        end)

      true ->
        {:error, unboxed_field_msg()}
    end
  end

  defp unboxed_type(_book, _other, _stack), do: {:error, unboxed_field_msg()}

  defp unboxed_opt?({:word, {:ty, k}, []}) when k in [:u8, :u32, :u64], do: true
  defp unboxed_opt?(:i64), do: true
  defp unboxed_opt?({:word, :bool, []}), do: true
  defp unboxed_opt?(:slice), do: true
  defp unboxed_opt?(_), do: false

  defp unboxed_field_msg do
    "unboxed field is not a machine word, WBool, Slice, Opt of those, or unboxed data"
  end

  # Grades refine the kernel. The kernel runs first, so its message
  # stands when both would refuse. A book with no grade is not walked.
  # `check_def` already receives a de Bruijn book. A second `to_db`
  # would read `{:var, 0}` as a definition and count the use as zero.
  defp grade_of(%{mode: mode, type: ty, body: body}) do
    if Grade.any?(ty) or Grade.any?(body) do
      Grade.check(mode, ty, body)
    else
      :ok
    end
  end

  defp grade_type(mode, ty) do
    if Grade.any?(ty), do: Grade.closed(mode, ty), else: :ok
  end

  defp grade_ctor(ty) do
    if Grade.any?(ty), do: Grade.closed(:spec, ty), else: :ok
  end

  # Wrap match arms in the constructor telescope, which is how `checkSig`
  # receives a branch. `check_sig` still wraps on its own copy of the book.
  # Inference reads `book`, the undressed one, so a match still reduces by
  # substituting the open branch.
  @doc false
  def dress_book(book, fuel \\ @fuel) when is_list(book) and is_integer(fuel) do
    if book_mdata?(book) do
      dress_entries(book, book, fuel)
    else
      {:ok, book}
    end
  end

  defp book_mdata?({:mdata, _, _, _}), do: true
  defp book_mdata?({:mdata, _, _, _, _}), do: true
  defp book_mdata?(t) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.any?(&book_mdata?/1)
  defp book_mdata?(xs) when is_list(xs), do: Enum.any?(xs, &book_mdata?/1)
  defp book_mdata?(%{} = m), do: m |> Map.values() |> Enum.any?(&book_mdata?/1)
  defp book_mdata?(_), do: false

  defp dress_entries(book, entries, fuel) do
    Enum.reduce_while(entries, {:ok, []}, fn entry, {:ok, acc} ->
      case dress_entry(book, fuel, entry) do
        {:ok, entry} -> {:cont, {:ok, acc ++ [entry]}}
        err -> {:halt, err}
      end
    end)
  end

  defp dress_entry(book, fuel, %{kind: :data} = d) do
    with {:ok, indices} <- dress_binders(book, fuel, Map.get(d, :indices, [])),
         {:ok, ctors} <- dress_ctors(book, fuel, d.ctors) do
      {:ok, %{d | indices: indices, ctors: ctors}}
    end
  end

  defp dress_entry(book, fuel, %{mode: mode, type: ty, body: body} = d)
       when mode in [:run, :spec, :evidence] do
    with {:ok, ty} <- dress_term(book, fuel, [], :spec, ty),
         {:ok, body} <- dress_term(book, fuel, [], mode, body) do
      {:ok, %{d | type: ty, body: body}}
    end
  end

  defp dress_entry(_book, _fuel, other) do
    if book_mdata?(other), do: {:error, "dress: unsupported entry"}, else: {:ok, other}
  end

  defp dress_binders(book, fuel, binders) do
    Enum.reduce_while(binders, {:ok, []}, fn {q, x, a}, {:ok, acc} ->
      case dress_term(book, fuel, [], :spec, a) do
        {:ok, a} -> {:cont, {:ok, acc ++ [{q, x, a}]}}
        err -> {:halt, err}
      end
    end)
  end

  defp dress_ctors(book, fuel, ctors) do
    Enum.reduce_while(ctors, {:ok, []}, fn c, {:ok, acc} ->
      case dress_term(book, fuel, [], :spec, c.type) do
        {:ok, ty} -> {:cont, {:ok, acc ++ [%{c | type: ty}]}}
        err -> {:halt, err}
      end
    end)
  end

  defp dress_list(book, fuel, gamma, mode, ts) do
    Enum.reduce_while(ts, {:ok, []}, fn t, {:ok, acc} ->
      case dress_term(book, fuel, gamma, mode, t) do
        {:ok, t} -> {:cont, {:ok, acc ++ [t]}}
        err -> {:halt, err}
      end
    end)
  end

  defp dress_term(_book, _fuel, _gamma, _mode, t)
       when t in [:typ, :nat, :ze, :unit, :one, :empty, :rfl, :ivl, :i0, :i1, :i64, :f32ty],
       do: {:ok, t}

  defp dress_term(_book, _fuel, _gamma, _mode, {:var, i}) when is_integer(i), do: {:ok, {:var, i}}

  defp dress_term(_book, _fuel, _gamma, _mode, {:def, name}) when is_binary(name),
    do: {:ok, {:def, name}}

  defp dress_term(_book, _fuel, _gamma, _mode, {:nat, n}) when is_integer(n) and n >= 0,
    do: {:ok, {:nat, n}}

  defp dress_term(book, fuel, gamma, mode, {:su, t}) do
    with {:ok, t} <- dress_term(book, fuel, gamma, mode, t), do: {:ok, {:su, t}}
  end

  defp dress_term(book, fuel, gamma, _mode, {:pi, q, a, x, b}) do
    with {:ok, a1} <- dress_term(book, fuel, gamma, :spec, a),
         {:ok, b1} <- dress_term(book, fuel, ext(gamma, q, a), :spec, b) do
      {:ok, {:pi, q, a1, x, b1}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:lam, q, a, x, t}) do
    with {:ok, a1} <- dress_term(book, fuel, gamma, :spec, a),
         {:ok, t1} <- dress_term(book, fuel, ext(gamma, q, a), mode, t) do
      {:ok, {:lam, q, a1, x, t1}}
    end
  end

  # An erased argument is checked in spec. Switch only when dressing
  # the argument infers a scrutinee or an equation, which is where an
  # erased variable is refused in evidence.
  defp dress_term(book, fuel, gamma, mode, {:app, f, a}) do
    with {:ok, am} <- arg_mode(book, fuel, gamma, mode, f, a),
         {:ok, f} <- dress_term(book, fuel, gamma, mode, f),
         {:ok, a} <- dress_term(book, fuel, gamma, am, a) do
      {:ok, {:app, f, a}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:mdata, e, p, bs}) when is_list(bs) do
    with {:ok, e1} <- dress_term(book, fuel, gamma, mode, e),
         {:ok, ty} <- scrut_ty(book, fuel, gamma, mode, e),
         {:ok, {d, dname, params, _idxs}} <-
           view_data(fuel, book, ty, names_of(empty_rec(), gamma)),
         {:ok, p1} <- dress_term(book, fuel, mot_gamma(gamma, d, dname, params), :spec, p),
         {:ok, bs1} <- dress_arms(book, fuel, gamma, mode, d, params, bs) do
      {:ok, {:mdata, e1, p1, bs1}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:mnat, e, p, z, s}) do
    with {:ok, e1} <- dress_term(book, fuel, gamma, mode, e),
         {:ok, p1} <- dress_term(book, fuel, ext(gamma, :affine, :nat), :spec, p),
         {:ok, z1} <- dress_term(book, fuel, gamma, mode, z),
         {:ok, s1} <- dress_term(book, fuel, ext(gamma, pred_qty(gamma, e), :nat), mode, s) do
      {:ok, {:mnat, e1, p1, z1, s1}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:memp, e, p}) do
    with {:ok, e1} <- dress_term(book, fuel, gamma, mode, e),
         {:ok, p1} <- dress_term(book, fuel, ext(gamma, :affine, :empty), :spec, p) do
      {:ok, {:memp, e1, p1}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:munit, e, p, u}) do
    with {:ok, e1} <- dress_term(book, fuel, gamma, mode, e),
         {:ok, p1} <- dress_term(book, fuel, ext(gamma, :affine, :unit), :spec, p),
         {:ok, u1} <- dress_term(book, fuel, gamma, mode, u) do
      {:ok, {:munit, e1, p1, u1}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:idt, a, x, y}) do
    with {:ok, a} <- dress_term(book, fuel, gamma, :spec, a),
         {:ok, x} <- dress_term(book, fuel, gamma, mode, x),
         {:ok, y} <- dress_term(book, fuel, gamma, mode, y) do
      {:ok, {:idt, a, x, y}}
    end
  end

  defp dress_term(book, fuel, gamma, _mode, {:pathp, x, a, a0, a1}) do
    with {:ok, a_d} <- dress_term(book, fuel, ext(gamma, :reuse, :ivl), :spec, a),
         {:ok, a0_d} <- dress_term(book, fuel, gamma, :spec, a0),
         {:ok, a1_d} <- dress_term(book, fuel, gamma, :spec, a1) do
      {:ok, {:pathp, x, a_d, a0_d, a1_d}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:plam, x, t}) do
    with {:ok, t1} <- dress_term(book, fuel, ext(gamma, :reuse, :ivl), mode, t) do
      {:ok, {:plam, x, t1}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:papp, p, r}) do
    with {:ok, p1} <- dress_term(book, fuel, gamma, mode, p),
         {:ok, r1} <- dress_term(book, fuel, gamma, mode, r) do
      {:ok, {:papp, p1, r1}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:coe, r, s, i, a, e}) do
    with {:ok, r1} <- dress_term(book, fuel, gamma, mode, r),
         {:ok, s1} <- dress_term(book, fuel, gamma, mode, s),
         {:ok, a1} <- dress_term(book, fuel, ext(gamma, :reuse, :ivl), :spec, a),
         {:ok, e1} <- dress_term(book, fuel, gamma, mode, e) do
      {:ok, {:coe, r1, s1, i, a1, e1}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}) do
    gamma_i = ext(gamma, :reuse, :ivl)

    with {:ok, r1} <- dress_term(book, fuel, gamma, mode, r),
         {:ok, s1} <- dress_term(book, fuel, gamma, mode, s),
         {:ok, a1} <- dress_term(book, fuel, gamma_i, :spec, a),
         {:ok, x1} <- dress_term(book, fuel, gamma, mode, x),
         {:ok, u01} <- dress_term(book, fuel, gamma_i, mode, u0),
         {:ok, u11} <- dress_term(book, fuel, gamma_i, mode, u1),
         {:ok, c1} <- dress_term(book, fuel, gamma_i, mode, c) do
      {:ok, {:hcom, r1, s1, j, a1, x1, k0, u01, k1, u11, jc, c1}}
    end
  end

  defp dress_term(book, fuel, gamma, _mode, {:trunc, a}) do
    with {:ok, a1} <- dress_term(book, fuel, gamma, :spec, a) do
      {:ok, {:trunc, a1}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:tinc, a}) do
    with {:ok, a1} <- dress_term(book, fuel, gamma, mode, a) do
      {:ok, {:tinc, a1}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:tsquash, x, y, r}) do
    with {:ok, x1} <- dress_term(book, fuel, gamma, mode, x),
         {:ok, y1} <- dress_term(book, fuel, gamma, mode, y),
         {:ok, r1} <- dress_term(book, fuel, gamma, mode, r) do
      {:ok, {:tsquash, x1, y1, r1}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:trec, a, b, h, f, e}) do
    with {:ok, a1} <- dress_term(book, fuel, gamma, :spec, a),
         {:ok, b1} <- dress_term(book, fuel, gamma, :spec, b),
         {:ok, h1} <- dress_term(book, fuel, gamma, mode, h),
         {:ok, f1} <- dress_term(book, fuel, gamma, mode, f),
         {:ok, e1} <- dress_term(book, fuel, gamma, mode, e) do
      {:ok, {:trec, a1, b1, h1, f1, e1}}
    end
  end

  defp dress_term(book, fuel, gamma, _mode, {:quot, a, r}) do
    with {:ok, a1} <- dress_term(book, fuel, gamma, :spec, a),
         {:ok, r1} <- dress_term(book, fuel, gamma, :spec, r) do
      {:ok, {:quot, a1, r1}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:qcls, a}) do
    with {:ok, a1} <- dress_term(book, fuel, gamma, mode, a) do
      {:ok, {:qcls, a1}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:qeq, a, b, rel, r}) do
    with {:ok, a1} <- dress_term(book, fuel, gamma, mode, a),
         {:ok, b1} <- dress_term(book, fuel, gamma, mode, b),
         {:ok, rel1} <- dress_term(book, fuel, gamma, mode, rel),
         {:ok, r1} <- dress_term(book, fuel, gamma, mode, r) do
      {:ok, {:qeq, a1, b1, rel1, r1}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:qsquash, p, q, r}) do
    with {:ok, p1} <- dress_term(book, fuel, gamma, mode, p),
         {:ok, q1} <- dress_term(book, fuel, gamma, mode, q),
         {:ok, r1} <- dress_term(book, fuel, gamma, mode, r) do
      {:ok, {:qsquash, p1, q1, r1}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:qind, a, r, b, h, f, resp, e}) do
    with {:ok, a1} <- dress_term(book, fuel, gamma, :spec, a),
         {:ok, r1} <- dress_term(book, fuel, gamma, :spec, r),
         {:ok, b1} <- dress_term(book, fuel, gamma, :spec, b),
         {:ok, h1} <- dress_term(book, fuel, gamma, mode, h),
         {:ok, f1} <- dress_term(book, fuel, gamma, mode, f),
         {:ok, resp1} <- dress_term(book, fuel, gamma, mode, resp),
         {:ok, e1} <- dress_term(book, fuel, gamma, mode, e) do
      {:ok, {:qind, a1, r1, b1, h1, f1, resp1, e1}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:pdiscr, b, p}) do
    with {:ok, b1} <- dress_term(book, fuel, gamma, :spec, b),
         {:ok, p1} <- dress_term(book, fuel, gamma, mode, p) do
      {:ok, {:pdiscr, b1, p1}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:rwt, eq, p, t}) do
    with {:ok, eq1} <- dress_term(book, fuel, gamma, rwt_mode(mode), eq),
         {:ok, et} <- scrut_ty(book, fuel, gamma, rwt_mode(mode), eq),
         {:ok, {a, _l, _r}} <- view_id(fuel, book, et, names_of(empty_rec(), gamma)),
         {:ok, p1} <- dress_term(book, fuel, ext(gamma, :affine, a), :spec, p),
         {:ok, t1} <- dress_term(book, fuel, gamma, mode, t) do
      {:ok, {:rwt, eq1, p1, t1}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:ann, e, a}) do
    with {:ok, e} <- dress_term(book, fuel, gamma, mode, e),
         {:ok, a} <- dress_term(book, fuel, gamma, :spec, a) do
      {:ok, {:ann, e, a}}
    end
  end

  defp dress_term(book, fuel, gamma, _mode, {:prod, a, b}) do
    with {:ok, a} <- dress_term(book, fuel, gamma, :spec, a),
         {:ok, b} <- dress_term(book, fuel, gamma, :spec, b) do
      {:ok, {:prod, a, b}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:pair, a, b}) do
    with {:ok, a} <- dress_term(book, fuel, gamma, mode, a),
         {:ok, b} <- dress_term(book, fuel, gamma, mode, b) do
      {:ok, {:pair, a, b}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:letp, e, t}) do
    with {:ok, e1} <- dress_term(book, fuel, gamma, mode, e),
         {:ok, et} <- scrut_ty(book, fuel, gamma, mode, e),
         {:ok, {a, b}} <- view_prod(fuel, book, et, names_of(empty_rec(), gamma)),
         gamma2 = ext(ext(gamma, :affine, a), :affine, Subst.wk(b)),
         {:ok, t1} <- dress_term(book, fuel, gamma2, mode, t) do
      {:ok, {:letp, e1, t1}}
    end
  end

  defp dress_term(book, fuel, gamma, _mode, {:nu, f}) do
    knd =
      case nu_kind(f) do
        {:ok, knd} -> knd
        _ -> :typ
      end

    with {:ok, f} <- dress_term(book, fuel, ext(gamma, :affine, knd), :spec, f) do
      {:ok, {:nu, f}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:unf, s, f}) do
    with {:ok, s} <- dress_term(book, fuel, gamma, mode, s),
         {:ok, f} <- dress_term(book, fuel, gamma, mode, f) do
      {:ok, {:unf, s, f}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:ucons, s}) do
    with {:ok, s} <- dress_term(book, fuel, gamma, mode, s), do: {:ok, {:ucons, s}}
  end

  defp dress_term(book, fuel, gamma, mode, {:tensor, a, b}) do
    with {:ok, a} <- dress_term(book, fuel, gamma, mode, a),
         {:ok, b} <- dress_term(book, fuel, gamma, mode, b) do
      {:ok, {:tensor, a, b}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:addi, a, b}) do
    with {:ok, a} <- dress_term(book, fuel, gamma, mode, a),
         {:ok, b} <- dress_term(book, fuel, gamma, mode, b) do
      {:ok, {:addi, a, b}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:muli, a, b}) do
    with {:ok, a} <- dress_term(book, fuel, gamma, mode, a),
         {:ok, b} <- dress_term(book, fuel, gamma, mode, b) do
      {:ok, {:muli, a, b}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:addt, a, b}) do
    with {:ok, a} <- dress_term(book, fuel, gamma, mode, a),
         {:ok, b} <- dress_term(book, fuel, gamma, mode, b) do
      {:ok, {:addt, a, b}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:toi64, t}) do
    with {:ok, t} <- dress_term(book, fuel, gamma, mode, t), do: {:ok, {:toi64, t}}
  end

  defp dress_term(book, fuel, gamma, mode, {:packi, a, b}) do
    with {:ok, a} <- dress_term(book, fuel, gamma, mode, a),
         {:ok, b} <- dress_term(book, fuel, gamma, mode, b) do
      {:ok, {:packi, a, b}}
    end
  end

  defp dress_term(book, fuel, gamma, mode, {:word, op, args}) when is_list(args) do
    with {:ok, args} <- dress_list(book, fuel, gamma, mode, args), do: {:ok, {:word, op, args}}
  end

  defp dress_term(book, fuel, gamma, mode, {:f32, op, args}) when is_list(args) do
    with {:ok, args} <- dress_list(book, fuel, gamma, mode, args), do: {:ok, {:f32, op, args}}
  end

  defp dress_term(_book, _fuel, _gamma, _mode, _other), do: {:error, "dress: unsupported term"}

  defp arg_mode(book, fuel, gamma, mode, f, a) do
    if mode_sensitive?(a) do
      case infer(fuel, book, empty_rec(), gamma, mode, f) do
        {:ok, {ft, _uses}} ->
          case view_pi(fuel, book, ft, names_of(empty_rec(), gamma)) do
            {:ok, {q, _a, _b}} ->
              {:ok, field_mode(q, mode)}

            {:error, msg} ->
              if out_of_fuel?(msg), do: {:error, msg}, else: {:ok, mode}
          end

        {:error, msg} = err ->
          if out_of_fuel?(msg), do: err, else: {:ok, mode}
      end
    else
      {:ok, mode}
    end
  end

  # Dress infers a match scrutinee, a let scrutinee, and a rewrite
  # equation. A bare variable is copied, so it does not need the switch.
  defp mode_sensitive?({:mdata, _, _, _}), do: true
  defp mode_sensitive?({:mdata, _, _, _, _}), do: true
  defp mode_sensitive?({:letp, _, _}), do: true
  defp mode_sensitive?({:letp, _, _, _, _}), do: true
  defp mode_sensitive?({:rwt, _, _, _}), do: true
  defp mode_sensitive?({:rwt, _, _, _, _}), do: true

  defp mode_sensitive?(t) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.any?(&mode_sensitive?/1)

  defp mode_sensitive?(xs) when is_list(xs), do: Enum.any?(xs, &mode_sensitive?/1)
  defp mode_sensitive?(%{} = m), do: m |> Map.values() |> Enum.any?(&mode_sensitive?/1)
  defp mode_sensitive?(_), do: false

  defp scrut_ty(_book, _fuel, gamma, _mode, {:var, i}) when is_integer(i) do
    case bound(gamma, i) do
      {:ok, {_q, ty}} -> {:ok, ty}
      err -> err
    end
  end

  defp scrut_ty(book, fuel, gamma, mode, e) do
    case infer(fuel, book, empty_rec(), gamma, mode, e) do
      {:ok, {ty, _uses}} -> {:ok, ty}
      err -> err
    end
  end

  defp mot_gamma(gamma, d, dname, params) do
    case Map.get(d, :indices, []) do
      [] -> ext(gamma, :affine, Subst.apps_from({:def, dname}, params))
      [{q, _x, t} | _] -> ext(gamma, q, t)
    end
  end

  defp tel_gamma(gamma, {:pi, q, a, _x, b}), do: tel_gamma(ext(gamma, q, a), b)
  defp tel_gamma(gamma, _), do: gamma

  defp dress_arms(book, fuel, gamma, mode, d, params, bs) do
    Enum.reduce_while(bs, {:ok, []}, fn
      {cname, ar, body}, {:ok, acc} when is_binary(cname) and is_integer(ar) ->
        case Enum.find(d.ctors, &(&1.name == cname)) do
          nil ->
            {:halt, {:error, "dress: missing constructor " <> cname}}

          c ->
            case dress_arm(book, fuel, gamma, mode, c, params, body) do
              {:ok, body} -> {:cont, {:ok, acc ++ [{cname, ar, body}]}}
              err -> {:halt, err}
            end
        end

      _other, {:ok, _acc} ->
        {:halt, {:error, "dress: branch"}}
    end)
  end

  defp dress_arm(book, fuel, gamma, mode, c, params, body) do
    with {:ok, rest} <- inst_params(fuel, book, c.type, params),
         gamma1 = tel_gamma(gamma, rest),
         {:ok, body} <- dress_term(book, fuel, gamma1, mode, body),
         {:ok, rest} <- dress_term(book, fuel, gamma, :spec, rest) do
      {:ok, wrap_tel(rest, body)}
    end
  end
end
