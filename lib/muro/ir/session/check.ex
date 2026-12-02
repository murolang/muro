defmodule Muro.IR.Session.Check do
  @moduledoc """
  Validates a `Muro.IR.Session` image and its machines.

  `check/1` walks every end and every dual template of the IR. Each has a
  name and distinct string parameters. Every node of a protocol is a
  labelled form with a string step. Every recursion variable is bound by
  an enclosing `rec`. Every jump names an end or a dual of the IR and
  carries an argument list. A jump whose arity is not the parameter list
  is kept: the machine sticks there. Every case has at least one arm and
  no tag twice.

  `check_machine/1` walks one `Muro.IR.Session.Machine`. State ids are
  `0..n-1` in order, each once. Labels are distinct and count per label
  base. Each state's kind is an action, its direction is the kind's, and
  its type, binder, and bound have the kind's shape: a payload state has
  one continuation, a split state two. The entry transition exists and
  `start` is its resting position. Every transition reaches a state that
  exists, carries jumps that are `{params, args}` lists, and is not a
  refusal. A case has arms with distinct tags. Every name a bound or a
  case reads is a parameter, a binder, or a parameter a jump rebinds.
  Every state is reachable from the entry.

  Both return `:ok` or `{:error, messages}`.
  """

  alias Muro.IR.Session
  alias Muro.IR.Session.Machine

  @binders ~w(dsend drecv esend erecv isend irecv)a

  @doc "Check the ends and dual templates of a session IR."
  def check(%Session{sessions: sessions, duals: duals}) do
    names = Enum.map(sessions, &Map.get(&1, :name))
    dual_names = Map.keys(duals)

    arity =
      Map.new(sessions, fn s -> {{:sess, s.name}, length(List.wrap(s.params))} end)
      |> Map.merge(for({n, {ps, _}} <- duals, into: %{}, do: {{:dual, n}, length(List.wrap(ps))}))

    ctx = %{arity: arity}

    errors =
      dups(names, "duplicate session") ++
        Enum.flat_map(sessions, &check_end(&1, ctx)) ++
        Enum.flat_map(duals, fn {name, entry} -> check_dual(name, entry, dual_names, ctx) end)

    result(errors)
  end

  def check(_other), do: {:error, ["not a session IR"]}

  defp check_end(sess, ctx) do
    name = Map.get(sess, :name)
    where = "session #{inspect(name)}"

    head =
      cond do
        not is_binary(name) -> ["#{where}: name is not a string"]
        not is_binary(Map.get(sess, :end_step)) -> ["#{where}: end step is not a string"]
        not is_binary(Map.get(sess, :file)) -> ["#{where}: file is not a string"]
        not is_integer(Map.get(sess, :line)) -> ["#{where}: line is not an integer"]
        true -> []
      end

    head ++
      params_errors(Map.get(sess, :params), where) ++ proto(Map.get(sess, :proto), [], where, ctx)
  end

  defp check_dual(name, {params, proto}, _names, ctx) when is_binary(name) do
    where = "dual #{name}"
    params_errors(params, where) ++ proto(proto, [], where, ctx)
  end

  defp check_dual(name, _entry, _names, _ctx), do: ["dual #{inspect(name)}: ill-formed template"]

  defp params_errors(params, where) when is_list(params) do
    if Enum.all?(params, &is_binary/1),
      do: dups(params, "#{where}: duplicate parameter"),
      else: ["#{where}: a parameter is not a string"]
  end

  defp params_errors(_params, where), do: ["#{where}: parameters are not a list"]

  defp proto({:end, step}, _recs, where, _ctx), do: step_errors(step, where)

  defp proto({tag, step, _ty, cont}, recs, where, ctx) when tag in [:send, :recv],
    do: step_errors(step, where) ++ proto(cont, recs, where, ctx)

  defp proto({tag, step, name, _x, cont}, recs, where, ctx)
       when tag in [:dsend, :drecv, :esend, :erecv] do
    step_errors(step, where) ++ binder_errors(name, tag, where) ++ proto(cont, recs, where, ctx)
  end

  defp proto({tag, step, name, l, r}, recs, where, ctx) when tag in [:isend, :irecv] do
    step_errors(step, where) ++
      binder_errors(name, tag, where) ++ proto(l, recs, where, ctx) ++ proto(r, recs, where, ctx)
  end

  defp proto({tag, step, l, r}, recs, where, ctx) when tag in [:choose, :branch],
    do: step_errors(step, where) ++ proto(l, recs, where, ctx) ++ proto(r, recs, where, ctx)

  defp proto({:rec, name, body}, recs, where, ctx), do: proto(body, [name | recs], where, ctx)

  defp proto({:svar, name}, recs, where, _ctx) do
    if name in recs, do: [], else: ["#{where}: dangling recursion variable #{name}"]
  end

  defp proto({:sjump, target, args}, _recs, where, ctx) do
    key =
      case target do
        {:dual, n} -> {:dual, to_string(n)}
        n when is_binary(n) or is_atom(n) -> {:sess, to_string(n)}
        _ -> nil
      end

    cond do
      not Map.has_key?(ctx.arity, key) -> ["#{where}: jump to unknown session #{inspect(target)}"]
      not is_list(args) -> ["#{where}: jump to #{inspect(target)} has no argument list"]
      true -> []
    end
  end

  defp proto({:case, _scrut, arms}, recs, where, ctx) when is_list(arms) and arms != [] do
    tags = Enum.map(arms, fn {tag, _} -> to_string(tag) end)

    dups(tags, "#{where}: case tag") ++
      Enum.flat_map(arms, fn {_tag, p} -> proto(p, recs, where, ctx) end)
  end

  defp proto({:case, _scrut, _arms}, _recs, where, _ctx), do: ["#{where}: case with no arm"]

  defp proto(other, _recs, where, _ctx),
    do: ["#{where}: ill-formed node #{inspect(other, limit: 4)}"]

  defp step_errors(step, _where) when is_binary(step), do: []
  defp step_errors(step, where), do: ["#{where}: step #{inspect(step)} is not a string"]

  defp binder_errors(nil, tag, where), do: ["#{where}: #{tag} has no binder"]
  defp binder_errors(_name, _tag, _where), do: []

  @doc "Check one lowered machine."
  def check_machine(%Machine{} = m) do
    where = "machine #{inspect(m.name)}"
    ids = Enum.map(m.states, &Map.get(&1, :id))
    by_id = Map.new(m.states, &{Map.get(&1, :id), &1})

    names =
      MapSet.new(
        List.wrap(m.params) ++
          for(st <- m.states, is_binary(Map.get(st, :binder)), do: st.binder) ++
          jump_params(m)
      )

    ctx = %{by_id: by_id, names: names, where: where}

    errors =
      params_errors(m.params, where) ++
        id_errors(ids, where) ++
        label_errors(m.states, where) ++
        start_errors(m, ctx) ++
        Enum.flat_map(m.states, &state_errors(&1, ctx)) ++
        reach_errors(m, ctx)

    result(errors)
  end

  def check_machine(_other), do: {:error, ["not a session machine"]}

  defp id_errors(ids, where) do
    case dups(ids, "#{where}: duplicate state id") do
      [] ->
        if ids == Enum.to_list(0..(length(ids) - 1)//1),
          do: [],
          else: ["#{where}: state ids are not 0..#{length(ids) - 1} in order"]

      errs ->
        errs
    end
  end

  defp label_errors(states, where) do
    labels = Enum.map(states, &Map.get(&1, :label))

    counted =
      states
      |> Enum.reduce({%{}, []}, fn st, {counts, errs} ->
        case safe_base(Map.get(st, :kind)) do
          nil ->
            {counts, errs}

          base ->
            n = Map.get(counts, base, 0) + 1
            want = base <> Integer.to_string(n)

            errs =
              if Map.get(st, :label) == want,
                do: errs,
                else:
                  errs ++ ["#{where}: state #{st.id} label #{inspect(st.label)} is not #{want}"]

            {Map.put(counts, base, n), errs}
        end
      end)
      |> elem(1)

    dups(labels, "#{where}: duplicate label") ++ counted
  end

  defp safe_base(kind) do
    if kind in Session.kinds(), do: Session.label_base(kind), else: nil
  end

  defp start_errors(%Machine{start: start, entry: entry}, ctx) do
    norm = Session.normalize(entry)

    cond do
      norm != start ->
        ["#{ctx.where}: start #{inspect(start)} is not the entry #{inspect(entry)}"]

      true ->
        dest_errors(entry, "entry", ctx)
    end
  end

  defp state_errors(st, ctx) do
    id = Map.get(st, :id)
    kind = Map.get(st, :kind)
    where = "#{ctx.where}: state #{inspect(id)}"

    if kind in Session.kinds() do
      shape_errors(st, kind, where) ++
        bound_errors(st, kind, where, ctx) ++ trans_errors(st, kind, ctx)
    else
      ["#{where}: kind #{inspect(kind)} is not an action"]
    end
  end

  defp shape_errors(st, kind, where) do
    dir = if Map.get(st, :dir) == Session.dir(kind), do: [], else: ["#{where}: direction"]

    binder =
      case {kind in @binders, Map.get(st, :binder)} do
        {true, b} when is_binary(b) -> []
        {false, nil} -> []
        {true, _} -> ["#{where}: #{kind} needs a binder"]
        {false, _} -> ["#{where}: #{kind} binds nothing"]
      end

    ty =
      case {kind, Map.get(st, :ty)} do
        {k, :nat} when k in [:esend, :erecv] -> []
        {k, _} when k in [:esend, :erecv] -> ["#{where}: evidence is a nat"]
        {k, :bit} when k in [:isend, :irecv] -> []
        {k, _} when k in [:isend, :irecv] -> ["#{where}: an index is a bit"]
        {k, :pick} when k in [:choose, :branch] -> []
        {k, _} when k in [:choose, :branch] -> ["#{where}: a choice is a pick"]
        {_, nil} -> ["#{where}: payload has no type"]
        _ -> []
      end

    step = if is_binary(Map.get(st, :step)), do: [], else: ["#{where}: step is not a string"]
    dir ++ binder ++ ty ++ step
  end

  defp bound_errors(st, kind, where, ctx) do
    case {kind in [:esend, :erecv], Map.get(st, :bound)} do
      {false, nil} ->
        []

      {false, _} ->
        ["#{where}: #{kind} has no bound"]

      {true, nil} ->
        []

      {true, bound} ->
        for v <- ix_vars(bound, []), not MapSet.member?(ctx.names, v) do
          "#{where}: bound reads unknown name #{v}"
        end
    end
  end

  defp trans_errors(st, kind, ctx) do
    where = "state #{st.id}"

    if kind in Session.payload_kinds() do
      if is_nil(Map.get(st, :dest)) or not is_nil(Map.get(st, :left)) or
           not is_nil(Map.get(st, :right)) do
        ["#{ctx.where}: #{where} needs one continuation"]
      else
        dest_errors(st.dest, where, ctx)
      end
    else
      if not is_nil(Map.get(st, :dest)) or is_nil(Map.get(st, :left)) or
           is_nil(Map.get(st, :right)) do
        ["#{ctx.where}: #{where} needs two continuations"]
      else
        dest_errors(st.left, where <> " left", ctx) ++
          dest_errors(st.right, where <> " right", ctx)
      end
    end
  end

  defp dest_errors({:at, id, jumps}, where, ctx) do
    target =
      if Map.has_key?(ctx.by_id, id),
        do: [],
        else: ["#{ctx.where}: #{where} targets missing state #{inspect(id)}"]

    target ++ jumps_errors(jumps, where, ctx)
  end

  defp dest_errors({tag, jumps}, where, ctx) when tag in [:done, :stuck],
    do: jumps_errors(jumps, where, ctx)

  defp dest_errors({:case, scrut, arms, jumps}, where, ctx) when is_list(arms) and arms != [] do
    tags = Enum.map(arms, fn {tag, _} -> tag end)

    scrut_errs =
      if is_binary(scrut) and not MapSet.member?(ctx.names, scrut),
        do: ["#{ctx.where}: #{where} case reads unknown name #{scrut}"],
        else: []

    scrut_errs ++
      dups(tags, "#{ctx.where}: #{where} case tag") ++
      jumps_errors(jumps, where, ctx) ++
      Enum.flat_map(arms, fn {tag, d} -> dest_errors(d, "#{where} arm #{tag}", ctx) end)
  end

  defp dest_errors({:case, _, _, _}, where, ctx), do: ["#{ctx.where}: #{where} case with no arm"]

  defp dest_errors({:error, msg}, where, ctx),
    do: ["#{ctx.where}: #{where} is refused (#{msg})"]

  defp dest_errors(other, where, ctx),
    do: ["#{ctx.where}: #{where} transition #{inspect(other, limit: 4)}"]

  defp jumps_errors(jumps, where, ctx) when is_list(jumps) do
    Enum.flat_map(jumps, fn
      {params, args} when is_list(params) and is_list(args) ->
        []

      jump ->
        ["#{ctx.where}: #{where} jump #{inspect(jump, limit: 4)}"]
    end)
  end

  defp jumps_errors(_jumps, where, ctx), do: ["#{ctx.where}: #{where} jumps are not a list"]

  defp reach_errors(%Machine{entry: entry, states: states}, ctx) do
    seen = reach(Session.targets(entry), ctx.by_id, MapSet.new())

    for st <- states, not MapSet.member?(seen, st.id) do
      "#{ctx.where}: state #{st.id} is unreachable"
    end
  end

  defp reach([], _by_id, seen), do: seen

  defp reach([id | rest], by_id, seen) do
    cond do
      MapSet.member?(seen, id) ->
        reach(rest, by_id, seen)

      st = Map.get(by_id, id) ->
        next = st |> Session.transitions() |> Enum.flat_map(&Session.targets/1)
        reach(next ++ rest, by_id, MapSet.put(seen, id))

      true ->
        reach(rest, by_id, seen)
    end
  end

  defp jump_params(%Machine{entry: entry, states: states}) do
    dests = [entry | Enum.flat_map(states, &Session.transitions/1)]
    Enum.flat_map(dests, &dest_params/1)
  end

  defp dest_params({:case, _s, arms, jumps}),
    do: jumps_params(jumps) ++ Enum.flat_map(arms, fn {_, d} -> dest_params(d) end)

  defp dest_params({_tag, _id, jumps}) when is_list(jumps), do: jumps_params(jumps)
  defp dest_params({_tag, jumps}) when is_list(jumps), do: jumps_params(jumps)
  defp dest_params(_), do: []

  defp jumps_params(jumps) do
    Enum.flat_map(jumps, fn
      {params, _args} when is_list(params) -> Enum.map(params, &to_string/1)
      _ -> []
    end)
  end

  defp ix_vars({:var, n}, acc), do: [to_string(n) | acc]

  defp ix_vars(term, acc) when is_tuple(term),
    do: term |> Tuple.to_list() |> Enum.reduce(acc, &ix_vars/2)

  defp ix_vars(list, acc) when is_list(list), do: Enum.reduce(list, acc, &ix_vars/2)
  defp ix_vars(_term, acc), do: acc

  defp dups(list, what) do
    list
    |> Enum.frequencies()
    |> Enum.filter(fn {_, n} -> n > 1 end)
    |> Enum.map(fn {x, _} -> "#{what} #{inspect(x)}" end)
    |> Enum.sort()
  end

  defp result([]), do: :ok
  defp result(errors), do: {:error, Enum.uniq(errors)}
end
