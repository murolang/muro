defmodule Muro.IR.Session.Check do
  @moduledoc """
  Validates a `Muro.IR.Session` image and its machines.

  `check/1` walks every end and every dual template of the IR. Each has a
  name and distinct string parameters. A session entry that is not a map
  is an error, not a raise. Every node of a protocol is a labelled form
  with a string step. Every recursion variable is bound by an enclosing
  `rec`. Every jump names an end or a dual of the IR and carries an
  argument list. `check/1` does not compare the length of that list to
  the target's parameters. `Muro.IR.Session` follows the jump either way.
  A backend may stick when the counts differ: the Go stepper keeps the
  cloned environment and moves to the stuck state. Every case has at
  least one arm and no tag twice.

  `check_machine/1` walks one `Muro.IR.Session.Machine`. State ids are
  `0..n-1` in order, each once. Labels are distinct and count per label
  base. Each state's kind is an action, its direction is the kind's, and
  its type, binder, and bound have the kind's shape: a payload state has
  one continuation, a split state two. The entry transition exists and
  `start` is its resting position. Every transition reaches a state that
  exists, carries jumps that are `{params, args}` lists, and is not a
  refusal. `check_machine/1` also does not compare a jump's argument
  count to its parameter list. A case has arms with distinct tags. Every
  name a bound or a case reads is in scope on every path that reaches
  it: the session's parameters at entry, each binder of a state already
  taken, and the parameters a jump rebinds at its destination. A `:raw`
  scrutinee `{:name, n}` is checked the same way as a string name. A
  `:run` scrutinee `{:run, fname, n}` is checked as the name `n`. Incoming
  scopes are the intersection of the paths that reach a state, so a
  back-edge does not leak a later binder. Every state is reachable from
  the entry.

  A state of a choreography participant also carries `peer` and
  `labels`. A plain state has neither. A `send` or `recv` names its peer
  role and one message label. A `choose` has peer `:all` and a `branch`
  names the chooser. Both have two labels or more, and a split with more
  than two continues on its right to a split of the same kind and peer
  that offers the remaining labels. No other kind has a peer.

  `check_choreography/1` checks the participants of a choreography:
  distinct string roles, one participant per role in that order, a
  choice with two or more distinct labels, and each participant's
  protocol, where every node may be wrapped in
  `{:peer, %{peer: peer, labels: labels}, node}`.

  All three return `:ok` or `{:error, messages}`.
  """

  alias Muro.IR.Session
  alias Muro.IR.Session.Machine

  @binders ~w(dsend drecv esend erecv isend irecv)a

  @doc "Check the ends and dual templates of a session IR."
  def check(%Session{sessions: sessions, duals: duals})
      when is_list(sessions) and is_map(duals) do
    {names, arity, malformed} =
      Enum.reduce(sessions, {[], %{}, []}, fn
        s, {names, arity, errs} when is_map(s) ->
          name = Map.get(s, :name)

          arity =
            if is_binary(name),
              do: Map.put(arity, {:sess, name}, length(List.wrap(Map.get(s, :params)))),
              else: arity

          {names ++ [name], arity, errs}

        other, {names, arity, errs} ->
          {names ++ [other], arity, errs ++ ["session #{inspect(other)} is not a session"]}
      end)

    arity =
      Enum.reduce(duals, arity, fn
        {n, {ps, _proto}}, acc when is_binary(n) and is_list(ps) ->
          Map.put(acc, {:dual, n}, length(ps))

        _, acc ->
          acc
      end)

    ctx = %{arity: arity}

    errors =
      malformed ++
        dups(Enum.filter(names, &is_binary/1), "duplicate session") ++
        Enum.flat_map(sessions, fn
          s when is_map(s) -> check_end(s, ctx)
          _ -> []
        end) ++
        Enum.flat_map(duals, fn {name, entry} ->
          check_dual(name, entry, Map.keys(duals), ctx)
        end)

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

  defp proto({:peer, meta, node}, recs, where, ctx) when is_map(meta) do
    kind = if is_tuple(node) and tuple_size(node) >= 1, do: elem(node, 0)

    meta_errors(kind, Map.get(meta, :peer), Map.get(meta, :labels), where) ++
      proto(node, recs, where, ctx)
  end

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

  @doc "Check the participants of one choreography (`Muro.IR.Session.choreography/3`)."
  def check_choreography(%{name: name, roles: roles, participants: parts, choices: choices})
      when is_list(roles) and is_list(parts) and is_list(choices) do
    where = "choreography #{inspect(name)}"

    roles_errs =
      if Enum.all?(roles, &is_binary/1),
        do: dups(roles, "#{where}: duplicate role"),
        else: ["#{where}: a role is not a string"]

    names = Enum.map(parts, &(is_map(&1) && Map.get(&1, :name)))

    part_errs =
      if names == roles,
        do: [],
        else: ["#{where}: participants are not the roles in order"]

    choice_errs =
      Enum.flat_map(choices, fn
        %{step: step, chooser: p, labels: labels} when is_list(labels) ->
          cw = "#{where}: choice #{inspect(step)}"

          step_errors(step, cw) ++
            if(p in roles, do: [], else: ["#{cw}: chooser is not a role"]) ++
            if(length(labels) >= 2 and Enum.all?(labels, &is_binary/1),
              do: dups(labels, "#{cw}: duplicate label"),
              else: ["#{cw}: needs two string labels or more"]
            )

        other ->
          ["#{where}: ill-formed choice #{inspect(other, limit: 4)}"]
      end)

    proto_errs =
      Enum.flat_map(parts, fn
        %{name: role, params: [], proto: proto} ->
          proto(proto, [], "#{where} participant #{inspect(role)}", %{arity: %{}})

        other ->
          ["#{where}: ill-formed participant #{inspect(other, limit: 4)}"]
      end)

    result(roles_errs ++ part_errs ++ choice_errs ++ proto_errs)
  end

  def check_choreography(_other), do: {:error, ["not a choreography"]}

  # A peer and labels on one node: a message names a role and one label,
  # a choice offers two or more.
  defp meta_errors(kind, peer, labels, where) do
    shape =
      cond do
        not (is_list(labels) and labels != [] and Enum.all?(labels, &is_binary/1)) ->
          ["#{where}: labels are not a list of strings"]

        kind in [:send, :recv] and length(labels) != 1 ->
          ["#{where}: a message has one label"]

        kind in [:choose, :branch] and length(labels) < 2 ->
          ["#{where}: a choice has two labels or more"]

        true ->
          []
      end

    peer_errs =
      case {kind, peer} do
        {k, p} when k in [:send, :recv, :branch] and is_binary(p) ->
          []

        {:choose, :all} ->
          []

        {k, _} when k in [:send, :recv, :choose, :branch] ->
          ["#{where}: #{k} has peer #{inspect(peer)}"]

        {k, _} ->
          ["#{where}: #{inspect(k)} takes no peer"]
      end

    shape ++ peer_errs
  end

  @doc "Check one lowered machine."
  def check_machine(%Machine{} = m) do
    where = "machine #{inspect(m.name)}"
    ids = Enum.map(m.states, &Map.get(&1, :id))
    by_id = Map.new(m.states, &{Map.get(&1, :id), &1})

    ctx = %{by_id: by_id, where: where}

    errors =
      params_errors(m.params, where) ++
        id_errors(ids, where) ++
        label_errors(m.states, where) ++
        start_errors(m, ctx) ++
        Enum.flat_map(m.states, &state_errors(&1, ctx)) ++
        reach_errors(m, ctx) ++
        scope_errors(m, ctx)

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
        bound_errors(st, kind, where) ++
        trans_errors(st, kind, ctx) ++ peer_state_errors(st, kind, where, ctx)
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

  defp peer_state_errors(st, kind, where, ctx) do
    case {Map.get(st, :peer), Map.get(st, :labels)} do
      {nil, nil} ->
        []

      {peer, labels} ->
        case meta_errors(kind, peer, labels, where) do
          [] -> nested_errors(st, kind, peer, labels, where, ctx)
          errs -> errs
        end
    end
  end

  # A choice of more than two arms: the right side is the split that
  # offers the rest.
  defp nested_errors(st, kind, peer, [_ | rest], where, ctx)
       when kind in [:choose, :branch] and length(rest) >= 2 do
    case Map.get(st, :right) do
      {:at, id, []} ->
        case Map.get(ctx.by_id, id) do
          %{kind: ^kind} = inner ->
            if Map.get(inner, :peer) == peer and Map.get(inner, :labels) == rest,
              do: [],
              else: ["#{where}: the nested choice does not offer #{Enum.join(rest, ", ")}"]

          _ ->
            ["#{where}: the right side of a choice of #{length(rest) + 1} is not a #{kind}"]
        end

      _ ->
        ["#{where}: the right side of a choice of #{length(rest) + 1} is not a #{kind}"]
    end
  end

  defp nested_errors(_st, _kind, _peer, _labels, _where, _ctx), do: []

  defp bound_errors(st, kind, where) do
    case {kind in [:esend, :erecv], Map.get(st, :bound)} do
      {false, nil} ->
        []

      {false, _} ->
        ["#{where}: #{kind} has no bound"]

      {true, nil} ->
        []

      {true, _bound} ->
        []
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

  defp dest_errors({:case, _scrut, arms, jumps}, where, ctx) when is_list(arms) and arms != [] do
    tags = Enum.map(arms, fn {tag, _} -> tag end)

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

  # Names in scope at each reachable state: the intersection of every
  # incoming path, so a back-edge cannot leak a later binder forward.
  defp scope_errors(%Machine{} = m, ctx) do
    params = MapSet.new(List.wrap(m.params))
    scopes = incoming_scopes(m, params, ctx.by_id)

    bound =
      for st <- m.states,
          inc = Map.get(scopes, st.id),
          is_map(inc),
          err <- bound_name_errors(st, inc, ctx),
          do: err

    cases =
      scrut_errors(m.entry, params, "entry", ctx) ++
        for st <- m.states,
            inc = Map.get(scopes, st.id),
            is_map(inc),
            dest <- Session.transitions(st),
            err <- scrut_errors(dest, outgoing_scope(st, inc), "state #{st.id}", ctx),
            do: err

    bound ++ cases
  end

  defp bound_name_errors(st, inc, ctx) do
    if st.kind in [:esend, :erecv] and not is_nil(Map.get(st, :bound)) do
      for v <- ix_vars(st.bound, []), not MapSet.member?(inc, v) do
        "#{ctx.where}: state #{st.id}: bound reads unknown name #{v}"
      end
    else
      []
    end
  end

  defp incoming_scopes(%Machine{entry: entry}, params, by_id) do
    seed = dest_targets(entry, params)
    propagate(seed, by_id, %{})
  end

  defp propagate([], _by_id, scopes), do: scopes

  defp propagate([{id, inc} | rest], by_id, scopes) do
    case Map.get(by_id, id) do
      nil ->
        propagate(rest, by_id, scopes)

      st ->
        case Map.get(scopes, id) do
          nil ->
            next = dests_of(st, inc)
            propagate(next ++ rest, by_id, Map.put(scopes, id, inc))

          old ->
            inter = MapSet.intersection(old, inc)

            if MapSet.equal?(inter, old) do
              propagate(rest, by_id, scopes)
            else
              next = dests_of(st, inter)
              propagate(next ++ rest, by_id, Map.put(scopes, id, inter))
            end
        end
    end
  end

  defp dests_of(st, inc) do
    out = outgoing_scope(st, inc)
    Enum.flat_map(Session.transitions(st), &dest_targets(&1, out))
  end

  defp outgoing_scope(st, inc) do
    case Map.get(st, :binder) do
      b when is_binary(b) -> MapSet.put(inc, b)
      _ -> inc
    end
  end

  defp dest_targets({:at, id, jumps}, scope), do: [{id, apply_jumps(jumps, scope)}]

  defp dest_targets({:case, _scrut, arms, jumps}, scope) when is_list(arms) do
    next = apply_jumps(jumps, scope)
    Enum.flat_map(arms, fn {_tag, dest} -> dest_targets(dest, next) end)
  end

  defp dest_targets(_other, _scope), do: []

  defp apply_jumps(jumps, scope) when is_list(jumps) and jumps != [] do
    case List.last(jumps) do
      {params, _args} when is_list(params) -> MapSet.new(Enum.map(params, &to_string/1))
      _ -> scope
    end
  end

  defp apply_jumps(_jumps, scope), do: scope

  defp scrut_errors({:case, scrut, arms, jumps}, scope, where, ctx) when is_list(arms) do
    # A jump that lands on a case-headed protocol rebinds first, then
    # the scrutinee and the arms are read in that destination scope.
    next = apply_jumps(jumps, scope)
    name_errs = scrut_name_errors(scrut, next, where, ctx)

    arm_errs =
      Enum.flat_map(arms, fn {tag, dest} ->
        scrut_errors(dest, next, "#{where} arm #{tag}", ctx)
      end)

    name_errs ++ arm_errs
  end

  defp scrut_errors(_dest, _scope, _where, _ctx), do: []

  defp scrut_name_errors(scrut, scope, where, ctx) do
    case case_name(scrut) do
      {:ok, name} ->
        if MapSet.member?(scope, name) do
          []
        else
          ["#{ctx.where}: #{where} case reads unknown name #{name}"]
        end

      :error ->
        ["#{ctx.where}: #{where} case scrutinee #{inspect(scrut, limit: 4)} is not a name"]
    end
  end

  # `:named` lowering spells the name as a string. `:raw` keeps the
  # protocol scrutinee, which is `{:name, n}` for a written name.
  # `:run` keeps a single-argument run; the name is the wire value it reads.
  defp case_name(name) when is_binary(name), do: {:ok, name}
  defp case_name(name) when is_atom(name), do: {:ok, Atom.to_string(name)}
  defp case_name({:name, n}) when is_binary(n) or is_atom(n), do: {:ok, to_string(n)}

  defp case_name({:run, fname, n}) when is_binary(fname) and (is_binary(n) or is_atom(n)),
    do: {:ok, to_string(n)}

  defp case_name(_), do: :error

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
