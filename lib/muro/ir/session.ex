defmodule Muro.IR.Session do
  @moduledoc """
  The checked session IR the session backends read.

  `lower/3` labels the sessions of a book (`Muro.Emit.Fsm.image/3`) and
  checks the result with `Muro.IR.Session.Check.check/1`. The IR holds
  each end: its name, parameters, labelled protocol, end step, file and
  line. It also holds the dual templates a `dual` jump names, the payload
  declarations, the `repr` names, and the runs the sessions call.

  `machine/2` lowers one end to a state machine (`Muro.IR.Session.Machine`)
  and checks it with `Muro.IR.Session.Check.check_machine/1`. A state is
  one resting position: its id, label, kind, direction, step, payload
  type, binder, bound, and transitions. A transition is

    * `{:at, id, jumps}`: the state `id`, after the jumps,
    * `{:done, jumps}`: the end of the session,
    * `{:stuck, jumps}`: a recursion that no action guards,
    * `{:case, scrut, [{tag, transition}], jumps}`: a data case.

  A jump is `{params, args}`: the parameters the target rebinds and the
  indices it binds them to. Lowering follows the jump even when the
  argument count is not the parameter list; `Muro.IR.Session.Check` does
  not reject that, and a backend may stick there (the Go stepper keeps
  the cloned environment). A recursion back-edge is an `{:at, id, _}`
  whose `id` is not above the state it leaves (`back_edges/1`).

  A `rec` binds its name for the body that allocates the next state.
  Each arm of `choose`, `branch`, `isend`, `irecv`, and `case` starts
  from the bindings at that node. A `rec` in one arm does not rebind
  the next arm.

  A choreography participant is an end too. `choreographies/2` labels
  each choreography that checks (`Muro.Choreo.check_decl/2`) and
  projects it onto every role: the protocol that role follows with all
  of its peers at once, in the written order. A message from `a` to `b`
  is `send` for `a` and `recv` for `b`. A choice by `p` is `choose` for
  `p` and `branch` for every other role, as each pairwise projection
  with `p` is `choose` or `branch`. More than two arms nest to the
  right. Each action of a participant is wrapped in
  `{:peer, %{peer: peer, labels: labels}, node}`: `peer` is the role at
  the other end (`:all` for the chooser, which tells every other role),
  and `labels` is the message label, or the labels of the arms the
  split and its nested splits offer, in written order. `machine/2`
  keeps them on the state as `peer` and `labels`. A state of a plain
  session has `peer: nil` and `labels: nil`.

  A session the machine cannot represent is refused with a reason:
  `:unsupported_protocol`, `:dual_jump`, `:run_case`, or `:payload` when
  the backend's payload hook refuses a type.

  The lowering is shared. A backend picks its policy with options:

    * `:prefix` - the backend name in a refusal (`"rust"`),
    * `:key` - `:node` (default) gives a state per protocol node, `:step`
      a state per step label,
    * `:jumps` - `:templates` (default) follows a jump to any session or
      dual named in `:templates` and `:duals`, `:self` follows only a
      jump to the end itself and refuses a dual jump,
    * `:scrut` - `:named` (default) refuses a case on anything but a name
      and spells the name as a string, `:raw` refuses only a case on a
      run and keeps the scrutinee, `:run` also keeps a single-argument
      `{:run, fname, name}` and still refuses a run of several fields,
    * `:propagate` - when `true`, a payload state whose continuation is
      refused is refused too,
    * `:on_payload` and `:user` - a hook `fun(ty, user)` called before a
      payload state is allocated. It returns `{:ok, note, user}`, kept in
      `Machine.notes` under the state id, or `{:error, message}`.

  The Go backend tries `:jumps` `:self` with `:scrut` `:raw` first, and
  retries `:templates` or `:run` only when that attempt refuses
  `:unsupported_protocol`, `:dual_jump`, or `:run_case`. A payload
  refusal is kept.
  """

  alias Muro.IR.Session.{Check, Machine}

  defstruct sessions: [], duals: %{}, decls: %{}, reprs: [], runs: []

  @type t :: %__MODULE__{}

  @action ~w(send recv dsend drecv esend erecv isend irecv choose branch)a
  @payload ~w(send recv dsend drecv esend erecv)a
  @split ~w(isend irecv choose branch)a

  @doc "The action kinds of a state."
  def kinds, do: @action

  @doc "Kinds whose state carries a value and one continuation."
  def payload_kinds, do: @payload

  @doc "Kinds whose state has a left and a right continuation."
  def split_kinds, do: @split

  @doc "The direction of a kind, `:send` or `:recv`."
  def dir(k) when k in [:send, :dsend, :esend, :isend, :choose], do: :send
  def dir(k) when k in [:recv, :drecv, :erecv, :irecv, :branch], do: :recv

  @doc "The label base of a kind. Labels count per base."
  def label_base(k) when k in [:send, :dsend, :esend], do: "Send"
  def label_base(k) when k in [:recv, :drecv, :erecv], do: "Recv"
  def label_base(:isend), do: "SendBit"
  def label_base(:irecv), do: "RecvBit"
  def label_base(:choose), do: "Choose"
  def label_base(:branch), do: "Branch"

  @doc """
  The checked IR of the sessions of `book`, or the refusal of
  `Muro.Emit.Fsm.image/3`.
  """
  def lower(book, path, opts \\ []) when is_list(book) do
    with {:ok, image} <- Muro.Emit.Fsm.image(book, path, opts) do
      from_image(image)
    end
  end

  @doc false
  def from_image(%{sessions: sessions, duals: duals, decls: decls, reprs: reprs, runs: runs}) do
    ir = %__MODULE__{sessions: sessions, duals: duals, decls: decls, reprs: reprs, runs: runs}

    case Check.check(ir) do
      :ok -> {:ok, ir}
      {:error, errors} -> {:error, "session IR: " <> Enum.join(errors, "; ")}
    end
  end

  @doc """
  Every template a jump can name: `{:sess, name}` for an end and
  `{:dual, name}` for a dual. A dual takes the file, line, and end step of
  the end it is the dual of.
  """
  def templates(%{sessions: sessions, duals: duals}) do
    sessions =
      Map.new(sessions, fn sess ->
        {{:sess, sess.name},
         %{
           params: sess.params,
           proto: sess.proto,
           end_step: sess.end_step,
           file: sess.file,
           line: sess.line,
           name: sess.name
         }}
      end)

    duals =
      Map.new(duals, fn {name, {params, proto}} ->
        base =
          Map.get(sessions, {:sess, name}, %{file: "session", line: 0, name: name, end_step: ""})

        {{:dual, name},
         %{
           params: params,
           proto: proto,
           end_step: base.end_step,
           file: base.file,
           line: base.line,
           name: name
         }}
      end)

    Map.merge(sessions, duals)
  end

  @doc "Each end by name: `{params, proto}`."
  def protocols(%{sessions: sessions}) do
    Map.new(sessions, fn sess -> {sess.name, {sess.params, sess.proto}} end)
  end

  @doc "Each end by name: its end step."
  def end_steps(%{sessions: sessions}) do
    Map.new(sessions, fn sess -> {sess.name, sess.end_step} end)
  end

  @doc """
  Every choreography of `book`, in book order, as `{name, result}`.
  `file` names the book in a step. `result` is `choreography/3`.
  """
  def choreographies(book, file) when is_list(book) and is_binary(file) do
    for %{kind: :choreography, name: name} = chor <- book, is_binary(name) do
      {name, choreography(chor, book, file)}
    end
  end

  @doc """
  The participants of one choreography, or `{:error, message}` when the
  declaration does not check.

  The result holds the name, file, line, roles, `choices`, and
  `participants`. A choice is `%{step, chooser, labels}`, one per
  `chooses` in written order. A participant is
  `%{name: role, params: [], proto: proto}`, one per role in role-list
  order, and `machine/2` lowers it. A step reads
  `<file>:<line> choreography <name>: <ordinal> <interaction>`, the
  step the Elixir order checker gives that interaction in the choreography
  monitor.
  """
  def choreography(%{name: name, roles: roles, body: body} = chor, book, file)
      when is_list(book) and is_binary(file) do
    line = line_of(chor)
    where = "#{file}:#{line} choreography #{name}"

    with {:ok, _lines} <- Muro.Choreo.check_decl(chor, book) do
      {global, counts} = label_global(body, where, %{msg: 0, choice: 0, choices: []})

      ir = %{
        name: name,
        file: file,
        line: line,
        roles: roles,
        choices: Enum.reverse(counts.choices),
        participants: Enum.map(roles, &%{name: &1, params: [], proto: local(global, &1)})
      }

      case Check.check_choreography(ir) do
        :ok -> {:ok, ir}
        {:error, errors} -> {:error, "session IR: " <> Enum.join(errors, "; ")}
      end
    end
  end

  defp line_of(%{loc: {line, _col}}) when is_integer(line), do: line
  defp line_of(_), do: 0

  defp label_global(:end, where, counts), do: {{:end, "#{where}: end"}, counts}

  defp label_global({:comm, a, b, l, ty, cont}, where, counts) do
    n = counts.msg + 1
    step = "#{where}: #{Muro.Emit.Fsm.ordinal(n)} #{Muro.Choreo.show_message(a, b, l, ty)}"
    {cont, counts} = label_global(cont, where, %{counts | msg: n})
    {{:msg, step, a, b, l, ty, cont}, counts}
  end

  defp label_global({:choice, p, branches}, where, counts) do
    n = counts.choice + 1
    step = "#{where}: #{Muro.Emit.Fsm.ordinal(n)} #{p} chooses"
    labels = Enum.map(branches, &elem(&1, 0))
    choice = %{step: step, chooser: p, labels: labels}
    counts = %{counts | choice: n, choices: [choice | counts.choices]}

    {arms, counts} =
      Enum.map_reduce(branches, counts, fn {l, g}, counts ->
        {g, counts} = label_global(g, where, counts)
        {{l, g}, counts}
      end)

    {{:pick, step, p, arms}, counts}
  end

  defp local({:end, step}, _role), do: {:end, step}

  defp local({:msg, step, a, b, l, ty, cont}, role) do
    cond do
      role == a -> {:peer, %{peer: b, labels: [l]}, {:send, step, ty, local(cont, role)}}
      role == b -> {:peer, %{peer: a, labels: [l]}, {:recv, step, ty, local(cont, role)}}
      true -> local(cont, role)
    end
  end

  defp local({:pick, step, p, arms}, role) do
    {kind, peer} = if role == p, do: {:choose, :all}, else: {:branch, p}
    nest_local(kind, peer, step, Enum.map(arms, fn {l, g} -> {l, local(g, role)} end))
  end

  defp nest_local(kind, peer, step, [{l, a}, {m, b}]),
    do: {:peer, %{peer: peer, labels: [l, m]}, {kind, step, a, b}}

  defp nest_local(kind, peer, step, [{l, a} | rest]) do
    labels = [l | Enum.map(rest, &elem(&1, 0))]
    {:peer, %{peer: peer, labels: labels}, {kind, step, a, nest_local(kind, peer, step, rest)}}
  end

  @doc """
  The checked machine of `sess` (`%{name, params, proto}`), or
  `{:error, message}`. The first refusal is the one reported.
  """
  def machine(sess, opts \\ []) do
    lowered = lower_machine(sess, opts)

    cond do
      lowered.errors != [] ->
        {:error, lowered |> Map.fetch!(:errors) |> hd() |> elem(1)}

      lowered.start_error != nil ->
        {:error, lowered.start_error}

      true ->
        checked(lowered.machine)
    end
  end

  @doc false
  # The machine after `Check.check_machine/1`, or the refusal that names
  # the broken invariants.
  def checked(%Machine{} = m) do
    case Check.check_machine(m) do
      :ok -> {:ok, m}
      {:error, errors} -> {:error, "session IR: " <> Enum.join(errors, "; ")}
    end
  end

  @doc """
  The lowering of `sess` before any refusal is chosen: the machine (its
  states may be partial), every refusal in order as `{reason, message}`,
  the refusal of the start itself, and the hook's last `user` value.
  """
  def lower_machine(%{name: name, params: params, proto: proto}, opts \\ []) do
    policy = %{
      prefix: Keyword.get(opts, :prefix, "session"),
      key: Keyword.get(opts, :key, :node),
      jumps: Keyword.get(opts, :jumps, :templates),
      scrut: Keyword.get(opts, :scrut, :named),
      propagate: Keyword.get(opts, :propagate, false),
      on_payload: Keyword.get(opts, :on_payload),
      templates: Keyword.get(opts, :templates, %{}),
      duals: Keyword.get(opts, :duals, %{}),
      self: name,
      self_params: Enum.map(params, &to_string/1),
      root: proto
    }

    acc = %{
      next: 0,
      states: %{},
      by_key: %{},
      recs: %{},
      counts: %{},
      errors: [],
      notes: %{},
      meta: nil,
      user: Keyword.get(opts, :user),
      policy: policy
    }

    {start, acc} = land(proto, acc, [], [])
    states = acc.states |> Map.values() |> Enum.sort_by(& &1.id)

    start_error =
      case start do
        {:error, msg} -> msg
        _ -> nil
      end

    %{
      machine: %Machine{
        name: name,
        params: Enum.map(params, &to_string/1),
        start: normalize(start),
        entry: start,
        states: states,
        notes: acc.notes
      },
      errors: Enum.reverse(acc.errors),
      start_error: start_error,
      user: acc.user
    }
  end

  @doc """
  The recursion back-edges of a machine: `{from, to}` for every
  transition from state `from` to a state `to` that is not above it.
  """
  def back_edges(%Machine{states: states}) do
    for st <- states,
        id <- st |> transitions() |> Enum.flat_map(&targets/1),
        id <= st.id,
        uniq: true,
        do: {st.id, id}
  end

  @doc "The transitions a state leaves by: its `dest`, or `left` and `right`."
  def transitions(%{dest: dest, left: left, right: right}) do
    Enum.reject([dest, left, right], &is_nil/1)
  end

  @doc "The state ids a transition can reach."
  def targets({:at, id, _jumps}), do: [id]
  def targets({:case, _scrut, arms, _jumps}), do: Enum.flat_map(arms, fn {_, d} -> targets(d) end)
  def targets(_), do: []

  @doc false
  def normalize({:at, id, []}), do: {:at, id}
  def normalize({:done, _}), do: :done
  def normalize(_), do: :stuck

  defp fail(acc, reason, msg) do
    {{:error, msg}, %{acc | errors: [{reason, msg} | acc.errors]}}
  end

  defp unsupported(acc),
    do: fail(acc, :unsupported_protocol, "#{acc.policy.prefix}: unsupported protocol")

  defp land({:rec, name, body}, acc, seen, jumps) do
    if {:rec, name} in seen do
      {{:stuck, jumps}, acc}
    else
      acc =
        if will_alloc?(body),
          do: %{acc | recs: Map.put(acc.recs, name, {:pending, acc.next})},
          else: acc

      land(body, acc, [{:rec, name} | seen], jumps)
    end
  end

  defp land({:svar, name}, acc, seen, jumps) do
    if {:svar, name} in seen do
      {{:stuck, jumps}, acc}
    else
      case Map.get(acc.recs, name) do
        {_, id} -> {{:at, id, jumps}, acc}
        _ -> {{:stuck, jumps}, acc}
      end
    end
  end

  defp land({:sjump, target, args} = node, acc, seen, jumps) do
    case acc.policy.jumps do
      :templates -> jump_template(node, target, args, acc, seen, jumps)
      :self -> jump_self(node, target, args, acc, seen, jumps)
    end
  end

  defp land({:end, _}, acc, _seen, jumps), do: {{:done, jumps}, acc}

  # A choreography participant's action: the peer and the labels ride on
  # the state the wrapped node allocates.
  defp land({:peer, meta, node}, acc, seen, jumps)
       when is_map(meta) and is_tuple(node) and tuple_size(node) >= 1 and
              elem(node, 0) in @action,
       do: land(node, %{acc | meta: meta}, seen, jumps)

  defp land({:case, scrut, arms}, acc, _seen, jumps) do
    case case_scrut(scrut, acc.policy.scrut) do
      {:ok, scrut} ->
        # Each arm starts from the bindings at the case. A `rec` in
        # one arm is not in scope in the next.
        saved = acc.recs

        {compiled, acc} =
          Enum.reduce(arms, {[], acc}, fn {tag, proto}, {got, acc} ->
            {dest, acc} = land(proto, %{acc | recs: saved}, [], [])
            {got ++ [{to_string(tag), dest}], acc}
          end)

        {{:case, scrut, compiled, jumps}, %{acc | recs: saved}}

      :run ->
        fail(acc, :run_case, "#{acc.policy.prefix}: run case")
    end
  end

  defp land({:send, step, ty, cont}, acc, _s, jumps),
    do: payload(:send, step, ty, nil, nil, cont, acc, jumps)

  defp land({:recv, step, ty, cont}, acc, _s, jumps),
    do: payload(:recv, step, ty, nil, nil, cont, acc, jumps)

  defp land({:dsend, step, name, ty, cont}, acc, _s, jumps),
    do: payload(:dsend, step, ty, str(name), nil, cont, acc, jumps)

  defp land({:drecv, step, name, ty, cont}, acc, _s, jumps),
    do: payload(:drecv, step, ty, str(name), nil, cont, acc, jumps)

  defp land({:esend, step, name, bound, cont}, acc, _s, jumps),
    do: payload(:esend, step, :nat, str(name), bound, cont, acc, jumps)

  defp land({:erecv, step, name, bound, cont}, acc, _s, jumps),
    do: payload(:erecv, step, :nat, str(name), bound, cont, acc, jumps)

  defp land({:isend, step, name, l, r}, acc, _s, jumps),
    do: split(:isend, step, str(name), l, r, acc, jumps)

  defp land({:irecv, step, name, l, r}, acc, _s, jumps),
    do: split(:irecv, step, str(name), l, r, acc, jumps)

  defp land({:choose, step, l, r}, acc, _s, jumps),
    do: split(:choose, step, nil, l, r, acc, jumps)

  defp land({:branch, step, l, r}, acc, _s, jumps),
    do: split(:branch, step, nil, l, r, acc, jumps)

  defp land(_other, acc, _s, _jumps), do: unsupported(acc)

  # A jump to any end or dual: the target's own recursions are its own.
  defp jump_template(node, target, args, acc, seen, jumps) do
    found =
      case target do
        {:dual, name} ->
          Map.fetch(acc.policy.duals, to_string(name))

        name when is_binary(name) or is_atom(name) ->
          Map.fetch(acc.policy.templates, to_string(name))

        _ ->
          :error
      end

    cond do
      node in seen ->
        {{:stuck, jumps}, acc}

      found == :error ->
        unsupported(acc)

      true ->
        {:ok, {params, proto}} = found
        params = Enum.map(params, &to_string/1)
        saved = acc.recs
        {dest, acc} = land(proto, %{acc | recs: %{}}, [node | seen], jumps ++ [{params, args}])
        {dest, %{acc | recs: saved}}
    end
  end

  # Only the end itself: its recursions stay open across the jump.
  defp jump_self(_node, {:dual, _}, _args, acc, _seen, _jumps) do
    fail(acc, :dual_jump, "#{acc.policy.prefix}: dual jump")
  end

  defp jump_self(node, name, args, acc, seen, jumps) when is_binary(name) do
    cond do
      node in seen ->
        {{:stuck, jumps}, acc}

      name == acc.policy.self ->
        land(acc.policy.root, acc, [node | seen], jumps ++ [{acc.policy.self_params, args}])

      true ->
        unsupported(acc)
    end
  end

  defp jump_self(_node, _name, _args, acc, _seen, _jumps), do: unsupported(acc)

  defp case_scrut({:name, n}, :named) when is_binary(n) or is_atom(n), do: {:ok, to_string(n)}
  defp case_scrut(_scrut, :named), do: :run
  defp case_scrut({:run, _, _, earlier}, :run) when is_list(earlier), do: :run

  defp case_scrut({:run, fname, name}, :run) when is_binary(fname),
    do: {:ok, {:run, fname, name}}

  defp case_scrut(scrut, :run), do: case_scrut(scrut, :raw)
  defp case_scrut({:run, _, _, _}, :raw), do: :run
  defp case_scrut({:run, _, _}, :raw), do: :run
  defp case_scrut(scrut, :raw), do: {:ok, scrut}

  # A state is keyed by its node, not its step label, under `key: :node`.
  # A template and its instance share the label, and the instance has its
  # parameters substituted: `stream 0` and `stream n` are two states.
  defp payload(kind, step, ty, binder, bound, cont, acc, jumps) do
    {meta, acc} = take_meta(acc)
    key = key(acc.policy.key, node_key({kind, step, ty, binder, bound, cont}, meta), step)

    case acc.by_key[key] do
      id when is_integer(id) ->
        {{:at, id, jumps}, acc}

      nil ->
        case note(ty, acc) do
          {:error, msg} ->
            fail(acc, :payload, msg)

          {:ok, note, acc} ->
            {id, label, acc} = alloc(kind, acc)
            acc = %{acc | by_key: Map.put(acc.by_key, key, id)}
            acc = if note == :none, do: acc, else: %{acc | notes: Map.put(acc.notes, id, note)}
            {dest, acc} = land(cont, acc, [], [])

            case dest do
              {:error, msg} when acc.policy.propagate ->
                acc = if acc.errors == [], do: %{acc | errors: [{:payload, msg}]}, else: acc
                {{:error, msg}, acc}

              _ ->
                st = state(id, label, kind, step, ty, binder, bound, dest, nil, nil, meta)
                {{:at, id, jumps}, put_in(acc.states[id], st)}
            end
        end
    end
  end

  defp split(kind, step, binder, left, right, acc, jumps) do
    {meta, acc} = take_meta(acc)
    key = key(acc.policy.key, node_key({kind, step, binder, left, right}, meta), step)

    case acc.by_key[key] do
      id when is_integer(id) ->
        {{:at, id, jumps}, acc}

      nil ->
        {id, label, acc} = alloc(kind, acc)
        acc = %{acc | by_key: Map.put(acc.by_key, key, id)}
        # Each arm starts from the bindings of this node. A `rec` in
        # the left arm is not in scope on the right.
        saved = acc.recs
        {ld, acc} = land(left, acc, [], [])
        {rd, acc} = land(right, %{acc | recs: saved}, [], [])
        acc = %{acc | recs: saved}
        ty = if kind in [:isend, :irecv], do: :bit, else: :pick
        st = state(id, label, kind, step, ty, binder, nil, nil, ld, rd, meta)
        {{:at, id, jumps}, put_in(acc.states[id], st)}
    end
  end

  defp key(:node, node, _step), do: node
  defp key(:step, _node, step), do: step

  # A plain session keys its node as it always has. A participant's
  # node also carries its peer and labels.
  defp node_key(node, nil), do: node
  defp node_key(node, meta), do: {:peer, meta, node}

  defp take_meta(%{meta: meta} = acc), do: {meta, %{acc | meta: nil}}

  defp note(ty, %{policy: %{on_payload: hook}} = acc) when is_function(hook, 2) do
    case hook.(ty, acc.user) do
      {:ok, note, user} -> {:ok, note, %{acc | user: user}}
      {:error, msg} -> {:error, msg}
    end
  end

  defp note(_ty, acc), do: {:ok, :none, acc}

  defp state(id, label, kind, step, ty, binder, bound, dest, left, right, meta) do
    %{
      id: id,
      label: label,
      kind: kind,
      dir: dir(kind),
      step: step,
      ty: ty,
      binder: binder,
      bound: bound,
      dest: dest,
      left: left,
      right: right,
      peer: meta && meta.peer,
      labels: meta && meta.labels
    }
  end

  defp alloc(kind, acc) do
    id = acc.next
    base = label_base(kind)
    n = Map.get(acc.counts, base, 0) + 1

    recs =
      Map.new(acc.recs, fn
        {name, {:pending, ^id}} -> {name, {:state, id}}
        pair -> pair
      end)

    {id, base <> Integer.to_string(n),
     %{acc | next: id + 1, counts: Map.put(acc.counts, base, n), recs: recs}}
  end

  defp will_alloc?({:rec, _, body}), do: will_alloc?(body)
  defp will_alloc?({:peer, _, node}), do: will_alloc?(node)

  defp will_alloc?(node) when is_tuple(node) and tuple_size(node) >= 1,
    do: elem(node, 0) in @action

  defp will_alloc?(_), do: false

  defp str(nil), do: nil
  defp str(name), do: to_string(name)
end
