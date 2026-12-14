defmodule Muro.Trace do
  @moduledoc """
  Check a recorded NDJSON trace against one session or one choreography,
  and write valid traces for that protocol.

  A session steps the elaborated protocol. A choreography steps
  `Muro.Choreo.advance/2`. The page is `manual/trace.md`.
  """

  def default_limit, do: 16
  def default_max_steps, do: 32

  @doc """
  Check `trace` against the protocol in `spec_path`.

  `trace` is a path, `"-"`, or `{:text, binary}`. Returns `{:ok, report}`,
  `{:error, report}` when the trace was stepped and refused, or
  `{:error, message}` when the book, the protocol, or the file could not
  be read.
  """
  def check(spec_path, trace, opts \\ []) when is_binary(spec_path) and is_list(opts) do
    with {:ok, prep} <- prepare(spec_path, opts),
         {:ok, text} <- read_trace(trace),
         {:ok, events} <- parse_lines(text) do
      judge(prep, events, opts)
    end
  end

  @doc """
  Write valid NDJSON traces for the protocol in `spec_path`.

  The same book and the same bounds write the same text.
  """
  def generate(spec_path, opts \\ []) when is_binary(spec_path) and is_list(opts) do
    limit = Keyword.get(opts, :limit, default_limit())
    budget = Keyword.get(opts, :max_steps, default_max_steps())

    with {:ok, prep} <- prepare(spec_path, opts),
         {:ok, traces} <- explore(fresh(prep), [], budget, MapSet.new(), [], limit) do
      {:ok, render(traces)}
    else
      {:error, msg} -> {:error, msg}
    end
  end

  defp prepare(path, opts) do
    fuel = Keyword.get(opts, :fuel, Muro.Check.default_fuel())

    with {:ok, book} <- Muro.Load.file(path, fuel: fuel),
         {:ok, picked} <- select(book, opts[:protocol]) do
      assemble(book, picked)
    end
  end

  defp select(book, name) do
    protocols = protocols(book)
    families = for d <- book, Map.get(d, :kind) == :family, do: d.name

    cond do
      is_binary(name) ->
        matches = Enum.filter(protocols, fn {n, _} -> n == name end)

        cond do
          match?([_, _ | _], matches) ->
            {:error, "protocol #{name} is a session and a choreography"}

          matches == [] and name in families ->
            {:error, name <> " is a family\n" <> candidate_block(protocols)}

          matches == [] ->
            {:error, "unknown protocol #{name}\n" <> candidate_block(protocols)}

          true ->
            {:ok, hd(matches)}
        end

      protocols == [] ->
        {:error, "no session or choreography"}

      match?([_], protocols) ->
        {:ok, hd(protocols)}

      true ->
        {:error, "--protocol is required\n" <> candidate_block(protocols)}
    end
  end

  defp protocols(book) do
    for d <- book,
        kind = Map.get(d, :kind),
        kind in [:session, :choreography],
        do: {d.name, kind}
  end

  defp candidate_block(protocols) do
    lines =
      Enum.map(protocols, fn {name, kind} ->
        "  #{name} (#{kind_name(kind)})"
      end)

    "candidates:\n" <> Enum.join(lines, "\n")
  end

  defp kind_name(:session), do: "session"
  defp kind_name(:choreography), do: "choreography"

  defp assemble(book, {name, :session}) do
    decl = Enum.find(book, &(Map.get(&1, :kind) == :session and &1.name == name))

    cond do
      Map.get(decl, :params, []) != [] ->
        {:error, "session #{name} takes parameters"}

      true ->
        case Muro.Check.open_session(book, name) do
          {:ok, opened} ->
            case guard_runs(opened.proto) do
              :run ->
                {:error, "session #{name}: a case on a run is not a trace event"}

              :off ->
                catalog = walk_session(opened.proto, [], MapSet.new(), empty_cat())

                {:ok,
                 %{
                   kind: :session,
                   name: name,
                   proto: opened.proto,
                   mult: opened.mult,
                   book: book,
                   roles: [],
                   catalog: catalog
                 }}
            end

          {:error, msg} ->
            {:error, msg}
        end
    end
  end

  defp assemble(book, {name, :choreography}) do
    decl = Enum.find(book, &(Map.get(&1, :kind) == :choreography and &1.name == name))
    catalog = walk_choreo(decl.body, [], empty_cat())

    {:ok,
     %{
       kind: :choreography,
       name: name,
       proto: decl.body,
       mult: :affine,
       book: book,
       roles: decl.roles,
       catalog: catalog
     }}
  end

  defp empty_cat, do: %{actions: [], branches: []}

  defp guard_runs(:end), do: :off
  defp guard_runs({:svar, _}), do: :off
  defp guard_runs({:sjump, _, _}), do: :off
  defp guard_runs({:case, {:run, _, _}, _}), do: :run
  defp guard_runs({:case, {:run, _, _, _}, _}), do: :run

  defp guard_runs({:case, scrut, arms}) do
    if guard_runs(scrut) == :run or Enum.any?(arms, fn {_, body} -> guard_runs(body) == :run end) do
      :run
    else
      :off
    end
  end

  defp guard_runs(term) when is_tuple(term) do
    if Enum.any?(Tuple.to_list(term), &(guard_runs(&1) == :run)), do: :run, else: :off
  end

  defp guard_runs(term) when is_list(term) do
    if Enum.any?(term, &(guard_runs(&1) == :run)), do: :run, else: :off
  end

  defp guard_runs(_), do: :off

  # Positions are the static address of a step. `rec` stays at its
  # position. A send or recv continues at `pos ++ [:k]`. A choice arm
  # `i` continues at `pos ++ [i]`. An `svar` or `sjump` is a back edge.
  defp walk_session({:rec, name, body}, pos, seen, cat) do
    if MapSet.member?(seen, name) do
      cat
    else
      walk_session(body, pos, MapSet.put(seen, name), cat)
    end
  end

  defp walk_session({:svar, _}, _pos, _seen, cat), do: cat
  defp walk_session({:sjump, _, _}, _pos, _seen, cat), do: cat
  defp walk_session(:end, _pos, _seen, cat), do: cat

  defp walk_session({:choose, left, right}, pos, seen, cat) do
    cat
    |> add_branch({pos, 0}, "choose 0")
    |> add_branch({pos, 1}, "choose 1")
    |> then_walk(left, pos ++ [0], seen)
    |> then_walk(right, pos ++ [1], seen)
  end

  defp walk_session({:branch, left, right}, pos, seen, cat) do
    cat
    |> add_branch({pos, 0}, "branch 0")
    |> add_branch({pos, 1}, "branch 1")
    |> then_walk(left, pos ++ [0], seen)
    |> then_walk(right, pos ++ [1], seen)
  end

  defp walk_session({:isend, name, left, right}, pos, seen, cat) do
    text = Muro.Session.step_proto({:isend, name, left, right})

    cat
    |> add_action(pos, text)
    |> add_branch({pos, 0}, text <> " 0")
    |> add_branch({pos, 1}, text <> " 1")
    |> then_walk(left, pos ++ [0], seen)
    |> then_walk(right, pos ++ [1], seen)
  end

  defp walk_session({:irecv, name, left, right}, pos, seen, cat) do
    text = Muro.Session.step_proto({:irecv, name, left, right})

    cat
    |> add_action(pos, text)
    |> add_branch({pos, 0}, text <> " 0")
    |> add_branch({pos, 1}, text <> " 1")
    |> then_walk(left, pos ++ [0], seen)
    |> then_walk(right, pos ++ [1], seen)
  end

  defp walk_session({tag, name, ty, {:case, {:name, name}, arms}}, pos, seen, cat)
       when tag in [:dsend, :drecv, :esend, :erecv] do
    text = action_text({tag, name, ty, :end})
    case_pos = pos ++ [:k]

    arms
    |> Enum.with_index()
    |> Enum.reduce(add_action(cat, pos, text), fn {{label, body}, i}, cat ->
      cat
      |> add_branch({case_pos, i}, text <> " " <> to_string(label))
      |> then_walk(body, case_pos ++ [i], seen)
    end)
  end

  defp walk_session({tag, ty, cont}, pos, seen, cat) when tag in [:send, :recv] do
    cat
    |> add_action(pos, action_text({tag, ty, :end}))
    |> then_walk(cont, pos ++ [:k], seen)
  end

  defp walk_session({tag, name, ty, cont}, pos, seen, cat)
       when tag in [:dsend, :drecv, :esend, :erecv] do
    cat
    |> add_action(pos, action_text({tag, name, ty, :end}))
    |> then_walk(cont, pos ++ [:k], seen)
  end

  defp walk_session(_other, _pos, _seen, cat), do: cat

  defp then_walk(cat, proto, pos, seen), do: walk_session(proto, pos, seen, cat)

  defp action_text(proto), do: Muro.Session.step_proto(proto)

  defp walk_choreo(:end, _pos, cat), do: cat

  defp walk_choreo({:comm, a, b, label, ty, cont}, pos, cat) do
    cat
    |> add_action(pos, Muro.Choreo.show_message(a, b, label, ty))
    |> then_walk_g(cont, pos ++ [:k])
  end

  defp walk_choreo({:choice, role, branches}, pos, cat) do
    branches
    |> Enum.with_index()
    |> Enum.reduce(cat, fn {{label, body}, i}, cat ->
      cat
      |> add_branch({pos, i}, "#{role} chooses #{label}")
      |> then_walk_g(body, pos ++ [i])
    end)
  end

  defp then_walk_g(cat, proto, pos), do: walk_choreo(proto, pos, cat)

  defp add_action(cat, id, text), do: %{cat | actions: cat.actions ++ [%{id: id, text: text}]}

  defp add_branch(cat, id, text), do: %{cat | branches: cat.branches ++ [%{id: id, text: text}]}

  defp fresh(prep) do
    %{
      kind: prep.kind,
      name: prep.name,
      proto: prep.proto,
      mult: prep.mult,
      book: prep.book,
      roles: prep.roles,
      env: %{},
      idx: %{},
      pos: [],
      scope: start_scope(prep),
      stopped: false,
      head: nil,
      ended: false,
      hist: []
    }
  end

  defp read_trace("-") do
    case IO.read(:stdio, :eof) do
      :eof -> {:ok, ""}
      data when is_binary(data) -> {:ok, data}
    end
  end

  defp read_trace({:text, data}) when is_binary(data), do: {:ok, data}

  defp read_trace(path) when is_binary(path) do
    case File.read(path) do
      {:ok, data} -> {:ok, data}
      {:error, _} -> {:error, "missing file #{path}"}
    end
  end

  defp parse_lines(text) do
    text
    |> String.split(~r/\r?\n/)
    |> Enum.with_index(1)
    |> Enum.reduce_while({:ok, []}, fn {line, n}, {:ok, acc} ->
      cond do
        String.trim(line) == "" ->
          {:cont, {:ok, acc}}

        String.starts_with?(String.trim_leading(line), "#") ->
          {:cont, {:ok, acc}}

        true ->
          case JSON.decode(line) do
            {:ok, obj} when is_map(obj) ->
              case id_of(obj) do
                {:ok, id} -> {:cont, {:ok, acc ++ [%{line: n, id: id, obj: obj}]}}
                {:error, msg} -> {:halt, {:error, "line #{n}: #{msg}"}}
              end

            {:ok, _} ->
              {:halt, {:error, "line #{n}: expected an object"}}

            {:error, _} ->
              {:halt, {:error, "line #{n}: malformed JSON"}}
          end
      end
    end)
  end

  defp id_of(obj) do
    case Map.fetch(obj, "id") do
      :error -> {:ok, ""}
      {:ok, id} when is_binary(id) -> {:ok, id}
      {:ok, _} -> {:error, "id must be a string"}
    end
  end

  defp judge(prep, [], opts) do
    st = fresh(prep)
    report(prep, [{"", st}], 0, MapSet.new(), MapSet.new(), nil, opts)
  end

  defp judge(prep, events, opts) do
    walk(prep, events, %{}, [], 0, MapSet.new(), MapSet.new(), opts)
  end

  defp walk(prep, [], inst, order, events, actions, branches, opts) do
    report(
      prep,
      Enum.map(order, fn id -> {id, inst[id]} end),
      events,
      actions,
      branches,
      nil,
      opts
    )
  end

  defp walk(prep, [row | rest], inst, order, events, actions, branches, opts) do
    st = Map.get(inst, row.id, fresh(prep))
    order = if Map.has_key?(inst, row.id), do: order, else: order ++ [row.id]

    case take(prep, st, row) do
      {:ok, st2, cover} ->
        actions = put_cover(actions, cover.action)
        branches = put_cover(branches, cover.branch)

        walk(
          prep,
          rest,
          Map.put(inst, row.id, st2),
          order,
          events + 1,
          actions,
          branches,
          opts
        )

      {:error, reason, expected, observed} ->
        st2 = %{st | hist: st.hist ++ [{row.line, observed}]}

        violation = %{
          line: row.line,
          reason: reason,
          observed: observed,
          expected: expected,
          prefix: st2.hist,
          id: row.id
        }

        report(
          prep,
          Enum.map(order, fn id ->
            {id, if(id == row.id, do: st2, else: Map.get(inst, id, fresh(prep)))}
          end),
          events,
          actions,
          branches,
          violation,
          opts
        )
    end
  end

  defp put_cover(set, nil), do: set
  defp put_cover(set, id), do: MapSet.put(set, id)

  defp take(prep, st, row) do
    case read_event(prep, row.obj, row.line) do
      {:error, reason} ->
        {:error, reason, expected_of(st), row.obj}

      {:ok, ev} ->
        case step(st, ev) do
          {:ok, st2, cover} ->
            {:ok, %{st2 | hist: st.hist ++ [{row.line, row.obj}]}, cover}

          {:error, reason, expected} ->
            {:error, reason, expected, row.obj}
        end
    end
  end

  defp read_event(%{kind: :session}, obj, line) do
    with {:ok, action} <- need_string(obj, "action", line),
         {:ok, role} <- need_string(obj, "role", line),
         {:ok, label} <- optional_label(obj, line) do
      {:ok,
       %{
         action: action,
         role: role,
         label: label,
         payload: Map.get(obj, "payload"),
         has_payload: Map.has_key?(obj, "payload"),
         line: line
       }}
    else
      {:error, msg} -> {:error, msg}
    end
  end

  defp read_event(%{kind: :choreography}, obj, line) do
    with {:ok, action} <- need_string(obj, "action", line) do
      if action == "choose" do
        with {:ok, role} <- need_string(obj, "role", line),
             {:ok, label} <- need_label(obj, line) do
          {:ok, %{kind: :choose, action: action, role: role, label: label, line: line}}
        end
      else
        with {:ok, from} <- message_from(obj, line),
             {:ok, to} <- need_string(obj, "to", line) do
          {:ok, %{kind: :msg, action: action, from: from, to: to, line: line}}
        end
      end
    end
  end

  defp message_from(obj, _line) do
    from = Map.get(obj, "from")
    role = Map.get(obj, "role")

    cond do
      is_binary(from) and is_binary(role) and from != role ->
        {:error, "from and role disagree"}

      is_binary(from) ->
        {:ok, from}

      is_binary(role) ->
        {:ok, role}

      Map.has_key?(obj, "from") and not is_binary(from) ->
        {:error, "from must be a string"}

      Map.has_key?(obj, "role") and not is_binary(role) ->
        {:error, "role must be a string"}

      true ->
        {:error, "missing from"}
    end
  end

  defp need_string(obj, key, _line) do
    case Map.fetch(obj, key) do
      :error -> {:error, "missing #{key}"}
      {:ok, value} when is_binary(value) -> {:ok, value}
      {:ok, _} -> {:error, "#{key} must be a string"}
    end
  end

  defp optional_label(obj, _line) do
    case Map.fetch(obj, "label") do
      :error -> {:ok, nil}
      {:ok, value} -> label_text(value)
    end
  end

  defp need_label(obj, _line) do
    case Map.fetch(obj, "label") do
      :error -> {:error, "missing label"}
      {:ok, value} -> label_text(value)
    end
  end

  defp label_text(n) when is_integer(n) and n >= 0, do: {:ok, Integer.to_string(n)}
  defp label_text(text) when is_binary(text), do: {:ok, text}
  defp label_text(_), do: {:error, "label must be a string"}

  # `expose` fails with `{:error, msg}`. Callers match the 3-tuple that a
  # refused step already returns, so an expose failure is that shape too.
  defp step(%{kind: :session} = st, ev) do
    case expose(st) do
      {:ok, st} -> session_step(st, ev)
      {:error, msg} -> {:error, msg, ["end"]}
    end
  end

  defp step(%{kind: :choreography} = st, ev) do
    case expose(st) do
      {:ok, st} -> choreo_step(st, ev)
      {:error, msg} -> {:error, msg, ["end"]}
    end
  end

  defp session_step(st, ev) do
    cond do
      ev.role != st.name ->
        {:error, "wrong role #{ev.role}", expected_lines(st)}

      st.ended or st.stopped ->
        {:error, nil, ["end"]}

      ev.action == "stop" and st.mult == :linear ->
        {:error, "linear channel abandoned", expected_lines(st)}

      ev.action == "stop" ->
        {:ok, %{st | stopped: true, head: :stopped, ended: false}, %{action: nil, branch: nil}}

      ev.action not in ["send", "recv", "choose", "branch", "stop"] ->
        {:error, "unknown action #{ev.action}", expected_lines(st)}

      true ->
        case bound_problem(st, ev) do
          {:error, reason} ->
            {:error, reason, expected_lines(st)}

          :ok ->
            match_transitions(st, ev)
        end
    end
  end

  defp match_transitions(st, ev) do
    results =
      Enum.map(transitions(st, ev), fn tr ->
        {tr, accept(tr, ev)}
      end)

    case Enum.find(results, fn {_tr, result} -> result == :ok end) do
      {tr, :ok} ->
        {:ok, apply_transition(st, tr, ev), %{action: tr.action_id, branch: tr.branch_id}}

      nil ->
        case Enum.find(results, fn {_tr, result} -> match?({:error, _}, result) end) do
          {_tr, {:error, reason}} -> {:error, reason, expected_lines(st)}
          nil -> {:error, nil, expected_lines(st)}
        end
    end
  end

  defp bound_problem(st, ev) do
    case evidence_head(st.head) do
      nil ->
        :ok

      {name, expr} ->
        case eval_bound(expr, st.idx, name, ev) do
          {:unknown, missing} ->
            if ev.has_payload and not nat_payload?(ev.payload) do
              {:error, "payload must be a nat"}
            else
              {:error, "payload for #{missing} required by evidence bound"}
            end

          :error ->
            {:error, "the bound of #{name} is not a number"}

          {:ok, bound} ->
            cond do
              ev.has_payload and not nat_payload?(ev.payload) ->
                {:error, "payload must be a nat"}

              ev.has_payload and ev.payload > bound ->
                {:error, "payload #{ev.payload} is above the bound #{bound}"}

              true ->
                :ok
            end
        end
    end
  end

  defp evidence_head({:esend, name, expr, _}), do: {name, expr}
  defp evidence_head({:erecv, name, expr, _}), do: {name, expr}
  defp evidence_head(_), do: nil

  defp nat_payload?(n), do: is_integer(n) and n >= 0

  defp accept(tr, ev) do
    with :ok <- verb_agree(tr, ev),
         :ok <- label_agree(tr, ev) do
      payload_agree(tr, ev)
    end
  end

  defp verb_agree(%{verb: verb}, %{action: action}) when verb == action, do: :ok
  defp verb_agree(_tr, _ev), do: :no

  defp label_agree(%{label: nil}, _ev), do: :ok

  defp label_agree(%{label: label}, ev) do
    cond do
      ev.label == label -> :ok
      ev.label == nil and selects?(ev, label) -> :ok
      true -> :no
    end
  end

  defp selects?(%{has_payload: true, payload: n}, label) when is_integer(n) and n >= 0 do
    Integer.to_string(n) == label
  end

  defp selects?(_, _), do: false

  defp payload_agree(%{pay: :unit}, ev) do
    if ev.has_payload and ev.payload != nil do
      {:error, "payload must be null"}
    else
      :ok
    end
  end

  defp payload_agree(%{pay: :nat}, ev) do
    cond do
      not ev.has_payload -> :ok
      nat_payload?(ev.payload) -> :ok
      true -> {:error, "payload must be a nat"}
    end
  end

  defp payload_agree(%{pay: :bit}, ev) do
    bit_payload(ev)
  end

  defp payload_agree(%{pay: {:bound, :unknown}}, ev) do
    cond do
      not ev.has_payload ->
        {:error, "payload required"}

      not nat_payload?(ev.payload) ->
        {:error, "payload must be a nat"}

      true ->
        :ok
    end
  end

  defp payload_agree(%{pay: {:bound, bound}}, ev) do
    cond do
      not ev.has_payload ->
        {:error, "payload required"}

      not nat_payload?(ev.payload) ->
        {:error, "payload must be a nat"}

      ev.payload > bound ->
        {:error, "payload #{ev.payload} is above the bound #{bound}"}

      true ->
        :ok
    end
  end

  defp payload_agree(%{pay: {:eq, n}}, ev) do
    cond do
      not ev.has_payload ->
        :ok

      ev.payload == n ->
        :ok

      nat_payload?(ev.payload) ->
        {:error, "label and payload disagree"}

      true ->
        {:error, "payload must be a nat"}
    end
  end

  defp payload_agree(%{pay: :any}, _ev), do: :ok
  defp payload_agree(%{pay: :none}, _ev), do: :ok

  defp bit_payload(ev) do
    cond do
      not ev.has_payload ->
        :ok

      ev.payload in [0, 1] and ev.label in [nil, Integer.to_string(ev.payload)] ->
        :ok

      ev.payload in [0, 1] ->
        {:error, "label and payload disagree"}

      true ->
        {:error, "payload must be 0 or 1"}
    end
  end

  defp apply_transition(st, tr, ev) do
    %{
      st
      | proto: tr.cont,
        pos: tr.cont_pos,
        idx: bind_idx(st.idx, tr, ev),
        head: nil,
        ended: false
    }
  end

  defp bind_idx(idx, %{bind: nil}, _ev), do: idx

  defp bind_idx(idx, %{bind: name, pay: {:eq, n}}, _ev), do: Map.put(idx, name, {:lit, n})

  defp bind_idx(idx, %{bind: name, pay: {:bound, _}}, ev),
    do: Map.put(idx, name, {:lit, ev.payload})

  defp bind_idx(idx, %{bind: name, pay: :nat}, %{has_payload: true, payload: n})
       when is_integer(n) and n >= 0,
       do: Map.put(idx, name, {:lit, n})

  defp bind_idx(idx, %{bind: name, pay: :nat}, %{has_payload: false}),
    do: Map.put(idx, name, :unknown)

  defp bind_idx(idx, _tr, _ev), do: idx

  defp transitions(st, ev \\ nil) do
    case st.head do
      {:send, ty, cont} ->
        [plain("send", ty, cont, st.pos, nil)]

      {:recv, ty, cont} ->
        [plain("recv", ty, cont, st.pos, nil)]

      {:dsend, name, ty, {:case, {:name, name}, arms}} ->
        case_arms("send", name, ty, arms, st.pos, nil)

      {:drecv, name, ty, {:case, {:name, name}, arms}} ->
        case_arms("recv", name, ty, arms, st.pos, nil)

      {:esend, name, expr, {:case, {:name, name}, arms}} ->
        case_arms("send", name, :nat, arms, st.pos, expr)

      {:erecv, name, expr, {:case, {:name, name}, arms}} ->
        case_arms("recv", name, :nat, arms, st.pos, expr)

      {:dsend, name, ty, cont} ->
        [plain("send", ty, cont, st.pos, name)]

      {:drecv, name, ty, cont} ->
        [plain("recv", ty, cont, st.pos, name)]

      {:esend, name, expr, cont} ->
        [evidence("send", name, expr, cont, st.pos, st.idx, ev)]

      {:erecv, name, expr, cont} ->
        [evidence("recv", name, expr, cont, st.pos, st.idx, ev)]

      {:isend, _name, left, right} ->
        bit_arms("send", st.head, left, right, st.pos)

      {:irecv, _name, left, right} ->
        bit_arms("recv", st.head, left, right, st.pos)

      {:choose, left, right} ->
        choice_arms("choose", left, right, st.pos)

      {:branch, left, right} ->
        choice_arms("branch", left, right, st.pos)

      _ ->
        []
    end
  end

  defp plain(verb, ty, cont, pos, bind) do
    text = Muro.Session.step_proto(verb_proto(verb, ty))

    %{
      verb: verb,
      label: nil,
      pay: pay_kind(ty),
      expected: text,
      action_id: pos,
      branch_id: nil,
      cont: cont,
      cont_pos: pos ++ [:k],
      bind: bind,
      arm: :act
    }
  end

  defp verb_proto("send", ty), do: {:send, ty, :end}
  defp verb_proto("recv", ty), do: {:recv, ty, :end}

  defp evidence(verb, name, expr, cont, pos, idx, ev) do
    text = Muro.Session.step_proto(evidence_proto(verb, name, expr))
    bound = eval_bound(expr, idx, name, ev)

    pay =
      case bound do
        {:ok, n} -> {:bound, n}
        {:unknown, _name} -> {:bound, :unknown}
        :error -> {:bound, -1}
      end

    %{
      verb: verb,
      label: nil,
      pay: pay,
      expected: text,
      action_id: pos,
      branch_id: nil,
      cont: cont,
      cont_pos: pos ++ [:k],
      bind: name,
      arm: :act
    }
  end

  defp evidence_proto("send", name, expr), do: {:esend, name, expr, :end}
  defp evidence_proto("recv", name, expr), do: {:erecv, name, expr, :end}

  defp case_arms(verb, name, ty, arms, pos, expr) do
    text =
      if expr do
        Muro.Session.step_proto(evidence_proto(verb, name, expr))
      else
        Muro.Session.step_proto(dep_proto(verb, name, ty))
      end

    case_pos = pos ++ [:k]

    Enum.with_index(arms, fn {label, body}, i ->
      label = to_string(label)

      value =
        case Integer.parse(label) do
          {n, ""} -> n
          _ -> nil
        end

      pay = if value == nil, do: :any, else: {:eq, value}

      %{
        verb: verb,
        label: label,
        pay: pay,
        expected: text <> " " <> label,
        action_id: pos,
        branch_id: {case_pos, i},
        cont: body,
        cont_pos: case_pos ++ [i],
        bind: name,
        arm: i
      }
    end)
  end

  defp dep_proto("send", name, ty), do: {:dsend, name, ty, :end}
  defp dep_proto("recv", name, ty), do: {:drecv, name, ty, :end}

  defp bit_arms(verb, head, left, right, pos) do
    text = Muro.Session.step_proto(head)

    [
      bit_arm(verb, text, 0, left, pos),
      bit_arm(verb, text, 1, right, pos)
    ]
  end

  defp bit_arm(verb, text, arm, cont, pos) do
    %{
      verb: verb,
      label: Integer.to_string(arm),
      pay: :bit,
      expected: text <> " " <> Integer.to_string(arm),
      action_id: pos,
      branch_id: {pos, arm},
      cont: cont,
      cont_pos: pos ++ [arm],
      bind: nil,
      arm: arm
    }
  end

  defp choice_arms(verb, left, right, pos) do
    [
      choice_arm(verb, 0, left, pos),
      choice_arm(verb, 1, right, pos)
    ]
  end

  defp choice_arm(verb, arm, cont, pos) do
    %{
      verb: verb,
      label: Integer.to_string(arm),
      pay: :none,
      expected: verb <> " " <> Integer.to_string(arm),
      action_id: nil,
      branch_id: {pos, arm},
      cont: cont,
      cont_pos: pos ++ [arm],
      bind: nil,
      arm: arm
    }
  end

  defp pay_kind(:nat), do: :nat
  defp pay_kind({:bnat, _}), do: :nat
  defp pay_kind(:bit), do: :bit
  defp pay_kind(:unit), do: :unit
  defp pay_kind(_), do: :any

  defp expected_lines(st) do
    lines = Enum.map(transitions(st), & &1.expected)

    lines =
      if st.mult == :affine and not st.ended and not st.stopped do
        lines ++ ["stop"]
      else
        lines
      end

    if lines == [], do: ["end"], else: lines
  end

  defp expected_of(st) do
    case expose(st) do
      {:ok, st} ->
        if st.kind == :session, do: expected_lines(st), else: choreo_expected(st)

      {:error, _} ->
        ["end"]
    end
  end

  defp choreo_step(st, ev) do
    cond do
      st.ended ->
        {:error, nil, ["end"]}

      ev.kind == :choose ->
        if ev.role in st.roles do
          advance_choice(st, ev)
        else
          {:error, "unknown role #{ev.role}", choreo_expected(st)}
        end

      true ->
        case Enum.find([ev.from, ev.to], &(&1 not in st.roles)) do
          nil -> advance_msg(st, ev)
          name -> {:error, "unknown role #{name}", choreo_expected(st)}
        end
    end
  end

  defp advance_choice(st, ev) do
    case st.head do
      {:choice, role, branches} ->
        case Enum.find_index(branches, fn {label, _} -> label == ev.label and role == ev.role end) do
          nil ->
            {:error, nil, choreo_expected(st)}

          i ->
            case Muro.Choreo.advance(st.proto, {:pick, ev.role, ev.label}) do
              {:ok, next} ->
                {:ok, %{st | proto: next, pos: st.pos ++ [i], head: nil, ended: false},
                 %{action: nil, branch: {st.pos, i}}}

              :no ->
                {:error, nil, choreo_expected(st)}
            end
        end

      _ ->
        {:error, nil, choreo_expected(st)}
    end
  end

  defp advance_msg(st, ev) do
    ty =
      case st.head do
        {:comm, a, b, label, ty, _}
        when a == ev.from and b == ev.to and label == ev.action ->
          ty

        _ ->
          :unit
      end

    case Muro.Choreo.advance(st.proto, {:msg, ev.from, ev.to, ev.action, ty}) do
      {:ok, next} ->
        {:ok, %{st | proto: next, pos: st.pos ++ [:k], head: nil, ended: false},
         %{action: st.pos, branch: nil}}

      :no ->
        {:error, nil, choreo_expected(st)}
    end
  end

  defp choreo_expected(st) do
    case st.head do
      :end ->
        ["end"]

      {:comm, a, b, label, ty, _} ->
        [Muro.Choreo.show_message(a, b, label, ty)]

      {:choice, role, branches} ->
        Enum.map(branches, fn {label, _} -> "#{role} chooses #{label}" end)

      _ ->
        ["end"]
    end
  end

  defp expose(st), do: expose(st, MapSet.new(), 0)

  defp expose(%{kind: :choreography} = st, _seen, _n) do
    {:ok, %{st | head: st.proto, ended: st.proto == :end}}
  end

  defp expose(st, seen, n) do
    cond do
      n > 1000 ->
        {:error, "unguarded session call"}

      st.stopped ->
        {:ok, %{st | head: :stopped, ended: false}}

      st.proto == :end ->
        {:ok, %{st | head: :end, ended: true}}

      match?({:rec, _, _}, st.proto) ->
        {:rec, name, body} = st.proto
        key = {:rec, name, st.pos}

        if MapSet.member?(seen, key) do
          {:error, "unguarded session call"}
        else
          env = Map.put(st.env, name, {st.proto, st.pos})
          expose(%{st | proto: body, env: env}, MapSet.put(seen, key), n + 1)
        end

      match?({:svar, _}, st.proto) ->
        {:svar, name} = st.proto

        case Map.get(st.env, name) do
          nil ->
            {:error, "free session variable #{name}"}

          {term, pos} ->
            key = {:svar, name, pos}

            if MapSet.member?(seen, key) do
              {:error, "unguarded session call"}
            else
              expose(%{st | proto: term, pos: pos}, MapSet.put(seen, key), n + 1)
            end
        end

      match?({:sjump, _, _}, st.proto) ->
        {:sjump, target, args} = st.proto

        with {:ok, args} <- ground_args(args, st.idx),
             {:ok, opened} <- Muro.Session.open_applied(st.book, jump_name(target), args) do
          # A `{:dual, name}` target is the other end of `name`. `dual/1`
          # of a jump is still a jump, so the guard sees the dual.
          proto = jump_proto(target, opened.proto)

          if match?({:sjump, _, _}, proto) do
            {:error, "unguarded session call"}
          else
            expose(%{st | proto: proto, pos: [], env: %{}, scope: target}, seen, n + 1)
          end
        end

      true ->
        {:ok, %{st | head: st.proto, ended: false}}
    end
  end

  defp jump_proto({:dual, name}, proto) when is_binary(name), do: Muro.Session.dual(proto)
  defp jump_proto(_target, proto), do: proto

  defp jump_name({:dual, name}), do: name
  defp jump_name(name), do: name

  defp ground_args(args, idx) do
    Enum.reduce_while(args, {:ok, []}, fn arg, {:ok, acc} ->
      case eval_ix(arg, idx) do
        {:ok, n} -> {:cont, {:ok, acc ++ [{:lit, n}]}}
        _ -> {:cont, {:ok, acc ++ [arg]}}
      end
    end)
  end

  # The binder of this evidence step is in scope in its bound, and it
  # shadows an earlier binding of the same name. An omitted payload is
  # unknown, so a bound that names it cannot be checked.
  defp eval_bound(expr, idx, name, ev) do
    eval_ix(expr, shadow_binder(idx, name, ev))
  end

  defp shadow_binder(idx, _name, nil), do: idx

  defp shadow_binder(idx, name, ev) do
    cond do
      ev.has_payload and nat_payload?(ev.payload) ->
        Map.put(idx, name, {:lit, ev.payload})

      not ev.has_payload ->
        Map.put(idx, name, :unknown)

      true ->
        idx
    end
  end

  defp eval_ix({:lit, n}, _idx) when is_integer(n) and n >= 0, do: {:ok, n}

  defp eval_ix({:var, name}, idx) do
    case Map.get(idx, name) do
      {:lit, n} when is_integer(n) and n >= 0 -> {:ok, n}
      :unknown -> {:unknown, name}
      _ -> :error
    end
  end

  defp eval_ix({:suc, expr}, idx) do
    case eval_ix(expr, idx) do
      {:ok, n} -> {:ok, n + 1}
      {:unknown, name} -> {:unknown, name}
      :error -> :error
    end
  end

  defp eval_ix(_, _), do: :error

  defp report(prep, instances, events, actions, branches, violation, opts) do
    finished = Enum.count(instances, fn {_id, st} -> at_end?(st) end)
    total = length(instances)
    act_hit = Enum.count(prep.catalog.actions, &MapSet.member?(actions, &1.id))
    br_hit = Enum.count(prep.catalog.branches, &MapSet.member?(branches, &1.id))

    stats = %{
      events: events,
      instances: total,
      actions: {act_hit, length(prep.catalog.actions)},
      branches: {br_hit, length(prep.catalog.branches)},
      finished: {finished, total}
    }

    missing_actions =
      if violation == nil and opts[:require_all_actions] do
        for item <- prep.catalog.actions, not MapSet.member?(actions, item.id), do: item.text
      else
        []
      end

    missing_branches =
      if violation == nil and opts[:require_all_branches] do
        for item <- prep.catalog.branches, not MapSet.member?(branches, item.id), do: item.text
      else
        []
      end

    incomplete =
      if violation == nil and opts[:complete] do
        for {id, st} <- instances, not at_end?(st) do
          %{id: id, expected: expected_of(st), prefix: st.hist}
        end
      else
        []
      end

    ok =
      violation == nil and incomplete == [] and missing_actions == [] and missing_branches == []

    body = %{
      text: stats_text(prep, stats),
      stderr: stderr_text(violation, incomplete, missing_actions, missing_branches),
      json:
        json_text(
          prep,
          stats,
          ok,
          violation,
          incomplete,
          missing_actions,
          missing_branches,
          opts
        )
    }

    if ok, do: {:ok, body}, else: {:error, body}
  end

  defp at_end?(st) do
    case expose(st) do
      {:ok, %{ended: true, stopped: false}} -> true
      _ -> false
    end
  end

  defp stats_text(prep, stats) do
    {a, at} = stats.actions
    {b, bt} = stats.branches
    {f, ft} = stats.finished

    """
    protocol: #{prep.name} (#{kind_name(prep.kind)})
    events: #{stats.events}
    instances: #{stats.instances}
    actions: #{a}/#{at}
    branches: #{b}/#{bt}
    finished: #{f}/#{ft}
    """
  end

  defp stderr_text(nil, [], [], []), do: ""

  defp stderr_text(violation, incomplete, actions, branches) do
    parts =
      [violation_text(violation), incomplete_text(incomplete), coverage_text(actions, branches)]
      |> Enum.reject(&(&1 == ""))

    Enum.join(parts, "\n")
  end

  defp violation_text(nil), do: ""

  defp violation_text(v) do
    head =
      cond do
        is_binary(v.reason) -> "line #{v.line}: #{v.reason}"
        true -> "line #{v.line}: observed #{encode(v.observed)}"
      end

    head <>
      "\nobserved: #{encode(v.observed)}\nexpected:\n" <>
      indent_lines(v.expected) <> "\nprefix:\n" <> prefix_lines(v.prefix)
  end

  defp incomplete_text([]), do: ""

  defp incomplete_text(rows) do
    Enum.map_join(rows, "\n", fn row ->
      "incomplete: instance #{inspect(row.id)}\nexpected:\n" <>
        indent_lines(row.expected) <> "\nprefix:\n" <> prefix_lines(row.prefix)
    end)
  end

  defp coverage_text([], []), do: ""

  defp coverage_text(actions, branches) do
    parts = []

    parts =
      if actions == [] do
        parts
      else
        parts ++ ["actions not covered:\n" <> indent_lines(actions)]
      end

    parts =
      if branches == [] do
        parts
      else
        parts ++ ["branches not covered:\n" <> indent_lines(branches)]
      end

    Enum.join(parts, "\n")
  end

  defp indent_lines([]), do: ""

  defp indent_lines(lines) do
    Enum.map_join(lines, "\n", &("  " <> &1))
  end

  defp prefix_lines([]), do: ""

  defp prefix_lines(rows) do
    Enum.map_join(rows, "\n", fn {line, obj} ->
      "  line #{line}: #{encode(obj)}"
    end)
  end

  defp encode(obj), do: JSON.encode!(obj)

  defp json_text(prep, stats, ok, violation, incomplete, actions, branches, _opts) do
    {a, at} = stats.actions
    {b, bt} = stats.branches
    {f, ft} = stats.finished

    obj = %{
      "ok" => ok,
      "protocol" => prep.name,
      "kind" => kind_name(prep.kind),
      "events" => stats.events,
      "instances" => stats.instances,
      "actions" => %{"covered" => a, "total" => at},
      "branches" => %{"covered" => b, "total" => bt},
      "finished" => %{"done" => f, "total" => ft}
    }

    obj =
      if violation do
        extra = %{
          "line" => violation.line,
          "observed" => violation.observed,
          "expected" => violation.expected,
          "prefix" =>
            Enum.map(violation.prefix, fn {line, event} ->
              %{"line" => line, "event" => event}
            end)
        }

        extra = if violation.reason, do: Map.put(extra, "reason", violation.reason), else: extra
        Map.merge(obj, extra)
      else
        obj
      end

    obj =
      if incomplete == [] do
        obj
      else
        Map.put(obj, "incomplete", Enum.map(incomplete, &incomplete_json/1))
      end

    obj = if actions == [], do: obj, else: Map.put(obj, "actions_not_covered", actions)
    obj = if branches == [], do: obj, else: Map.put(obj, "branches_not_covered", branches)
    JSON.encode!(obj) <> "\n"
  end

  defp incomplete_json(row) do
    %{
      "id" => row.id,
      "expected" => row.expected,
      "prefix" =>
        Enum.map(row.prefix, fn {line, event} -> %{"line" => line, "event" => event} end)
    }
  end

  # Generation stops a path when it repeats a step: the same arm at the
  # same position of the same session. An sjump opens the target and
  # restarts pos at [], so the position alone does not tell two sessions
  # apart. The scope is the session whose body is current. A
  # {:dual, name} target stays distinct from name, so a jump from one
  # end to the other is not a repeat. A self-call jumps to the session
  # it is already in, so it repeats and the path stops.
  defp loop_key(st, step), do: {Map.get(st, :scope), st.pos, step.arm}

  # The scope of the starting protocol. A call to an earlier session is
  # inlined, so an sjump left in the body is a recursive call, to the
  # session itself or to the one it aliases (stream0 := stream 0). When
  # every jump in the body names one target, the body is that session's,
  # and the scope starts as that target. Otherwise it starts as the name.
  defp start_scope(%{kind: :session} = prep) do
    case prep.proto |> jump_targets([]) |> Enum.uniq() do
      [target] -> target
      _ -> prep.name
    end
  end

  defp start_scope(prep), do: prep.name

  defp jump_targets({:sjump, target, _args}, acc), do: [target | acc]

  defp jump_targets(term, acc) when is_tuple(term) do
    Enum.reduce(Tuple.to_list(term), acc, &jump_targets/2)
  end

  defp jump_targets(terms, acc) when is_list(terms) do
    Enum.reduce(terms, acc, &jump_targets/2)
  end

  defp jump_targets(_other, acc), do: acc

  defp explore(_st, _acc, _budget, _seen, traces, limit) when length(traces) >= limit do
    {:ok, traces}
  end

  defp explore(st, acc, budget, seen, traces, limit) do
    case expose(st) do
      {:error, msg} ->
        {:error, msg}

      {:ok, st} ->
        cond do
          st.ended ->
            {:ok, traces ++ [Enum.reverse(acc)]}

          budget <= 0 ->
            {:ok, traces ++ [Enum.reverse(acc)]}

          true ->
            steps = gen_steps(st)
            fresh = Enum.reject(steps, fn step -> MapSet.member?(seen, loop_key(st, step)) end)

            if fresh == [] do
              {:ok, traces ++ [Enum.reverse(acc)]}
            else
              Enum.reduce_while(fresh, {:ok, traces}, fn step, {:ok, traces} ->
                if length(traces) >= limit do
                  {:halt, {:ok, traces}}
                else
                  case drive(st, step.event) do
                    {:error, msg} ->
                      {:halt, {:error, "generate: #{msg}"}}

                    {:ok, st2} ->
                      seen2 = MapSet.put(seen, loop_key(st, step))

                      case explore(st2, [step.event | acc], budget - 1, seen2, traces, limit) do
                        {:ok, traces} -> {:cont, {:ok, traces}}
                        {:error, _} = err -> {:halt, err}
                      end
                  end
                end
              end)
            end
        end
    end
  end

  defp drive(st, event) do
    ev = generated_event(st, event)

    case step(st, ev) do
      {:ok, st2, _} -> {:ok, st2}
      {:error, reason, _expected} -> {:error, reason || "refused"}
    end
  end

  defp generated_event(%{kind: :session} = st, event) do
    %{
      action: event["action"],
      role: event["role"] || st.name,
      label: event["label"],
      payload: Map.get(event, "payload"),
      has_payload: Map.has_key?(event, "payload"),
      line: 0
    }
  end

  defp generated_event(%{kind: :choreography}, event) do
    if event["action"] == "choose" do
      %{
        kind: :choose,
        action: "choose",
        role: event["role"],
        label: event["label"],
        line: 0
      }
    else
      %{
        kind: :msg,
        action: event["action"],
        from: event["from"],
        to: event["to"],
        line: 0
      }
    end
  end

  defp gen_steps(%{kind: :choreography} = st) do
    case st.head do
      {:comm, a, b, label, ty, _} ->
        event = %{"from" => a, "to" => b, "action" => label}
        event = maybe_pay(event, ty)
        [%{arm: :act, event: event}]

      {:choice, role, branches} ->
        Enum.with_index(branches, fn {label, _}, i ->
          %{arm: i, event: %{"action" => "choose", "role" => role, "label" => label}}
        end)

      _ ->
        []
    end
  end

  defp gen_steps(st) do
    Enum.map(transitions(st), fn tr ->
      %{arm: tr.arm, event: session_event(st, tr)}
    end)
  end

  defp session_event(st, tr) do
    event = %{"role" => st.name, "action" => tr.verb}
    event = if tr.label, do: Map.put(event, "label", tr.label), else: event
    put_generated_payload(event, tr)
  end

  defp put_generated_payload(event, %{pay: :nat}), do: Map.put(event, "payload", 0)

  defp put_generated_payload(event, %{pay: {:bound, n}}) when is_integer(n) and n >= 0,
    do: Map.put(event, "payload", 0)

  defp put_generated_payload(event, %{pay: {:bound, :unknown}}),
    do: Map.put(event, "payload", 0)

  defp put_generated_payload(event, %{pay: {:eq, n}, label: label}) do
    event = if label, do: Map.put(event, "label", label), else: event
    Map.put(event, "payload", n)
  end

  defp put_generated_payload(event, %{pay: :bit, label: label}) do
    n = if label == "1", do: 1, else: 0
    event |> Map.put("label", Integer.to_string(n)) |> Map.put("payload", n)
  end

  defp put_generated_payload(event, %{pay: :unit}), do: event
  defp put_generated_payload(event, %{pay: :any}), do: event
  defp put_generated_payload(event, %{pay: :none}), do: event
  defp put_generated_payload(event, _), do: event

  defp maybe_pay(event, :nat), do: Map.put(event, "payload", 0)
  defp maybe_pay(event, :bit), do: Map.put(event, "payload", 0)
  defp maybe_pay(event, _), do: event

  defp render(traces) do
    traces
    |> Enum.with_index(1)
    |> Enum.map_join("\n\n", fn {events, i} ->
      id = Integer.to_string(i)
      body = Enum.map_join(events, "\n", fn event -> JSON.encode!(Map.put(event, "id", id)) end)
      header = "# trace #{i}"
      if body == "", do: header, else: header <> "\n" <> body
    end)
    |> Kernel.<>("\n")
  end
end
