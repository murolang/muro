defmodule Muro.Emit.Lean.Choreo do
  @moduledoc false

  alias Muro.Emit.Lean.{Machine, Name}

  @doc false
  # `preamble` is the step list of a family of this choreography, or nil
  # when no family uses the monitor.
  def render(image, preamble, used, ctor_seed)
      when is_map(image) and is_struct(used, MapSet) and is_struct(ctor_seed, MapSet) do
    case table(image) do
      {:error, _} = err ->
        err

      {:ok, info} ->
        {names, used, ctor_seed} = claim(image, info, preamble != nil, used, ctor_seed)

        {:ok, source(image, info, names, preamble), outline(image, names, preamble), used,
         ctor_seed}
    end
  end

  @doc false
  def render_family(cfam, monitor, used, ctor_seed)
      when is_map(cfam) and is_map(monitor) and is_struct(ctor_seed, MapSet) do
    {ns, used} = Machine.claim(Name.camel(cfam.name), used)
    inner = MapSet.union(used, Machine.ctor_used())
    bases = ["State", "new", "stepShared", "step", "done", "sharedDone", "newShared"]

    {funs, inner} =
      Enum.reduce(bases, {%{}, inner}, fn base, {map, inner} ->
        {ident, inner} = Machine.claim(base, inner)
        {Map.put(map, base, ident), inner}
      end)

    outline = %{
      name: cfam.name,
      plan: cfam.plan,
      ns: ns,
      fns: funs,
      monitor: monitor.step
    }

    ctor_seed = Machine.remember(ctor_seed, [ns] ++ Map.values(funs))
    {:ok, family_source(cfam, monitor, ns, funs), outline, inner, ctor_seed}
  end

  defp table(image) do
    Enum.reduce_while(image.nodes, {:ok, []}, fn node, {:ok, acc} ->
      case arms(node) do
        :error -> {:halt, {:error, "lean: unsupported choreography #{image.name}"}}
        {:ok, arms} -> {:cont, {:ok, acc ++ [{node, arms}]}}
      end
    end)
    |> case do
      {:error, _} = err ->
        err

      {:ok, rows} ->
        unless start_ok?(image.start, image.nodes) do
          {:error, "lean: unsupported choreography #{image.name}"}
        else
          {:ok, %{rows: rows, roles: roles(rows), msgs: msgs(rows), choices: choices(rows)}}
        end
    end
  end

  defp start_ok?(:done, _nodes), do: true
  defp start_ok?({:state, id}, nodes), do: Enum.any?(nodes, &(&1.id == id))
  defp start_ok?(_, _), do: false

  defp arms(%{kind: :msg, from: from, to: to, label_s: label, dest: dest})
       when is_binary(from) and is_binary(to) and is_binary(label) do
    case simple(dest) do
      {:ok, d} -> {:ok, [{:msg, from, to, label, d}]}
      :error -> :error
    end
  end

  defp arms(%{kind: :pick, role: role, arms: arms}) when is_binary(role) and is_list(arms) do
    Enum.reduce_while(arms, [], fn
      {label, dest}, acc when is_binary(label) ->
        case simple(dest) do
          {:ok, d} -> {:cont, acc ++ [{:choose, role, label, d}]}
          :error -> {:halt, :error}
        end

      _, _ ->
        {:halt, :error}
    end)
    |> case do
      :error -> :error
      list -> {:ok, list}
    end
  end

  defp arms(_), do: :error

  defp simple(:done), do: {:ok, :done}
  defp simple({:state, id}) when is_integer(id), do: {:ok, {:state, id}}
  defp simple(_), do: :error

  defp roles(rows) do
    rows
    |> Enum.flat_map(fn
      {%{kind: :msg, from: a, to: b}, _} -> [a, b]
      {%{kind: :pick, role: role}, _} -> [role]
      _ -> []
    end)
    |> Enum.uniq()
  end

  defp msgs(rows) do
    rows
    |> Enum.flat_map(fn {_, arms} ->
      for {:msg, _, _, label, _} <- arms, do: label
    end)
    |> Enum.uniq()
  end

  defp choices(rows) do
    rows
    |> Enum.flat_map(fn {_, arms} ->
      for {:choose, _, label, _} <- arms, do: label
    end)
    |> Enum.uniq()
  end

  defp claim(image, info, pre?, used, ctor_seed) do
    {type_raw, used} = Name.claim(Name.camel(image.name), used)
    type = Name.ident(type_raw)
    lower = lower_first(type_raw)
    {state, used} = Machine.claim(type_raw <> "State", used)
    {err, used} = Machine.claim(type_raw <> "Err", used)
    {ev, used} = Machine.claim(type_raw <> "Ev", used)
    {role, used} = Machine.claim(type_raw <> "Role", used)
    {msg, used} = Machine.claim(type_raw <> "Msg", used)
    {choice, used} = Machine.claim(type_raw <> "Choice", used)
    {new, used} = Machine.claim(lower <> "New", used)
    {done, used} = Machine.claim(lower <> "Done", used)
    {step, used} = Machine.claim(lower <> "Step", used)
    {pre, used} = if(pre?, do: Machine.claim(lower <> "Pre", used), else: {nil, used})
    {done_spec, used} = Machine.claim(done <> "Exact", used)
    {step_spec, used} = Machine.claim(step <> "Spec", used)

    tops = [
      type_raw,
      state,
      err,
      ev,
      role,
      msg,
      choice,
      new,
      done,
      step,
      pre,
      done_spec,
      step_spec
    ]

    ctor_seed = Machine.remember(ctor_seed, tops)

    ctor_used = Machine.ctor_set(ctor_seed)
    {invalid, ctor_used} = Machine.claim("invalid", ctor_used)

    {nodes, ctor_used} =
      Enum.reduce(info.rows, {%{}, ctor_used}, fn {node, _}, {map, ctor_used} ->
        {ctor, ctor_used} = Machine.claim(node.label, ctor_used)
        {Map.put(map, node.id, ctor), ctor_used}
      end)

    {done_ctor, _} = Machine.claim("done", ctor_used)

    {role_ctors, _} = claim_list(info.roles, Machine.ctor_set(ctor_seed))
    {msg_ctors, _} = claim_list(info.msgs, Machine.ctor_set(ctor_seed))
    {choice_ctors, _} = claim_list(info.choices, Machine.ctor_set(ctor_seed))

    names = %{
      type: type,
      state: state,
      err: err,
      ev: ev,
      role: role,
      msg: msg,
      choice: choice,
      new: new,
      done: done,
      step: step,
      pre: pre,
      done_spec: done_spec,
      step_spec: step_spec,
      invalid: invalid,
      nodes: nodes,
      done_ctor: done_ctor,
      role_ctors: role_ctors,
      msg_ctors: msg_ctors,
      choice_ctors: choice_ctors,
      rows: info.rows,
      roles: info.roles,
      msgs: info.msgs,
      choices: info.choices,
      start: image.start
    }

    used =
      Machine.remember(
        used,
        tops ++
          [invalid, done_ctor] ++
          Map.values(nodes) ++
          Map.values(role_ctors) ++
          Map.values(msg_ctors) ++
          Map.values(choice_ctors)
      )

    {names, used, ctor_seed}
  end

  defp claim_list(items, used) do
    Enum.reduce(items, {%{}, used}, fn item, {map, used} ->
      {ctor, used} = Machine.claim(item, used)
      {Map.put(map, item, ctor), used}
    end)
  end

  defp lower_first(raw) do
    {a, b} = String.split_at(raw, 1)
    String.downcase(a) <> b
  end

  defp outline(image, names, preamble) do
    %{
      name: image.name,
      type: names.type,
      state: names.state,
      ev: names.ev,
      err: names.err,
      step: names.step,
      done: names.done,
      new: names.new,
      pre: names.pre,
      start: dest_dot(names.start, names),
      done_dot: dest_dot(:done, names),
      states: state_list(names),
      roles: names.roles,
      msgs: names.msgs,
      choices: names.choices,
      pre_states: pre_states(names, preamble),
      arms: transitions(names)
    }
  end

  defp pre_states(_names, steps) when not is_list(steps), do: []

  defp pre_states(names, steps) do
    names.rows
    |> Enum.filter(fn {node, _} -> node.step in steps end)
    |> Enum.map(fn {node, _} -> state_dot({:state, node.id}, names) end)
  end

  defp transitions(names) do
    names.rows
    |> Enum.flat_map(fn {node, arms} ->
      Enum.map(arms, fn arm ->
        %{
          from: state_dot({:state, node.id}, names),
          event: event_expr(arm, names),
          dest: dest_dot(elem(arm, tuple_size(arm) - 1), names),
          raw: raw_event(arm)
        }
      end)
    end)
    |> Enum.uniq_by(fn arm -> {arm.from, arm.event} end)
  end

  defp raw_event({:msg, from, to, label, _}), do: {:msg, from, to, label}
  defp raw_event({:choose, role, label, _}), do: {:choose, role, label}

  defp source(image, _info, names, preamble) do
    states = state_list(names)
    arms = legal_arms(names)
    spec = step_spec(names, image)
    pre_src = pre_source(names, preamble)

    [
      "-- #{image.name} is one choreography. A message is its sender, its receiver, and its label.",
      "inductive #{names.err} where",
      "  | illegal",
      "  | badState",
      "  deriving Repr, BEq, DecidableEq",
      "",
      "inductive #{names.state} where",
      "  | #{names.invalid}",
      Enum.map_join(names.rows, "\n", fn {node, _} ->
        "  | #{Map.fetch!(names.nodes, node.id)}"
      end),
      "  | #{names.done_ctor}",
      "  deriving Repr, BEq, DecidableEq, Inhabited",
      "",
      role_inductive(names),
      msg_inductive(names),
      choice_inductive(names),
      ev_inductive(names),
      "def #{names.new} : #{names.state} := #{dest_dot(names.start, names)}",
      "",
      "def #{names.done} (s : #{names.state}) : Bool :=",
      "  s == #{dest_dot(:done, names)}",
      "",
      pre_src,
      "def #{names.step} (s : #{names.state}) (e : #{names.ev}) : Except #{names.err} #{names.state} :=",
      "  match s, e with",
      "  | #{state_dot(:invalid, names)}, _ => .error .badState",
      Enum.map_join(arms, "\n", fn {s, ev, dest} -> "  | #{s}, #{ev} => .ok #{dest}" end),
      "  | _, _ => .error .illegal",
      "",
      String.trim_trailing(Machine.bools(names.done_spec, done_eqs(names, states))),
      "",
      String.trim_trailing(spec)
    ]
    |> Enum.reject(&(&1 == ""))
    |> Enum.join("\n")
    |> Kernel.<>("\n")
  end

  defp role_inductive(%{roles: []}), do: ""

  defp role_inductive(names) do
    ctors =
      Enum.map_join(names.roles, "\n", fn role -> "  | #{Map.fetch!(names.role_ctors, role)}" end)

    """
    inductive #{names.role} where
    #{ctors}
      deriving Repr, BEq, DecidableEq, Inhabited
    """
    |> String.trim_trailing()
  end

  defp msg_inductive(%{msgs: []}), do: ""

  defp msg_inductive(names) do
    ctors =
      Enum.map_join(names.msgs, "\n", fn msg -> "  | #{Map.fetch!(names.msg_ctors, msg)}" end)

    """
    inductive #{names.msg} where
    #{ctors}
      deriving Repr, BEq, DecidableEq, Inhabited
    """
    |> String.trim_trailing()
  end

  defp choice_inductive(%{choices: []}), do: ""

  defp choice_inductive(names) do
    ctors =
      Enum.map_join(names.choices, "\n", fn c -> "  | #{Map.fetch!(names.choice_ctors, c)}" end)

    """
    inductive #{names.choice} where
    #{ctors}
      deriving Repr, BEq, DecidableEq, Inhabited
    """
    |> String.trim_trailing()
  end

  defp ev_inductive(names) do
    arms =
      cond do
        names.msgs != [] and names.choices != [] ->
          """
            | msg (fr to : #{names.role}) (lab : #{names.msg})
            | choose (role : #{names.role}) (lab : #{names.choice})
          """

        names.msgs != [] ->
          "  | msg (fr to : #{names.role}) (lab : #{names.msg})"

        names.choices != [] ->
          "  | choose (role : #{names.role}) (lab : #{names.choice})"

        true ->
          "  | idle"
      end

    """
    inductive #{names.ev} where
    #{String.trim_trailing(arms)}
      deriving Repr, BEq, DecidableEq, Inhabited
    """
    |> String.trim_trailing()
  end

  defp pre_source(_names, nil), do: ""

  defp pre_source(names, steps) do
    ids =
      names.rows
      |> Enum.filter(fn {node, _} -> node.step in steps end)
      |> Enum.map(fn {node, _} -> state_dot({:state, node.id}, names) end)

    body =
      case ids do
        [] ->
          "  false"

        _ ->
          arms = Enum.map_join(ids, "\n", fn id -> "  | #{id} => true" end)
          "  match s with\n#{arms}\n  | _ => false"
      end

    """
    def #{names.pre} (s : #{names.state}) : Bool :=
    #{body}
    """
    |> String.trim_trailing()
  end

  defp state_list(names) do
    [names.invalid] ++
      Enum.map(names.rows, fn {node, _} -> Map.fetch!(names.nodes, node.id) end) ++
      [names.done_ctor]
  end

  defp state_dot(:invalid, names), do: "." <> names.invalid
  defp state_dot({:state, id}, names), do: "." <> Map.fetch!(names.nodes, id)

  defp dest_dot(:done, names), do: "." <> names.done_ctor
  defp dest_dot({:state, id}, names), do: state_dot({:state, id}, names)

  defp legal_arms(names) do
    names.rows
    |> Enum.flat_map(fn {node, arms} ->
      Enum.map(arms, fn arm ->
        {state_dot({:state, node.id}, names), event_expr(arm, names),
         dest_dot(elem(arm, tuple_size(arm) - 1), names)}
      end)
    end)
    |> Enum.uniq_by(fn {s, e, _} -> {s, e} end)
  end

  defp step_spec(names, image) do
    evs = events(names)
    total = length(state_list(names)) * length(evs)

    if total <= Machine.cap() do
      Machine.matrix(names.step_spec, matrix_eqs(names), "#{names.step} of #{image.name}")
    else
      legal =
        Enum.map(legal_arms(names), fn {s, e, d} ->
          "#{names.step} #{s} #{e} = .ok #{d}"
        end)

      Machine.skipped(names.step_spec, legal, total, "#{names.step} of #{image.name}")
    end
  end

  defp event_expr({:msg, from, to, label, _}, names) do
    "(.msg #{q(names.role, names.role_ctors, from)} #{q(names.role, names.role_ctors, to)} #{q(names.msg, names.msg_ctors, label)})"
  end

  defp event_expr({:choose, role, label, _}, names) do
    "(.choose #{q(names.role, names.role_ctors, role)} #{q(names.choice, names.choice_ctors, label)})"
  end

  defp q(type, map, key), do: type <> "." <> Map.fetch!(map, key)

  defp events(names) do
    msgs =
      for from <- names.roles, to <- names.roles, label <- names.msgs do
        "(.msg #{q(names.role, names.role_ctors, from)} #{q(names.role, names.role_ctors, to)} #{q(names.msg, names.msg_ctors, label)})"
      end

    choices =
      for role <- names.roles, label <- names.choices do
        "(.choose #{q(names.role, names.role_ctors, role)} #{q(names.choice, names.choice_ctors, label)})"
      end

    idle = if(names.msgs == [] and names.choices == [], do: [".idle"], else: [])
    msgs ++ choices ++ idle
  end

  defp matrix_eqs(names) do
    states = Enum.map(state_list(names), &("." <> &1))
    legal = Map.new(legal_arms(names), fn {s, e, d} -> {{s, e}, d} end)
    invalid = state_dot(:invalid, names)

    for s <- states, e <- events(names) do
      rhs =
        cond do
          s == invalid -> ".error .badState"
          dest = Map.get(legal, {s, e}) -> ".ok #{dest}"
          true -> ".error .illegal"
        end

      "#{names.step} #{s} #{e} = #{rhs}"
    end
  end

  defp done_eqs(names, states) do
    Enum.map(states, fn s ->
      "#{names.done} .#{s} = #{s == names.done_ctor}"
    end)
  end

  defp family_source(cfam, monitor, ns, f) do
    pre = monitor.pre
    step = monitor.step
    done = monitor.done
    state = monitor.state
    ev = monitor.ev
    err = monitor.err
    start = monitor.start

    [
      "namespace #{ns}",
      "-- #{cfam.name} runs #{cfam.plan} once per key. The key set is unbounded, so #{cfam.name} has no decide theorem over keys.",
      """
      structure #{f["State"]} where
        shared : #{state}
        keys : List (String × #{state})
        deriving Repr, BEq, DecidableEq, Inhabited
      """,
      "def #{f["new"]} : #{f["State"]} := { shared := #{start}, keys := [] }",
      """
      def #{f["stepShared"]} (m : #{f["State"]}) (e : #{ev}) : Except #{err} #{f["State"]} :=
        if #{pre} m.shared then
          match #{step} m.shared e with
          | .ok s => .ok { m with shared := s }
          | .error err => .error err
        else
          .error .illegal
      """,
      """
      def #{f["step"]} (m : #{f["State"]}) (key : String) (e : #{ev}) : Except #{err} #{f["State"]} :=
        if #{pre} m.shared then
          .error .illegal
        else
          let cur := match m.keys.find? (fun p => p.1 == key) with
            | some p => p.2
            | none => m.shared
          match #{step} cur e with
          | .ok s =>
            let rec put : List (String × #{state}) → List (String × #{state})
              | [] => [(key, s)]
              | p :: ps => if p.1 == key then (key, s) :: ps else p :: put ps
            .ok { m with keys := put m.keys }
          | .error err => .error err
      """,
      """
      def #{f["done"]} (m : #{f["State"]}) (key : String) : Bool :=
        if #{pre} m.shared then
          false
        else
          let cur := match m.keys.find? (fun p => p.1 == key) with
            | some p => p.2
            | none => m.shared
          #{done} cur
      """,
      """
      def #{f["sharedDone"]} (m : #{f["State"]}) : Bool :=
        not (#{pre} m.shared)
      """,
      "theorem #{f["newShared"]} : #{f["new"]}.shared = #{start} := by rfl",
      "end #{ns}"
    ]
    |> Enum.map(&String.trim_trailing/1)
    |> Enum.reject(&(&1 == ""))
    |> Enum.join("\n\n")
    |> Kernel.<>("\n")
  end
end
