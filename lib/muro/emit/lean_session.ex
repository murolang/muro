defmodule Muro.Emit.Lean.Session do
  @moduledoc false

  alias Muro.Emit.Lean.{Machine, Name}

  @send [:send, :dsend, :esend]
  @choose [:choose, :branch]
  @bits [:isend, :irecv]

  @doc false
  def render(image, used, ctor_seed)
      when is_map(image) and is_struct(used, MapSet) and is_struct(ctor_seed, MapSet) do
    case table(image) do
      {:error, _} = err ->
        err

      {:ok, info} ->
        {names, used, ctor_seed} = claim(image, info, used, ctor_seed)
        {:ok, source(image, info, names), outline(image, names), used, ctor_seed}
    end
  end

  defp table(image) do
    Enum.reduce_while(image.states, {:ok, []}, fn st, {:ok, acc} ->
      case actions(st, image.down) do
        {:error, msg} -> {:halt, {:error, msg}}
        :error -> {:halt, {:error, "lean: unsupported session #{image.name}"}}
        {:ok, acts} -> {:cont, {:ok, acc ++ [{st, acts}]}}
      end
    end)
    |> case do
      {:error, _} = err ->
        err

      {:ok, rows} ->
        start = start_key(image.start)

        if start == :error or missing_start?(start, image.states) do
          {:error, "lean: unsupported session #{image.name}"}
        else
          stop? = Enum.any?(rows, fn {st, _} -> match?(%{fail: %{to: :stop}}, st) end)
          labels = alphabet(rows, image.down)
          {:ok, %{rows: rows, start: start, stop?: stop?, labels: labels}}
        end
    end
  end

  defp missing_start?({:state, id}, states), do: not Enum.any?(states, &(&1.id == id))
  defp missing_start?(_start, _states), do: false

  defp start_key({:state, id}), do: {:state, id}
  defp start_key(:done), do: :done
  defp start_key(:stuck), do: :stuck
  defp start_key(_), do: :error

  defp actions(st, marked?) do
    case protocol(st) do
      :error -> :error
      {:error, _} = err -> err
      {:ok, acts} -> {:ok, maybe_down(acts, st, marked?)}
    end
  end

  defp maybe_down(acts, %{fail: %{to: to}}, true) when to in [:done, :stop],
    do: acts ++ [{:down, to}]

  defp maybe_down(acts, _st, _marked?), do: acts

  defp protocol(%{kind: kind, left: left, right: right}) when kind in @choose or kind in @bits do
    key0 = if(kind in @choose, do: :pick0, else: :bit0)
    key1 = if(kind in @choose, do: :pick1, else: :bit1)

    case {simple(left), simple(right)} do
      {{:ok, l}, {:ok, r}} -> {:ok, [{key0, l}, {key1, r}]}
      _ -> :error
    end
  end

  # The shared session compiler may keep a case on a run (`:scrut :run`)
  # so a Go stepper can apply that run to the received binder. The Lean
  # step has no payload argument, so those arm constructors would be
  # emitted as if they were the action. Refuse the book by name.
  defp protocol(%{dest: {:case, {:run, _, _}, _, _}}), do: {:error, "lean: run case"}
  defp protocol(%{dest: {:case, {:run, _, _, _}, _, _}}), do: {:error, "lean: run case"}

  defp protocol(%{dest: {:case, _, arms, jumps}}) when jumps in [nil, []] and is_list(arms) do
    Enum.reduce_while(arms, [], fn
      {tag, dest}, acc when is_binary(tag) or is_atom(tag) ->
        case simple(dest) do
          {:ok, d} -> {:cont, acc ++ [{{:tag, to_string(tag)}, d}]}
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

  defp protocol(%{kind: kind, dest: dest}) do
    case simple(dest) do
      {:ok, d} ->
        dir = if(kind in @send, do: :send, else: :recv)
        {:ok, [{dir, d}]}

      :error ->
        :error
    end
  end

  defp simple({:at, id}), do: {:ok, {:state, id}}
  defp simple({:at, id, jumps}) when jumps in [nil, []], do: {:ok, {:state, id}}
  defp simple(:done), do: {:ok, :done}
  defp simple({:done, jumps}) when jumps in [nil, []], do: {:ok, :done}
  defp simple(:stuck), do: {:ok, :stuck}
  defp simple({:stuck, jumps}) when jumps in [nil, []], do: {:ok, :stuck}
  defp simple(_), do: :error

  defp alphabet(rows, down?) do
    keys =
      Enum.flat_map(rows, fn {_st, acts} ->
        # A failure arm is recorded separately so a state with no `down`
        # does not pull the label in twice. `acts` already includes it
        # only where the state has a failure arm. The alphabet still
        # carries `down` once when the book is marked.
        Enum.map(acts, &elem(&1, 0))
      end)

    fixed =
      [:send, :recv, :pick0, :pick1, :bit0, :bit1]
      |> Enum.filter(&(&1 in keys))

    fixed = if(down?, do: fixed ++ [:down], else: fixed)

    tags =
      keys
      |> Enum.filter(&match?({:tag, _}, &1))
      |> Enum.map(&elem(&1, 1))
      |> Enum.uniq()
      |> Enum.map(&{:tag, &1})

    labels = fixed ++ tags
    if(labels == [], do: [:idle], else: labels)
  end

  defp claim(image, info, used, ctor_seed) do
    {type_raw, used} = Name.claim(Name.camel(image.name), used)
    type = Name.ident(type_raw)
    lower = lower_first(type_raw)
    {state, used} = Machine.claim(type_raw <> "State", used)
    {label, used} = Machine.claim(type_raw <> "Label", used)
    {err, used} = Machine.claim(type_raw <> "Err", used)
    {new, used} = Machine.claim(lower <> "New", used)
    {done, used} = Machine.claim(lower <> "Done", used)
    {step, used} = Machine.claim(lower <> "Step", used)
    {done_spec, used} = Machine.claim(done <> "Exact", used)
    {step_spec, used} = Machine.claim(step <> "Spec", used)

    tops = [type_raw, state, label, err, new, done, step, done_spec, step_spec]
    ctor_seed = Machine.remember(ctor_seed, tops)

    ctor_used = Machine.ctor_set(ctor_seed)
    {invalid, ctor_used} = Machine.claim("invalid", ctor_used)

    {state_ctors, ctor_used} =
      Enum.reduce(info.rows, {%{}, ctor_used}, fn {st, _}, {map, ctor_used} ->
        {ctor, ctor_used} = Machine.claim(st.label, ctor_used)
        {Map.put(map, st.id, ctor), ctor_used}
      end)

    {done_ctor, ctor_used} = Machine.claim("done", ctor_used)
    {stuck, ctor_used} = Machine.claim("stuck", ctor_used)

    {stop, _ctor_used} =
      if info.stop?, do: Machine.claim("stop", ctor_used), else: {nil, ctor_used}

    {label_ctors, _} =
      Enum.reduce(info.labels, {%{}, Machine.ctor_set(ctor_seed)}, fn key, {map, tused} ->
        {ctor, tused} = Machine.claim(label_base(key), tused)
        {Map.put(map, key, ctor), tused}
      end)

    names = %{
      type: type,
      state: state,
      label: label,
      err: err,
      new: new,
      done: done,
      step: step,
      done_spec: done_spec,
      step_spec: step_spec,
      invalid: invalid,
      state_ctors: state_ctors,
      done_ctor: done_ctor,
      stuck: stuck,
      stop: stop,
      label_ctors: label_ctors,
      rows: info.rows,
      start: info.start,
      labels: info.labels
    }

    used =
      Machine.remember(
        used,
        tops ++
          [invalid, done_ctor, stuck, stop] ++
          Map.values(state_ctors) ++ Map.values(label_ctors)
      )

    {names, used, ctor_seed}
  end

  defp label_base(:send), do: "send"
  defp label_base(:recv), do: "recv"
  defp label_base(:pick0), do: "pick0"
  defp label_base(:pick1), do: "pick1"
  defp label_base(:bit0), do: "bit0"
  defp label_base(:bit1), do: "bit1"
  defp label_base(:down), do: "down"
  defp label_base(:idle), do: "idle"
  defp label_base({:tag, tag}), do: tag

  defp lower_first(raw) do
    {a, b} = String.split_at(raw, 1)
    String.downcase(a) <> b
  end

  defp outline(image, names) do
    %{
      name: image.name,
      type: names.type,
      state: names.state,
      label: names.label,
      err: names.err,
      step: names.step,
      done: names.done,
      new: names.new,
      start: state_dot(names.start, names),
      done_dot: state_dot(:done, names),
      states: state_list(names),
      labels: Enum.map(names.labels, &Map.fetch!(names.label_ctors, &1)),
      arms:
        Enum.map(legal_arms(names), fn {from, label, dest} ->
          %{from: from, label: label, dest: dest}
        end)
    }
  end

  defp source(image, _info, names) do
    labels = Enum.map(names.labels, &Map.fetch!(names.label_ctors, &1))
    arms = legal_arms(names)
    spec = step_spec(names, image)
    done_eqs = done_eqs(names)

    [
      "-- #{image.name} is one session. The step is the label: a payload value is not an argument.",
      "inductive #{names.err} where",
      "  | illegal",
      "  | badState",
      "  deriving Repr, BEq, DecidableEq",
      "",
      "inductive #{names.state} where",
      "  | #{names.invalid}",
      Enum.map_join(names.rows, "\n", fn {st, _} ->
        "  | #{Map.fetch!(names.state_ctors, st.id)}"
      end),
      "  | #{names.done_ctor}",
      "  | #{names.stuck}",
      if(names.stop, do: "  | #{names.stop}", else: ""),
      "  deriving Repr, BEq, DecidableEq, Inhabited",
      "",
      "inductive #{names.label} where",
      Enum.map_join(labels, "\n", fn ctor -> "  | #{ctor}" end),
      "  deriving Repr, BEq, DecidableEq, Inhabited",
      "",
      "def #{names.new} : #{names.state} := #{state_dot(names.start, names)}",
      "",
      "def #{names.done} (s : #{names.state}) : Bool :=",
      "  s == #{state_dot(:done, names)}",
      "",
      "def #{names.step} (s : #{names.state}) (l : #{names.label}) : Except #{names.err} #{names.state} :=",
      "  match s, l with",
      "  | #{state_dot(:invalid, names)}, _ => .error .badState",
      Enum.map_join(arms, "\n", fn {s, l, dest} ->
        "  | #{s}, #{l} => .ok #{dest}"
      end),
      "  | _, _ => .error .illegal",
      "",
      String.trim_trailing(Machine.bools(names.done_spec, done_eqs)),
      "",
      String.trim_trailing(spec)
    ]
    |> Enum.reject(&(&1 == ""))
    |> Enum.join("\n")
    |> Kernel.<>("\n")
  end

  defp state_list(names) do
    [names.invalid] ++
      Enum.map(names.rows, fn {st, _} -> Map.fetch!(names.state_ctors, st.id) end) ++
      [names.done_ctor, names.stuck] ++
      if(names.stop, do: [names.stop], else: [])
  end

  defp state_dot(:invalid, names), do: "." <> names.invalid
  defp state_dot(:done, names), do: "." <> names.done_ctor
  defp state_dot(:stuck, names), do: "." <> names.stuck
  defp state_dot(:stop, names), do: "." <> names.stop
  defp state_dot({:state, id}, names), do: "." <> Map.fetch!(names.state_ctors, id)

  defp label_dot(key, names), do: "." <> Map.fetch!(names.label_ctors, key)

  defp legal_arms(names) do
    names.rows
    |> Enum.flat_map(fn {st, acts} ->
      Enum.map(acts, fn {key, dest} ->
        {state_dot({:state, st.id}, names), label_dot(key, names), state_dot(dest, names)}
      end)
    end)
    |> Enum.uniq_by(fn {s, l, _} -> {s, l} end)
  end

  defp step_spec(names, image) do
    states = state_list(names)
    labels = Enum.map(label_ctors(names), &("." <> &1))
    total = length(states) * length(labels)

    if total <= Machine.cap() do
      Machine.matrix(names.step_spec, matrix_eqs(names), "#{names.step} of #{image.name}")
    else
      legal =
        Enum.map(legal_arms(names), fn {s, l, d} ->
          "#{names.step} #{s} #{l} = .ok #{d}"
        end)

      Machine.skipped(names.step_spec, legal, total, "#{names.step} of #{image.name}")
    end
  end

  defp legal_map(names) do
    Enum.reduce(legal_arms(names), %{}, fn {s, l, d}, acc ->
      Map.put_new(acc, {s, l}, d)
    end)
  end

  defp label_ctors(names), do: Enum.map(names.labels, &Map.fetch!(names.label_ctors, &1))

  defp matrix_eqs(names) do
    states = Enum.map(state_list(names), &("." <> &1))
    labels = Enum.map(label_ctors(names), &("." <> &1))
    legal = legal_map(names)
    invalid = state_dot(:invalid, names)

    for s <- states, l <- labels do
      rhs =
        cond do
          s == invalid -> ".error .badState"
          dest = Map.get(legal, {s, l}) -> ".ok #{dest}"
          true -> ".error .illegal"
        end

      "#{names.step} #{s} #{l} = #{rhs}"
    end
  end

  defp done_eqs(names) do
    done = state_dot(:done, names)

    Enum.map(state_list(names), fn s ->
      dotted = "." <> s
      "#{names.done} #{dotted} = #{dotted == done}"
    end)
  end
end
