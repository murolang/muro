defmodule Muro.Emit.Go.Choreo do
  @moduledoc false

  alias Muro.Emit.Go.Match
  alias Muro.Emit.Name

  @doc false
  def compile(%{name: name, tree: tree}, match, decls, reprs) do
    acc = %{next: 0, nodes: %{}, counts: %{}, match: match, decls: decls, reprs: reprs}

    case walk(tree, acc) do
      {:error, msg} ->
        {:error, msg}

      {start, acc} ->
        nodes = ordered(acc)
        # invalid, one constant per interaction, and done.
        # uint8 holds iota 0 through 255.
        count = length(nodes) + 2

        if count > 256 do
          {:error, "go: unsupported choreography (#{count})"}
        else
          {:ok,
           %{
             name: name,
             start: start,
             nodes: nodes
           }, acc.match}
        end
    end
  end

  @doc false
  def package_names(image, base, pre?, used)
      when is_binary(base) and is_boolean(pre?) and is_struct(used, MapSet) do
    {type, used} = Name.claim(base, used)
    {state, used} = Name.claim(type <> "State", used)
    {new, used} = Name.claim("New" <> type, used)
    {invalid, used} = Name.claim(state <> "Invalid", used)

    {pairs, used} =
      Enum.map_reduce(image.nodes, used, fn node, used ->
        {const, used} = Name.claim(state <> node.label, used)
        {{node.id, const}, used}
      end)

    {done, used} = Name.claim(state <> "Done", used)
    prefix = "muro" <> type
    {done_fn, used} = Name.claim(prefix <> "Done", used)
    {expected_fn, used} = Name.claim(prefix <> "Expected", used)
    {step_fn, used} = Name.claim(prefix <> "Step", used)
    {choose_fn, used} = Name.claim(prefix <> "Choose", used)

    {pre_fn, used} =
      if pre?, do: Name.claim(prefix <> "Pre", used), else: {nil, used}

    {%{
       type: type,
       state: state,
       new: new,
       invalid: invalid,
       labels: Map.new(pairs),
       done: done,
       done_fn: done_fn,
       expected_fn: expected_fn,
       step_fn: step_fn,
       choose_fn: choose_fn,
       pre_fn: pre_fn
     }, used}
  end

  @doc false
  def family_names(_cfam, base, used) when is_binary(base) and is_struct(used, MapSet) do
    {type, used} = Name.claim(base, used)
    {new, used} = Name.claim("New" <> type, used)
    {%{type: type, new: new}, used}
  end

  @doc false
  def render_monitor(image, claimed, preamble) when is_map(claimed) do
    nodes = image.nodes
    go_name = claimed.type
    state = claimed.state
    done = claimed.done
    invalid = claimed.invalid
    new = claimed.new
    done_fn = claimed.done_fn
    expected_fn = claimed.expected_fn
    step_fn = claimed.step_fn
    choose_fn = claimed.choose_fn
    start = start_name(image.start, claimed)

    src = """
    // #{go_name} follows choreography #{image.name} in the order it is written.
    // The zero value is not started. #{go_name} is not safe for concurrent use.
    type #{go_name} struct {
    \tstate #{state}
    \tready bool
    }

    // #{state} is the next interaction.
    type #{state} uint8

    const (
    \t// #{invalid} is the zero #{go_name}.
    \t#{invalid} #{state} = iota
    #{const_lines(nodes, claimed)}#{done_line(done)})

    // String returns the state name.
    func (s #{state}) String() string {
    \tswitch s {
    \tcase #{invalid}:
    \t\treturn "invalid"
    #{string_lines(nodes, claimed)}\tcase #{done}:
    \t\treturn "done"
    \tdefault:
    \t\treturn "state"
    \t}
    }

    // #{new} starts at the first interaction.
    func #{new}() #{go_name} {
    \treturn #{go_name}{state: #{start}, ready: true}
    }

    // State returns the resting position. The zero value is invalid.
    func (m *#{go_name}) State() #{state} {
    \tif m == nil || !m.ready {
    \t\treturn #{invalid}
    \t}
    \treturn m.state
    }

    // Done reports whether the choreography has reached end.
    func (m *#{go_name}) Done() bool {
    \treturn m != nil && m.ready && #{done_fn}(m.state)
    }

    // Expected is the next message or choice, or "done", or "start".
    func (m *#{go_name}) Expected() string {
    \tif m == nil || !m.ready {
    \t\treturn "start"
    \t}
    \treturn #{expected_fn}(m.state)
    }

    // Step takes the next message. The value is Unit for a message with no payload.
    // A refused step leaves the value unchanged.
    func (m *#{go_name}) Step(from, to, label string, v Value) error {
    \tev := "message " + from + " " + to + " " + label + " " + v.String()
    \tif m == nil || !m.ready {
    \t\treturn muroIllegal("#{go_name}", "invalid", "start", ev)
    \t}
    \tnext, err := #{step_fn}(m.state, from, to, label, v)
    \tif err != nil {
    \t\treturn err
    \t}
    \tm.state = next
    \treturn nil
    }

    // Choose takes the next choice.
    func (m *#{go_name}) Choose(role, label string) error {
    \tev := "choose " + role + " " + label
    \tif m == nil || !m.ready {
    \t\treturn muroIllegal("#{go_name}", "invalid", "start", ev)
    \t}
    \tnext, err := #{choose_fn}(m.state, role, label)
    \tif err != nil {
    \t\treturn err
    \t}
    \tm.state = next
    \treturn nil
    }

    func #{done_fn}(state #{state}) bool {
    \treturn state == #{done}
    }

    func #{expected_fn}(state #{state}) string {
    \tswitch state {
    #{expect_lines(nodes, claimed)}\tdefault:
    \t\treturn "done"
    \t}
    }

    func #{step_fn}(state #{state}, from, to, label string, v Value) (#{state}, error) {
    \tev := "message " + from + " " + to + " " + label + " " + v.String()
    \tswitch state {
    #{step_lines(nodes, claimed)}\tdefault:
    \t\treturn state, muroIllegal("#{go_name}", state.String(), "done", ev)
    \t}
    }

    func #{choose_fn}(state #{state}, role, label string) (#{state}, error) {
    \tev := "choose " + role + " " + label
    \tswitch state {
    #{choose_lines(nodes, claimed)}\tdefault:
    \t\treturn state, muroIllegal("#{go_name}", state.String(), #{expected_fn}(state), ev)
    \t}
    }

    #{preamble_fn(preamble, nodes, claimed)}
    """

    {src, MapSet.new()}
  end

  @doc false
  def render_family(cfam, claimed, monitor) when is_map(claimed) and is_map(monitor) do
    go_name = claimed.type
    new = claimed.new
    state = monitor.state
    start = start_name(cfam.start, monitor)
    done_fn = monitor.done_fn
    expected_fn = monitor.expected_fn
    step_fn = monitor.step_fn
    choose_fn = monitor.choose_fn
    pre_fn = monitor.pre_fn

    src = """
    // #{go_name} runs choreography #{cfam.plan} once per key.
    // StepShared and ChooseShared take the shared preamble, once, before any key.
    // The zero value is not a dispatcher. #{go_name} is not safe for concurrent use.
    type #{go_name} struct {
    \tready  bool
    \tshared #{state}
    \tkeys   map[string]#{state}
    }

    // #{new} starts every key at the shared preamble.
    func #{new}() *#{go_name} {
    \treturn &#{go_name}{ready: true, shared: #{start}, keys: map[string]#{state}{}}
    }

    // StepShared takes one shared message.
    func (m *#{go_name}) StepShared(from, to, label string, v Value) error {
    \tev := "message " + from + " " + to + " " + label + " " + v.String()
    \tif m == nil || !m.ready {
    \t\treturn muroIllegal("#{go_name}", "invalid", "start", ev)
    \t}
    \tif !#{pre_fn}(m.shared) {
    \t\treturn muroIllegal("#{go_name}", m.shared.String(), "done", ev)
    \t}
    \tnext, err := #{step_fn}(m.shared, from, to, label, v)
    \tif err != nil {
    \t\treturn err
    \t}
    \tm.shared = next
    \treturn nil
    }

    // ChooseShared takes one shared choice.
    func (m *#{go_name}) ChooseShared(role, label string) error {
    \tev := "choose " + role + " " + label
    \tif m == nil || !m.ready {
    \t\treturn muroIllegal("#{go_name}", "invalid", "start", ev)
    \t}
    \tif !#{pre_fn}(m.shared) {
    \t\treturn muroIllegal("#{go_name}", m.shared.String(), "done", ev)
    \t}
    \tnext, err := #{choose_fn}(m.shared, role, label)
    \tif err != nil {
    \t\treturn err
    \t}
    \tm.shared = next
    \treturn nil
    }

    // Step takes one message for a key, after the preamble.
    func (m *#{go_name}) Step(key, from, to, label string, v Value) error {
    \tev := "key=" + key + " message " + from + " " + to + " " + label + " " + v.String()
    \tif m == nil || !m.ready {
    \t\treturn muroIllegal("#{go_name}", "invalid", "start", ev)
    \t}
    \tif #{pre_fn}(m.shared) {
    \t\treturn muroIllegal("#{go_name}", m.shared.String(), "shared "+#{expected_fn}(m.shared), ev)
    \t}
    \tcur := m.shared
    \tif got, ok := m.keys[key]; ok {
    \t\tcur = got
    \t}
    \tnext, err := #{step_fn}(cur, from, to, label, v)
    \tif err != nil {
    \t\treturn err
    \t}
    \tm.keys[key] = next
    \treturn nil
    }

    // Choose takes one choice for a key, after the preamble.
    func (m *#{go_name}) Choose(key, role, label string) error {
    \tev := "key=" + key + " choose " + role + " " + label
    \tif m == nil || !m.ready {
    \t\treturn muroIllegal("#{go_name}", "invalid", "start", ev)
    \t}
    \tif #{pre_fn}(m.shared) {
    \t\treturn muroIllegal("#{go_name}", m.shared.String(), "shared "+#{expected_fn}(m.shared), ev)
    \t}
    \tcur := m.shared
    \tif got, ok := m.keys[key]; ok {
    \t\tcur = got
    \t}
    \tnext, err := #{choose_fn}(cur, role, label)
    \tif err != nil {
    \t\treturn err
    \t}
    \tm.keys[key] = next
    \treturn nil
    }

    // Done reports whether this key has reached end. A key still in the
    // preamble is not done.
    func (m *#{go_name}) Done(key string) bool {
    \tif m == nil || !m.ready || #{pre_fn}(m.shared) {
    \t\treturn false
    \t}
    \tcur := m.shared
    \tif got, ok := m.keys[key]; ok {
    \t\tcur = got
    \t}
    \treturn #{done_fn}(cur)
    }

    // SharedDone reports whether the shared preamble has finished.
    func (m *#{go_name}) SharedDone() bool {
    \treturn m != nil && m.ready && !#{pre_fn}(m.shared)
    }

    // Keys returns the keys that have stepped, in lexicographic order.
    func (m *#{go_name}) Keys() []string {
    \tif m == nil || !m.ready {
    \t\treturn nil
    \t}
    \tout := make([]string, 0, len(m.keys))
    \tfor key := range m.keys {
    \t\tout = append(out, key)
    \t}
    \tsort.Strings(out)
    \treturn out
    }

    """

    {src, MapSet.new([:sort])}
  end

  defp walk({:end, _step}, acc), do: {:done, acc}

  defp walk({:msg, step, from, to, label, ty, cont}, acc) do
    case Match.ensure(ty, acc.decls, acc.reprs, acc.match) do
      {:error, msg} ->
        {:error, msg}

      {:ok, fname, match} ->
        {id, lab, acc} = alloc(:msg, %{acc | match: match})
        {dest, acc} = walk(cont, acc)

        case dest do
          {:error, _} = err ->
            err

          _ ->
            node = %{
              id: id,
              label: lab,
              kind: :msg,
              step: step,
              from: atom_s(from),
              to: atom_s(to),
              label_s: atom_s(label),
              match: fname,
              dest: dest,
              role: nil,
              arms: []
            }

            {{:state, id}, put_in(acc.nodes[id], node)}
        end
    end
  end

  defp walk({:pick, step, role, arms}, acc) do
    {id, lab, acc} = alloc(:pick, acc)

    {compiled, acc} =
      Enum.reduce(arms, {[], acc}, fn {label, cont}, {got, acc} ->
        case walk(cont, acc) do
          {:error, msg} -> {[{:error, msg}], acc}
          {dest, acc} -> {got ++ [{atom_s(label), dest}], acc}
        end
      end)

    case Enum.find(compiled, &match?({:error, _}, &1)) do
      {:error, msg} ->
        {:error, msg}

      nil ->
        node = %{
          id: id,
          label: lab,
          kind: :pick,
          step: step,
          from: nil,
          to: nil,
          label_s: nil,
          match: nil,
          dest: nil,
          role: atom_s(role),
          arms: compiled
        }

        {{:state, id}, put_in(acc.nodes[id], node)}
    end
  end

  defp walk(_other, _acc), do: {:error, "go: unsupported protocol"}

  defp alloc(kind, acc) do
    id = acc.next
    n = Map.get(acc.counts, kind, 0) + 1
    label = if(kind == :msg, do: "Msg", else: "Pick") <> Integer.to_string(n)
    {id, label, %{acc | next: id + 1, counts: Map.put(acc.counts, kind, n)}}
  end

  defp ordered(acc) do
    acc.nodes |> Map.values() |> Enum.sort_by(& &1.id)
  end

  defp atom_s(atom) when is_atom(atom), do: Atom.to_string(atom)
  defp atom_s(other), do: to_string(other)

  defp const_lines(nodes, claimed) do
    Enum.map_join(nodes, "", fn node ->
      name = Map.fetch!(claimed.labels, node.id)
      "\t// #{name} is #{one_line(node.step)}.\n\t#{name}\n"
    end)
  end

  defp done_line(done), do: "\t// #{done} is the end of the choreography.\n\t#{done}\n"

  defp string_lines(nodes, claimed) do
    Enum.map_join(nodes, "", fn node ->
      "\tcase #{Map.fetch!(claimed.labels, node.id)}:\n\t\treturn #{Match.gq(Macro.underscore(node.label))}\n"
    end)
  end

  defp expect_lines(nodes, claimed) do
    Enum.map_join(nodes, "", fn node ->
      "\tcase #{Map.fetch!(claimed.labels, node.id)}:\n\t\treturn #{Match.gq(expect(node))}\n"
    end)
  end

  defp step_lines(nodes, claimed) do
    go = claimed.type
    expected_fn = claimed.expected_fn

    Enum.map_join(nodes, "", fn
      %{kind: :msg} = node ->
        dest = dest_name(node.dest, claimed)
        name = Map.fetch!(claimed.labels, node.id)

        """
        \tcase #{name}:
        \t\tif from != #{Match.gq(node.from)} || to != #{Match.gq(node.to)} || label != #{Match.gq(node.label_s)} || !#{node.match}(v, map[string]Value{}) {
        \t\t\treturn state, muroIllegal("#{go}", state.String(), #{expected_fn}(state), ev)
        \t\t}
        \t\treturn #{dest}, nil
        """

      node ->
        name = Map.fetch!(claimed.labels, node.id)

        """
        \tcase #{name}:
        \t\treturn state, muroIllegal("#{go}", state.String(), #{expected_fn}(state), ev)
        """
    end)
  end

  defp choose_lines(nodes, claimed) do
    go = claimed.type

    Enum.map_join(nodes, "", fn
      %{kind: :pick} = node ->
        name = Map.fetch!(claimed.labels, node.id)

        arms =
          Enum.map_join(node.arms, "", fn {label, dest} ->
            """
            \t\tcase #{Match.gq(label)}:
            \t\t\treturn #{dest_name(dest, claimed)}, nil
            """
          end)

        """
        \tcase #{name}:
        \t\tif role != #{Match.gq(node.role)} {
        \t\t\treturn state, muroIllegal("#{go}", state.String(), #{Match.gq(expect(node))}, ev)
        \t\t}
        \t\tswitch label {
        #{arms}\t\tdefault:
        \t\t\treturn state, muroIllegal("#{go}", state.String(), #{Match.gq(expect(node))}, ev)
        \t\t}
        """

      node ->
        name = Map.fetch!(claimed.labels, node.id)

        """
        \tcase #{name}:
        \t\treturn state, muroIllegal("#{go}", state.String(), #{Match.gq(expect(node))}, ev)
        """
    end)
  end

  defp preamble_fn(nil, _nodes, _claimed), do: ""

  defp preamble_fn(steps, nodes, claimed) do
    state = claimed.state
    pre_fn = claimed.pre_fn

    ids =
      nodes
      |> Enum.filter(&(&1.step in steps))
      |> Enum.map(&Map.fetch!(claimed.labels, &1.id))

    body =
      case ids do
        [] ->
          "\treturn false"

        _ ->
          """
          \tswitch state {
          \tcase #{Enum.join(ids, ", ")}:
          \t\treturn true
          \tdefault:
          \t\treturn false
          \t}
          """
      end

    """
    func #{pre_fn}(state #{state}) bool {
    #{body}
    }
    """
  end

  defp expect(%{kind: :msg, from: a, to: b, label_s: l}) do
    "message #{a} #{b} #{l}"
  end

  defp expect(%{kind: :pick, role: role, arms: arms}) do
    "choose #{role} " <> Enum.map_join(arms, "|", &elem(&1, 0))
  end

  defp dest_name(:done, claimed), do: claimed.done
  defp dest_name({:state, id}, claimed), do: Map.fetch!(claimed.labels, id)

  defp start_name(:done, claimed), do: claimed.done
  defp start_name({:state, id}, claimed), do: Map.fetch!(claimed.labels, id)

  defp one_line(step) do
    step |> String.replace("\n", " ") |> String.replace("*/", "")
  end
end
