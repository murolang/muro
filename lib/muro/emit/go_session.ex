defmodule Muro.Emit.Go.Session do
  @moduledoc false

  alias Muro.Emit.Go.Match
  alias Muro.Emit.Name
  alias Muro.IR.Session, as: IRSession

  @doc false
  # Self jumps, keyed by step, are tried first, so a session this backend
  # already accepted keeps its states. A jump to another session or a dual
  # is lowered again from the template table, keyed by node. A case on one
  # run is lowered again with that scrutinee kept. A payload refusal is not
  # retried, and neither is a run of several fields.
  def compile(sess, entry, ctx, world \\ nil, opts \\ []) do
    lowered = resolve(sess, entry, ctx, world, opts)

    case lowered.start_error do
      msg when is_binary(msg) ->
        {:error, msg}

      nil ->
        m = lowered.machine

        acc = %{
          states: Map.new(m.states, &{&1.id, go_state(&1, m.notes, lowered.user)}),
          error: last_error(lowered.errors),
          decls: ctx.decls,
          reprs: ctx.reprs,
          match: lowered.user,
          fails: if(ctx.marked, do: ctx.fails, else: %{})
        }

        acc = attach_fails(acc)
        states = ordered(acc)
        start = normalize(m.start)
        # invalid, one constant per action, done, stuck, and stop when a
        # failure arm leaves. uint8 holds iota 0 through 255.
        count = state_count(states, start)

        cond do
          acc.error != nil ->
            {:error, acc.error}

          count > 256 ->
            {:error, "go: unsupported session (#{count})"}

          true ->
            with {:ok, _} <- IRSession.checked(m) do
              {:ok,
               %{
                 name: sess.name,
                 params: Enum.map(entry.params, &Match.source_name/1),
                 start: start,
                 states: states,
                 match: acc.match,
                 down: ctx.marked
               }}
            end
        end
    end
  end

  defp resolve(sess, entry, ctx, world, opts) do
    first = lower(sess, entry, ctx, world, :self, :step, :raw)
    widen(first, sess, entry, ctx, world, :raw, :self, opts)
  end

  defp widen(lowered, sess, entry, ctx, world, scrut, jumps, opts) do
    reasons = reason_set(lowered)

    cond do
      MapSet.member?(reasons, :payload) ->
        lowered

      jump_reason?(reasons) and jumps == :self and match?(%{templates: _, duals: _}, world) ->
        next = lower(sess, entry, ctx, world, :templates, :node, scrut)
        widen(next, sess, entry, ctx, world, scrut, :templates, opts)

      MapSet.member?(reasons, :run_case) and scrut == :raw and
          Keyword.get(opts, :run_case, true) ->
        key = if jumps == :templates, do: :node, else: :step
        next = lower(sess, entry, ctx, world, jumps, key, :run)
        widen(next, sess, entry, ctx, world, :run, jumps, opts)

      true ->
        lowered
    end
  end

  defp jump_reason?(reasons) do
    MapSet.member?(reasons, :unsupported_protocol) or MapSet.member?(reasons, :dual_jump)
  end

  defp reason_set(lowered) do
    lowered.errors |> Enum.map(&elem(&1, 0)) |> MapSet.new()
  end

  defp lower(sess, entry, ctx, world, jumps, key, scrut) do
    {templates, duals} =
      case world do
        %{templates: templates, duals: duals} -> {templates, duals}
        _ -> {%{}, %{}}
      end

    IRSession.lower_machine(%{name: sess.name, params: entry.params, proto: entry.proto},
      prefix: "go",
      key: key,
      jumps: jumps,
      scrut: scrut,
      propagate: true,
      templates: templates,
      duals: duals,
      user: ctx.match,
      on_payload: fn ty, match ->
        case Match.ensure(ty, ctx.decls, ctx.reprs, match) do
          {:ok, fname, match} -> {:ok, {fname, match}, match}
          {:error, _} = err -> err
        end
      end
    )
  end

  defp last_error([]), do: nil
  defp last_error(errors), do: errors |> List.last() |> elem(1)

  # A jump carries the target's parameter names and the indices it binds
  # them to. A self jump's names are the session's, so the emitted env is
  # unchanged for a session that did not need the template table.
  defp go_state(st, notes, match) do
    note =
      case st.kind do
        k when k in [:isend, :irecv] -> {"muroBits", match}
        k when k in [:choose, :branch] -> {"muroPicks", match}
        _ -> Map.fetch!(notes, st.id)
      end

    st
    |> Map.delete(:dir)
    |> Map.merge(%{
      dest: go_dest(st.dest),
      left: go_dest(st.left),
      right: go_dest(st.right),
      match: note,
      fail: nil
    })
  end

  defp go_dest(nil), do: nil
  defp go_dest({:at, id, jumps}), do: {:at, id, go_jumps(jumps)}
  defp go_dest({tag, jumps}) when tag in [:done, :stuck], do: {tag, go_jumps(jumps)}

  defp go_dest({:case, scrut, arms, jumps}),
    do: {:case, scrut, Enum.map(arms, fn {tag, d} -> {tag, go_dest(d)} end), go_jumps(jumps)}

  defp go_dest(other), do: other

  defp go_jumps(jumps) do
    Enum.map(jumps, fn {params, args} ->
      {Enum.map(params, &to_string/1), args}
    end)
  end

  @doc false
  def package_names(image, base, used) when is_binary(base) and is_struct(used, MapSet) do
    {type, used} = Name.claim(base, used)
    {state, used} = Name.claim(type <> "State", used)
    {new, used} = Name.claim("New" <> type, used)
    {invalid, used} = Name.claim(state <> "Invalid", used)

    {pairs, used} =
      Enum.map_reduce(image.states, used, fn st, used ->
        {const, used} = Name.claim(state <> st.label, used)
        {{st.id, const}, used}
      end)

    {done, used} = Name.claim(state <> "Done", used)
    {stuck, used} = Name.claim(state <> "Stuck", used)

    has_stop = image.start == :stop or Enum.any?(image.states, &stop?(&1))

    {stop, used} =
      if has_stop, do: Name.claim(state <> "Stop", used), else: {nil, used}

    {%{
       type: type,
       state: state,
       new: new,
       invalid: invalid,
       labels: Map.new(pairs),
       done: done,
       stuck: stuck,
       stop: stop
     }, used}
  end

  @doc false
  def render(image, names, taken, runs \\ nil) when is_map(names) and is_struct(taken, MapSet) do
    go = names.type
    state = names.state
    new = names.new
    done = names.done
    stop = names.stop
    stuck = names.stuck
    invalid = names.invalid
    has_stop = stop != nil
    states = image.states

    ctx = %{
      go: go,
      state: state,
      mod: image,
      labels: names.labels,
      done: done,
      stop: stop,
      stuck: stuck,
      invalid: invalid,
      has_stop: has_stop,
      states: states,
      needs: MapSet.new(),
      runs: runs
    }

    {start_state, _start_env, needs} = start_code(image, ctx)
    ctx = %{ctx | needs: MapSet.union(ctx.needs, needs)}
    {methods, needs} = methods(image, ctx)
    ctx = %{ctx | needs: MapSet.union(ctx.needs, needs)}
    {ctor, taken} = constructor(image, names, start_state, taken)

    src = """
    // #{go} is one end of session #{image.name}.
    // The zero value is not started: Step and Down report an illegal transition.
    // #{go} is not safe for concurrent use.
    type #{go} struct {
    \tstate #{state}
    \tready bool
    \tenv   map[string]Value
    }

    // #{state} is the resting position of #{go}.
    type #{state} uint8

    const (
    \t// #{invalid} is the zero #{go}.
    \t#{invalid} #{state} = iota
    #{const_lines(states, ctx)}#{done_line(done, states)}\t// #{stuck} is a protocol position with no step.
    \t#{stuck}
    #{if has_stop, do: "\t// #{stop} is the failure arm stop.\n\t#{stop}\n", else: ""})

    // String returns the state name.
    func (s #{state}) String() string {
    \tswitch s {
    \tcase #{invalid}:
    \t\treturn "invalid"
    #{string_lines(states, ctx)}\tcase #{done}:
    \t\treturn "done"
    \tcase #{stuck}:
    \t\treturn "stuck"
    #{if has_stop, do: "\tcase #{stop}:\n\t\treturn \"stop\"\n", else: ""}\tdefault:
    \t\treturn "state"
    \t}
    }

    // #{new} starts #{go} at its first step.
    #{ctor}

    // State returns the resting position. The zero value is invalid.
    func (m *#{go}) State() #{state} {
    \tif m == nil || !m.ready {
    \t\treturn #{invalid}
    \t}
    \treturn m.state
    }

    // Done reports whether the session has reached end.
    func (m *#{go}) Done() bool {
    \treturn m != nil && m.ready && m.state == #{done}
    }

    // Expected is the next event, "done", "stop", or "start".
    func (m *#{go}) Expected() string {
    \tif m == nil || !m.ready {
    \t\treturn "start"
    \t}
    \tswitch m.state {
    #{expect_lines(states, ctx)}\tcase #{done}:
    \t\treturn "done"
    \tcase #{stuck}:
    \t\treturn "done"
    #{if has_stop, do: "\tcase #{stop}:\n\t\treturn \"stop\"\n", else: ""}\tdefault:
    \t\treturn "done"
    \t}
    }

    // Step takes one send or receive. A refused step leaves the value unchanged.
    func (m *#{go}) Step(ev Event) error {
    \tif m == nil || !m.ready {
    \t\treturn muroIllegal("#{go}", "#{invalid_string()}", "start", muroEvent(ev))
    \t}
    \tswitch ev := ev.(type) {
    \tcase Send:
    \t\treturn m.stepSend(ev.Value)
    \tcase Recv:
    \t\treturn m.stepRecv(ev.Value)
    \tdefault:
    \t\treturn muroIllegal("#{go}", m.State().String(), m.Expected(), muroEvent(ev))
    \t}
    }

    #{methods}
    """

    {src, ctx.needs, image.match, taken}
  end

  defp invalid_string, do: "invalid"

  defp constructor(%{params: []}, %{new: new, type: go}, start_state, taken) do
    {"""
     func #{new}() #{go} {
     \treturn #{go}{state: #{start_state}, ready: true, env: map[string]Value{}}
     }
     """, taken}
  end

  defp constructor(%{params: params, name: session}, %{new: new, type: go}, start_state, taken) do
    {spellings, taken} =
      Enum.map_reduce(params, taken, fn name, taken ->
        Name.claim(go_base(name), taken)
      end)

    args = Enum.map_join(spellings, ", ", &"#{&1} int")

    checks =
      spellings
      |> Enum.with_index(1)
      |> Enum.map_join("", fn {spelling, i} ->
        message = string_lit("session #{session}: argument #{i} is not a nat")

        """
        \tif #{spelling} < 0 {
        \t\treturn #{go}{}, &ArgumentError{Message: #{message}}
        \t}
        """
      end)

    binds =
      params
      |> Enum.zip(spellings)
      |> Enum.map_join(", ", fn {name, spelling} -> "#{Match.gq(name)}: Nat(#{spelling})" end)

    {"""
     func #{new}(#{args}) (#{go}, error) {
     #{checks}\treturn #{go}{state: #{start_state}, ready: true, env: map[string]Value{#{binds}}}, nil
     }
     """, taken}
  end

  defp start_code(image, ctx) do
    case image.start do
      {:state, id} ->
        {const_name(ctx, id), "map[string]Value{}", MapSet.new()}

      :done ->
        {ctx.done, "map[string]Value{}", MapSet.new()}

      :stuck ->
        {ctx.stuck, "map[string]Value{}", MapSet.new()}

      :stop ->
        {ctx.stop, "map[string]Value{}", MapSet.new()}

      _ ->
        {ctx.stuck, "map[string]Value{}", MapSet.new()}
    end
  end

  defp methods(image, ctx) do
    {send, ns} = dir_method(image, ctx, :send, "stepSend", "send")
    {recv, nr} = dir_method(image, ctx, :recv, "stepRecv", "recv")
    {down, nd} = down_method(image, ctx)
    {send <> recv <> down, ns |> MapSet.union(nr) |> MapSet.union(nd)}
  end

  defp dir_method(image, ctx, dir, fun, word) do
    states = Enum.filter(image.states, &(dir_of(&1.kind) == dir))

    body =
      Enum.map_join(states, "", fn st ->
        {code, _needs} = arm(st, ctx, word)

        """
        \tcase #{const_name(ctx, st.id)}:
        #{code}
        """
      end)

    needs =
      Enum.reduce(states, MapSet.new(), fn st, acc ->
        {_, n} = arm(st, ctx, word)
        MapSet.union(acc, n)
      end)

    src = """
    func (m *#{ctx.go}) #{fun}(v Value) error {
    \tswitch m.state {
    #{body}\tdefault:
    \t\treturn muroIllegal("#{ctx.go}", m.State().String(), m.Expected(), "#{word} "+v.String())
    \t}
    }

    """

    {src, needs}
  end

  defp arm(st, ctx, word) do
    ind = 2
    event = "\"#{word} \"+v.String()"
    {pre, needs, next} = guard(st, ctx, event, ind, 0)

    case st.kind do
      kind when kind in [:choose, :branch] ->
        {left, nl, _} = goto(st.left, ctx, nil, ind + 1, expect(st), next)
        {right, nr, _} = goto(st.right, ctx, nil, ind + 1, expect(st), next)

        {pre <> pick_switch(st, ctx, event, left, right, ind),
         MapSet.union(needs, MapSet.union(nl, nr))}

      kind when kind in [:isend, :irecv] ->
        {left, nl, _} = goto(st.left, ctx, st.binder, ind + 1, expect(st), next)
        {right, nr, _} = goto(st.right, ctx, st.binder, ind + 1, expect(st), next)

        {pre <> bit_switch(st, ctx, event, left, right, ind),
         MapSet.union(needs, MapSet.union(nl, nr))}

      _ ->
        {rest, nr, _} = after_value(st, ctx, ind, expect(st), next)
        {pre <> rest, MapSet.union(needs, nr)}
    end
  end

  defp pick_switch(st, ctx, event, left, right, ind) do
    line(ind, "switch v.k {") <>
      line(ind, "case valPick0:") <>
      left <>
      line(ind, "case valPick1:") <>
      right <>
      line(ind, "default:") <>
      line(ind + 1, illegal(ctx, expect(st), event)) <>
      line(ind, "}")
  end

  defp bit_switch(st, ctx, event, left, right, ind) do
    line(ind, "switch v.k {") <>
      line(ind, "case valBit0:") <>
      left <>
      line(ind, "case valBit1:") <>
      right <>
      line(ind, "default:") <>
      line(ind + 1, illegal(ctx, expect(st), event)) <>
      line(ind, "}")
  end

  defp guard(st, ctx, event, ind, next) do
    err = line(ind + 1, illegal(ctx, expect(st), event))

    {base, needs} =
      cond do
        st.kind in [:isend, :irecv] ->
          {line(ind, "if v.k != valBit0 && v.k != valBit1 {") <> err <> line(ind, "}"),
           MapSet.new()}

        st.kind in [:choose, :branch] ->
          {line(ind, "if v.k != valPick0 && v.k != valPick1 {") <> err <> line(ind, "}"),
           MapSet.new()}

        true ->
          {fname, _} = st.match

          {line(ind, "if !#{fname}(v, m.env) {") <> err <> line(ind, "}"), MapSet.new()}
      end

    case st.bound do
      nil ->
        {base, needs, next}

      ix ->
        {lines, n, ok, more, next} = Match.ix_at(ix, "m.env", next)
        checks = Enum.map_join(lines, "", &line(ind, &1))

        {base <> checks <> line(ind, "if !#{ok} || v.n > #{n} {") <> err <> line(ind, "}"),
         MapSet.union(needs, more), next}
    end
  end

  defp after_value(st, ctx, ind, expected, next) do
    case st.dest do
      {:case, {:run, fname, _} = scrut, arms, jumps} when is_binary(fname) ->
        run_branch(st.binder, ctx, scrut, fname, arms, jumps, ind, expected, next)

      {:case, scrut, arms, jumps} ->
        if scrut_name(scrut) != st.binder do
          {line(ind, illegal(ctx, expected, "\"recv \"+v.String()")), MapSet.new(), next}
        else
          case_goto(st.binder, ctx, arms, jumps, ind, expected, next)
        end

      dest ->
        goto(dest, ctx, st.binder, ind, expected, next)
    end
  end

  defp case_goto(binder, ctx, arms, jumps, ind, expected, next) do
    {setup, jn, next} = env_setup(binder, jumps, ctx, ind, next)

    {arms_src, needs} =
      Enum.reduce(arms, {"", jn}, fn {tag, dest}, {src, needs} ->
        {g, n, _} = goto_have(dest, ctx, ind + 1, next)

        {src <> line(ind, "case #{Match.gq(tag)}:") <> g, MapSet.union(needs, n)}
      end)

    src =
      setup <>
        line(ind, "switch v.tag {") <>
        arms_src <>
        line(ind, "default:") <>
        line(ind + 1, illegal(ctx, expected, "\"recv \"+v.String()")) <>
        line(ind, "}")

    {src, needs, next}
  end

  defp goto({:case, {:run, fname, _} = scrut, arms, jumps}, ctx, binder, ind, expected, next)
       when is_binary(fname) do
    run_branch(binder, ctx, scrut, fname, arms, jumps, ind, expected, next)
  end

  defp goto({:case, scrut, arms, jumps}, ctx, binder, ind, expected, next) do
    if scrut_name(scrut) != binder do
      {line(ind, illegal(ctx, expected, "\"recv \"+v.String()")), MapSet.new(), next}
    else
      case_goto(binder, ctx, arms, jumps, ind, expected, next)
    end
  end

  defp goto({:at, id, jumps}, ctx, binder, ind, _expected, next),
    do: commit(const_name(ctx, id), jumps, ctx, binder, ind, next)

  defp goto({:done, jumps}, ctx, binder, ind, _expected, next),
    do: commit(ctx.done, jumps, ctx, binder, ind, next)

  defp goto({:stuck, jumps}, ctx, binder, ind, _expected, next),
    do: commit(ctx.stuck, jumps, ctx, binder, ind, next)

  defp goto(_other, ctx, _binder, ind, _expected, next),
    do: commit(ctx.stuck, [], ctx, nil, ind, next)

  defp goto_have({:at, id, jumps}, ctx, ind, next),
    do: commit_have(const_name(ctx, id), jumps, ctx, ind, next)

  defp goto_have({:done, jumps}, ctx, ind, next), do: commit_have(ctx.done, jumps, ctx, ind, next)

  defp goto_have({:stuck, jumps}, ctx, ind, next),
    do: commit_have(ctx.stuck, jumps, ctx, ind, next)

  defp goto_have({:case, _scrut, _arms, jumps}, ctx, ind, next),
    do: commit_have(ctx.stuck, jumps, ctx, ind, next)

  defp goto_have(_other, ctx, ind, next), do: commit_have(ctx.stuck, [], ctx, ind, next)

  defp commit(state, [], _ctx, nil, ind, next) do
    {line(ind, "m.state = #{state}") <> line(ind, "return nil"), MapSet.new(), next}
  end

  defp commit(state, jumps, ctx, binder, ind, next) do
    {setup, needs, next} = env_setup(binder, jumps, ctx, ind, next)

    {setup <>
       line(ind, "m.env = env") <> line(ind, "m.state = #{state}") <> line(ind, "return nil"),
     needs, next}
  end

  defp commit_have(state, jumps, ctx, ind, next) do
    {js, needs, next} = jumps_code(jumps, ctx, ind, next)

    {js <> line(ind, "m.env = env") <> line(ind, "m.state = #{state}") <> line(ind, "return nil"),
     needs, next}
  end

  defp env_setup(binder, jumps, ctx, ind, next) do
    {js, needs, next} = jumps_code(jumps, ctx, ind, next)
    bind = if is_binary(binder), do: line(ind, "env[#{Match.gq(binder)}] = v"), else: ""

    {line(ind, "env := muroClone(m.env)") <> bind <> js, MapSet.put(needs, :clone), next}
  end

  defp jumps_code([], _ctx, _ind, next), do: {"", MapSet.new(), next}

  defp jumps_code(jumps, ctx, ind, next) do
    Enum.reduce(jumps, {"", MapSet.new(), next}, fn args, {acc, needs, next} ->
      {block, n, next} = jump_block(args, ctx, ind, next)
      {acc <> block, MapSet.union(needs, n), next}
    end)
  end

  # A quiet jump whose actual is not a nat sticks. A jump whose arity is
  # not the target's sticks the same way: the cloned environment, including
  # a binder just stored, is kept and the state is stuck. `Enum.zip` would
  # have dropped the extra actuals or the missing parameters.
  defp jump_block({params, args}, ctx, ind, next) do
    if length(args) != length(params) do
      {stuck_assign(ctx, ind), MapSet.new(), next}
    else
      {evals, vars, oks, needs, next} =
        Enum.reduce(args, {[], [], [], MapSet.new(), next}, fn arg,
                                                               {lines, vars, oks, needs, next} ->
          {more, var, ok, nset, next} = Match.ix_lines(arg, "env", next, ind)
          {lines ++ more, vars ++ [var], oks ++ [ok], MapSet.union(needs, nset), next}
        end)

      pairs =
        params
        |> Enum.zip(vars)
        |> Enum.map_join(", ", fn {name, var} -> "#{Match.gq(name)}: Nat(#{var})" end)

      checks =
        Enum.map_join(oks, "", fn ok ->
          line(ind, "if !#{ok} {") <>
            line(ind + 1, "m.env = env") <>
            line(ind + 1, "m.state = #{ctx.stuck}") <>
            line(ind + 1, "return nil") <>
            line(ind, "}")
        end)

      {IO.iodata_to_binary(evals) <> checks <> line(ind, "env = map[string]Value{#{pairs}}"),
       needs, next}
    end
  end

  defp stuck_assign(ctx, ind) do
    line(ind, "m.env = env") <>
      line(ind, "m.state = #{ctx.stuck}") <>
      line(ind, "return nil")
  end

  defp illegal(ctx, expected, event) do
    "return muroIllegal(\"#{ctx.go}\", m.State().String(), #{Match.gq(expected)}, #{event})"
  end

  defp line(n, text), do: String.duplicate("\t", n) <> text <> "\n"

  defp down_method(%{down: false}, _ctx), do: {"", MapSet.new()}

  defp down_method(image, ctx) do
    arms =
      image.states
      |> Enum.filter(& &1.fail)
      |> Enum.map_join("", fn st ->
        {code, _} = down_arm(st, ctx)

        """
        \tcase #{const_name(ctx, st.id)}:
        #{code}
        """
      end)

    needs = MapSet.new([:down])

    src = """
    // Down takes a failure arm. Nil is an arm that binds no reason.
    // A refused failure leaves the value unchanged.
    func (m *#{ctx.go}) Down(reason *Value) error {
    \tif m == nil || !m.ready {
    \t\treturn muroIllegal("#{ctx.go}", "invalid", "start", muroDown(reason))
    \t}
    \tswitch m.state {
    #{arms}\tdefault:
    \t\treturn muroIllegal("#{ctx.go}", m.State().String(), m.Expected(), muroDown(reason))
    \t}
    }

    """

    {src, needs}
  end

  defp down_arm(st, ctx) do
    to = if st.fail.to == :stop, do: ctx.stop, else: ctx.done

    check =
      case st.fail.reason do
        nil ->
          """
          \t\tif reason != nil {
          \t\t\treturn muroIllegal("#{ctx.go}", m.State().String(), #{Match.gq(expect(st))}, muroDown(reason))
          \t\t}
          """

        _ty ->
          {fname, _} = st.fail.match

          """
          \t\tif reason == nil || !#{fname}(*reason, m.env) {
          \t\t\treturn muroIllegal("#{ctx.go}", m.State().String(), #{Match.gq(expect(st))}, muroDown(reason))
          \t\t}
          """
      end

    {"#{check}\t\tm.state = #{to}\n\t\treturn nil\n", MapSet.new()}
  end

  defp const_lines(states, ctx) do
    Enum.map_join(states, "", fn st ->
      name = const_name(ctx, st.id)
      "\t// #{name} is #{st.step}.\n\t#{name}\n"
    end)
  end

  defp done_line(done, _states) do
    "\t// #{done} is the end of the session.\n\t#{done}\n"
  end

  defp string_lines(states, ctx) do
    Enum.map_join(states, "", fn st ->
      "\tcase #{const_name(ctx, st.id)}:\n\t\treturn #{Match.gq(Macro.underscore(st.label))}\n"
    end)
  end

  defp expect_lines(states, ctx) do
    Enum.map_join(states, "", fn st ->
      "\tcase #{const_name(ctx, st.id)}:\n\t\treturn #{Match.gq(expect(st))}\n"
    end)
  end

  defp const_name(ctx, id), do: Map.fetch!(ctx.labels, id)

  defp expect(st) do
    case st.kind do
      :choose -> "send pick"
      :branch -> "recv pick"
      :isend -> "send bit"
      :irecv -> "recv bit"
      kind -> word(kind) <> " " <> Match.describe(st.ty)
    end
  end

  defp word(k) when k in [:send, :dsend, :esend], do: "send"
  defp word(_), do: "recv"

  defp dir_of(k) when k in [:send, :dsend, :esend, :isend, :choose], do: :send
  defp dir_of(_), do: :recv

  defp stop?(%{fail: %{to: :stop}}), do: true
  defp stop?(_), do: false

  defp state_count(states, start) do
    has_stop = start == :stop or Enum.any?(states, &stop?/1)
    length(states) + 3 + if(has_stop, do: 1, else: 0)
  end

  defp go_base(name) do
    base =
      name
      |> String.replace(~r/[^0-9A-Za-z_]/, "_")
      |> String.replace(~r/_+/, "_")
      |> String.trim("_")

    if base == "" or base =~ ~r/^[0-9]/, do: "p_" <> base, else: base
  end

  @doc false
  def string_lit(s) when is_binary(s) do
    body = s |> String.to_charlist() |> Enum.map_join(&escape_cp/1)
    "\"" <> body <> "\""
  end

  defp escape_cp(?\\), do: "\\\\"
  defp escape_cp(?"), do: "\\\""
  defp escape_cp(?\n), do: "\\n"
  defp escape_cp(?\r), do: "\\r"
  defp escape_cp(?\t), do: "\\t"

  defp escape_cp(c) when c >= 0 and (c < 0x20 or c == 0x7F) do
    "\\x" <> Base.encode16(<<c>>, case: :lower)
  end

  defp escape_cp(c) when c in 0..0x10FFFF, do: <<c::utf8>>

  defp ordered(acc) do
    acc.states
    |> Map.values()
    |> Enum.sort_by(& &1.id)
  end

  defp normalize({:at, id}), do: {:state, id}
  defp normalize(:done), do: :done
  defp normalize(:stuck), do: :stuck

  defp attach_fails(acc) do
    Enum.reduce(acc.states, acc, fn {id, st}, acc ->
      case Map.fetch(acc.fails, st.step) do
        :error ->
          acc

        {:ok, {why, skel}} ->
          case fail_to(skel) do
            {:ok, to} ->
              case fail_reason(why, acc) do
                {:error, msg} ->
                  %{acc | error: msg}

                {:ok, reason, match, acc} ->
                  st = %{st | fail: %{to: to, reason: reason, match: match}}
                  put_in(acc.states[id], st)
              end

            :error ->
              %{acc | error: "go: failure arm continues the protocol"}
          end
      end
    end)
  end

  defp fail_reason(nil, acc), do: {:ok, nil, nil, acc}

  defp fail_reason({ty, _name}, acc) do
    case Match.ensure(ty, acc.decls, acc.reprs, acc.match) do
      {:ok, fun, match} -> {:ok, ty, {fun, match}, %{acc | match: match}}
      {:error, msg} -> {:error, msg}
    end
  end

  defp fail_reason(_other, acc), do: {:ok, nil, nil, acc}

  defp fail_to(:finish), do: {:ok, :done}
  defp fail_to(:leave), do: {:ok, :stop}
  defp fail_to(_), do: :error

  defp run_branch(binder, ctx, scrut, fname, arms, jumps, ind, expected, next) do
    if scrut_name(scrut) != binder or not run_ready?(ctx, fname) do
      {line(ind, illegal(ctx, expected, "\"recv \"+v.String()")), MapSet.new(), next}
    else
      case_goto_run(binder, ctx, fname, arms, jumps, ind, expected, next)
    end
  end

  defp run_ready?(%{runs: %{funs: funs}}, fname) when is_map(funs),
    do: Map.has_key?(funs, fname)

  defp run_ready?(_, _), do: false

  # The wire value stays in `v`. It is converted and passed to the run.
  # The run's constructor selects the arm. A conversion failure or a run
  # error returns before the state or the env is written.
  defp case_goto_run(binder, ctx, fname, arms, jumps, ind, expected, next) do
    spec = Map.fetch!(ctx.runs.funs, fname)
    {setup, jn, next} = env_setup(binder, jumps, ctx, ind, next)
    refuse = illegal(ctx, expected, "\"recv \"+v.String()")

    {arms_src, needs} =
      Enum.reduce(arms, {"", jn}, fn {tag, dest}, {src, needs} ->
        {g, n, _} = goto_have(dest, ctx, ind + 1, next)

        {src <> line(ind, "case #{Match.gq(tag)}:") <> g, MapSet.union(needs, n)}
      end)

    tags =
      Enum.map_join(spec.cases, "", fn {tag, type} ->
        line(ind, "case #{type}:") <> line(ind + 1, "wireTag = #{Match.gq(tag)}")
      end)

    src =
      setup <>
        line(ind, "wireArg, wireOK := #{spec.conv}(v)") <>
        line(ind, "if !wireOK {") <>
        line(ind + 1, refuse) <>
        line(ind, "}") <>
        line(ind, "wireRes, wireErr := #{spec.go}(wireArg)") <>
        line(ind, "if wireErr != nil {") <>
        line(ind + 1, "return wireErr") <>
        line(ind, "}") <>
        line(ind, "wireTag := \"\"") <>
        line(ind, "switch wireRes.(type) {") <>
        tags <>
        line(ind, "default:") <>
        line(ind + 1, refuse) <>
        line(ind, "}") <>
        line(ind, "switch wireTag {") <>
        arms_src <>
        line(ind, "default:") <>
        line(ind + 1, refuse) <>
        line(ind, "}")

    {src, needs, next}
  end

  defp scrut_name({:name, n}) when is_binary(n) or is_atom(n), do: binder_name(n)
  defp scrut_name({:run, fname, n}) when is_binary(fname), do: binder_name(n)
  defp scrut_name(_), do: nil

  defp binder_name(nil), do: nil
  defp binder_name(name) when is_binary(name) or is_atom(name), do: to_string(name)
end

defmodule Muro.Emit.Go.Match do
  @moduledoc false

  @doc false
  def empty, do: %{fns: %{}, order: []}

  @doc false
  def ensure(ty, decls, reprs, acc) do
    case reject(ty, reprs) do
      {:error, _} = err ->
        err

      :ok ->
        case known_data(ty, decls) do
          {:error, _} = err ->
            err

          :ok ->
            key = ty

            case acc.fns[key] do
              {name, _src} ->
                {:ok, name, acc}

              nil ->
                name = "muroMatch#{map_size(acc.fns)}"
                acc = %{acc | fns: Map.put(acc.fns, key, {name, :pending})}

                case body(ty, decls, reprs, acc) do
                  {:error, _} = err ->
                    err

                  {body, acc} ->
                    src = "func #{name}(v Value, env map[string]Value) bool {\n#{body}}\n"

                    acc = %{
                      acc
                      | fns: Map.put(acc.fns, key, {name, src}),
                        order: acc.order ++ [key]
                    }

                    {:ok, name, acc}
                end
            end
        end
    end
  end

  @doc false
  def source(acc) do
    Enum.map_join(acc.order, "\n", fn key ->
      {_name, src} = acc.fns[key]
      src
    end)
  end

  # `renames` maps a match function's first spelling to the claimed one.
  # Bodies call earlier match functions by name, so the rewrite is the
  # whole source, not only the `func` line. A longer name is replaced
  # first: `muroMatch1` must not eat `muroMatch10`.
  @doc false
  def rename(acc, renames) when map_size(renames) == 0, do: acc

  def rename(acc, renames) do
    pairs = Enum.sort_by(renames, fn {old, _} -> -byte_size(old) end)

    fns =
      Map.new(acc.fns, fn {key, {name, src}} ->
        name = Map.get(renames, name, name)

        src =
          Enum.reduce(pairs, src, fn {old, new}, src ->
            String.replace(src, ~r/\b#{Regex.escape(old)}\b/, new)
          end)

        {key, {name, src}}
      end)

    %{acc | fns: fns}
  end

  @doc false
  def describe(:nat), do: "nat"
  def describe(:bit), do: "bit"
  def describe(:unit), do: "unit"
  def describe(:pick), do: "pick"
  def describe({:pair, _, _}), do: "pair"
  def describe({:rec, _}), do: "record"
  def describe({:vec, _, _}), do: "vec"
  def describe({:dat, name, _}), do: name
  def describe({:bnat, _}), do: "nat"
  def describe(_), do: "value"

  # `to_string(nil)` is `""`. A parameter named `nil` is that atom, and the
  # source spelling is `nil`.
  @doc false
  def source_name(name) when is_atom(name), do: Atom.to_string(name)
  def source_name(name) when is_binary(name), do: name

  @doc false
  def gq(s) when is_binary(s) do
    "\"" <>
      (s
       |> String.replace("\\", "\\\\")
       |> String.replace("\"", "\\\"")
       |> String.replace("\n", "\\n")
       |> String.replace("\r", "\\r")
       |> String.replace("\t", "\\t")) <> "\""
  end

  @doc false
  def ix(ix, env), do: ix_at(ix, env, 0)

  # One counter for every temporary in the block. Ten nested `suc` on
  # argument 0 used to reach argument 1's base, because each argument
  # started at `i * 10`.
  @doc false
  def ix_at(ix, env, next) when is_integer(next) and next >= 0 do
    {expr, ok, lines, needs, next} = ix_go(ix, env, next)
    {lines, expr, ok, needs, next}
  end

  @doc false
  def ix_lines(ix, env, next, indent) when is_integer(next) and next >= 0 do
    {expr, ok, lines, needs, next} = ix_go(ix, env, next)
    {j, next} = take(next)
    lines = lines ++ ["t#{j}, ok#{j} := #{expr}, #{ok}"]
    pad = String.duplicate("\t", indent)
    {Enum.map(lines, &(pad <> &1 <> "\n")), "t#{j}", "ok#{j}", needs, next}
  end

  defp ix_go({:lit, n}, _env, next) when is_integer(n) and n >= 0 do
    {Integer.to_string(n), "true", [], MapSet.new(), next}
  end

  defp ix_go({:var, name}, env, next) when is_binary(name) or is_atom(name) do
    {i, next} = take(next)

    {"t#{i}", "ok#{i}", ["t#{i}, ok#{i} := muroNat(#{env}, #{gq(source_name(name))})"],
     MapSet.new([:nat]), next}
  end

  defp ix_go({:suc, inner}, env, next) do
    {expr, ok, lines, needs, next} = ix_go(inner, env, next)
    {i, next} = take(next)
    {"t#{i}", "ok#{i}", lines ++ ["t#{i} := #{expr} + 1", "ok#{i} := #{ok}"], needs, next}
  end

  defp ix_go(_, _env, next) do
    {i, next} = take(next)
    {"0", "false", ["_ = #{i}"], MapSet.new(), next}
  end

  defp take(next), do: {next, next + 1}

  defp reject(:nat, reprs) do
    if "Nat" in reprs, do: {:error, "go: repr payload"}, else: :ok
  end

  defp reject({:dat, name, args}, reprs) when is_binary(name) and is_list(args) do
    if name in reprs do
      {:error, "go: repr payload"}
    else
      Enum.reduce_while(args, :ok, fn arg, :ok ->
        case reject(arg, reprs) do
          :ok -> {:cont, :ok}
          err -> {:halt, err}
        end
      end)
    end
  end

  defp reject({:pair, a, b}, reprs) do
    with :ok <- reject(a, reprs), do: reject(b, reprs)
  end

  defp reject({:rec, fields}, reprs) when is_list(fields) do
    Enum.reduce_while(fields, :ok, fn {_n, ty}, :ok ->
      case reject(ty, reprs) do
        :ok -> {:cont, :ok}
        err -> {:halt, err}
      end
    end)
  end

  defp reject({:vec, elem, _ix}, reprs), do: reject(elem, reprs)
  defp reject(:bit, _), do: :ok
  defp reject(:unit, _), do: :ok
  defp reject(:pick, _), do: :ok
  defp reject({:bnat, n}, _) when is_integer(n) and n >= 0, do: :ok
  defp reject(_, _), do: {:error, "go: unsupported payload"}

  defp known_data({:dat, name, args}, decls) when is_binary(name) and is_list(args) do
    case Map.fetch(decls, name) do
      {:ok, %{np: np}} when length(args) == np -> :ok
      _ -> {:error, "go: unsupported payload"}
    end
  end

  defp known_data(_, _), do: :ok

  defp body(:nat, _decls, _reprs, acc) do
    {"\treturn v.k == valNat && v.n >= 0\n", acc}
  end

  defp body(:bit, _decls, _reprs, acc) do
    {"\treturn v.k == valBit0 || v.k == valBit1\n", acc}
  end

  defp body(:unit, _decls, _reprs, acc) do
    {"\treturn v.k == valUnit\n", acc}
  end

  defp body({:bnat, n}, _decls, _reprs, acc) when is_integer(n) do
    {"\treturn v.k == valNat && v.n >= 0 && v.n <= #{n}\n", acc}
  end

  defp body({:pair, a, b}, decls, reprs, acc) do
    with {:ok, fa, acc} <- ensure(a, decls, reprs, acc),
         {:ok, fb, acc} <- ensure(b, decls, reprs, acc) do
      {"\treturn v.k == valPair && len(v.fields) == 2 && #{fa}(v.fields[0], env) && #{fb}(v.fields[1], env)\n",
       acc}
    end
  end

  defp body({:rec, fields}, decls, reprs, acc) do
    fields = Enum.sort_by(fields, fn {name, _} -> name end)

    {checks, acc} =
      Enum.reduce_while(Enum.with_index(fields), {[], acc}, fn {{name, ty}, i}, {lines, acc} ->
        case ensure(ty, decls, reprs, acc) do
          {:ok, f, acc} ->
            {:cont, {lines ++ ["v.names[#{i}] == #{gq(name)} && #{f}(v.fields[#{i}], env)"], acc}}

          {:error, _} = err ->
            {:halt, err}
        end
      end)

    with {checks, acc} when is_list(checks) <- {checks, acc} do
      n = length(fields)

      cond =
        if checks == [] do
          "true"
        else
          Enum.join(checks, " && ")
        end

      {"\treturn v.k == valRecord && len(v.names) == #{n} && len(v.fields) == #{n} && #{cond}\n",
       acc}
    end
  end

  defp body({:vec, elem, ix}, decls, reprs, acc) do
    with {:ok, fe, acc} <- ensure(elem, decls, reprs, acc) do
      {expr, ok, lines, _needs, _next} = ix_go(ix, "env", 0)
      setup = Enum.map_join(lines, "", fn line -> "\t" <> line <> "\n" end)

      {"""
       \tif v.k != valVec {
       \t\treturn false
       \t}
       #{setup}\tif !(#{ok}) || len(v.fields) != #{expr} {
       \t\treturn false
       \t}
       \tfor _, el := range v.fields {
       \t\tif !#{fe}(el, env) {
       \t\t\treturn false
       \t\t}
       \t}
       \treturn true
       """, acc}
    end
  end

  defp body({:dat, name, args}, decls, reprs, acc) do
    case Map.fetch(decls, name) do
      :error ->
        {"\treturn false\n", acc}

      {:ok, %{np: np, order: order, ctors: ctors}} when length(args) == np ->
        reduced =
          Enum.reduce_while(order, {[], acc}, fn ctor, {arms, acc} ->
            fields = Map.fetch!(ctors, ctor)

            case fields_pred(fields, name, args, decls, reprs, acc) do
              {:ok, pred, acc} ->
                {:cont, {arms ++ ["\tcase #{gq(ctor)}:\n\t\treturn #{pred}\n"], acc}}

              {:error, _} = err ->
                {:halt, err}
            end
          end)

        case reduced do
          {:error, _} = err ->
            err

          {arms, acc} ->
            {"""
             \tif v.k != valCon {
             \t\treturn false
             \t}
             \tswitch v.tag {
             #{IO.iodata_to_binary(arms)}\tdefault:
             \t\treturn false
             \t}
             """, acc}
        end

      _ ->
        {"\treturn false\n", acc}
    end
  end

  defp body(_ty, _decls, _reprs, acc) do
    {"\treturn false\n", acc}
  end

  defp fields_pred(fields, dname, args, decls, reprs, acc) do
    reduced =
      Enum.reduce_while(Enum.with_index(fields), {[], acc}, fn {field, i}, {preds, acc} ->
        case ensure(inst(field, dname, args), decls, reprs, acc) do
          {:ok, f, acc} -> {:cont, {preds ++ ["#{f}(v.fields[#{i}], env)"], acc}}
          {:error, _} = err -> {:halt, err}
        end
      end)

    case reduced do
      {:error, msg} ->
        {:error, msg}

      {preds, acc} ->
        n = length(preds)

        pred =
          if preds == [] do
            "len(v.fields) == 0"
          else
            "len(v.fields) == #{n} && " <> Enum.join(preds, " && ")
          end

        {:ok, pred, acc}
    end
  end

  defp inst({:par, i}, _name, args), do: Enum.at(args, i)
  defp inst({:self, ts}, name, args), do: {:dat, name, Enum.map(ts, &inst(&1, name, args))}
  defp inst({:dat, n, ts}, name, args), do: {:dat, n, Enum.map(ts, &inst(&1, name, args))}
  defp inst({:pair, a, b}, name, args), do: {:pair, inst(a, name, args), inst(b, name, args)}

  defp inst({:rec, fields}, name, args) do
    {:rec, Enum.map(fields, fn {field, ty} -> {field, inst(ty, name, args)} end)}
  end

  defp inst({:vec, elem, ix}, name, args), do: {:vec, inst(elem, name, args), ix}
  defp inst(ty, _name, _args), do: ty
end
