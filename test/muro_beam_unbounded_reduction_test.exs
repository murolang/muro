defmodule Muro.BeamUnboundedReductionTest do
  use ExUnit.Case, async: false

  alias Muro.Beam
  alias Muro.Beam.{Explorer, Reduction, Spec}

  setup_all do
    tmp =
      Path.join(
        System.tmp_dir!(),
        "muro_beam_unbounded_test_#{System.unique_integer([:positive])}"
      )

    File.mkdir_p!(tmp)
    erlc = System.find_executable("erlc") || raise "erlc not found on PATH"

    compile_erl = fn name, src ->
      erl = Path.join(tmp, "#{name}.erl")
      File.write!(erl, src)
      {out, 0} = System.cmd(erlc, ["+debug_info", "-o", tmp, erl], stderr_to_stdout: true)
      assert out == "" or not String.contains?(out, "error"), out
      beam = Path.join(tmp, "#{name}.beam")
      mod = String.to_atom(name)
      {:module, ^mod} = :code.load_binary(mod, String.to_charlist(beam), File.read!(beam))
      {mod, beam}
    end

    # 1. Bounded cyclic counter (mod 4) with a bug triggerable only after 5 calls
    #    when initialized with :bug_at_5, or clean cyclic wrap when initialized with :mod4.
    {m1, cyc_beam} =
      compile_erl.("cyc_counter", ~S"""
      -module(cyc_counter).
      -behaviour(gen_server).
      -export([init/1, handle_call/3, handle_cast/2]).

      init(mod4) -> {ok, #{mode => mod4, n => 0}};
      init(bug5) -> {ok, #{mode => bug5, n => 0}};
      init(grow) -> {ok, #{mode => grow, n => 0}}.

      handle_call(inc, _From, #{mode := mod4, n := N} = S) ->
          N2 = (N + 1) rem 4,
          {reply, N2, S#{n := N2}};
      handle_call(dec, _From, #{mode := mod4, n := N} = S) ->
          N2 = (N + 3) rem 4,
          {reply, N2, S#{n := N2}};
      handle_call(inc, _From, #{mode := bug5, n := N} = S) ->
          N2 = N + 1,
          Reply = case N2 of 5 -> bad; _ -> ok end,
          {reply, Reply, S#{n := N2}};
      handle_call(inc, _From, #{mode := grow, n := N} = S) ->
          N2 = N + 1,
          {reply, N2, S#{n := N2}};
      handle_call(get, _From, #{n := N} = S) ->
          {reply, N, S}.

      handle_cast(toggle, #{mode := mod4, n := N} = S) ->
          {noreply, S#{n := (N + 1) rem 2}};
      handle_cast(inc, #{mode := grow, n := N} = S) ->
          {noreply, S#{n := N + 1}};
      handle_cast(noop, S) ->
          {noreply, S}.
      """)

    # 2. Bounded stock server (safe & buggy) for symmetry + unbounded tests
    {m2, clamp_beam} =
      compile_erl.("bounded_stock", ~S"""
      -module(bounded_stock).
      -behaviour(gen_server).
      -export([init/1, handle_call/3, handle_cast/2]).

      init(Cap) -> {ok, #{stock => Cap, cap => Cap}}.

      handle_call(take, _From, #{stock := N} = S) when N > 0 ->
          {reply, ok, S#{stock := N - 1}};
      handle_call(take, _From, S) ->
          {reply, empty, S};
      handle_call(put, _From, #{stock := N, cap := C} = S) when N < C ->
          {reply, ok, S#{stock := N + 1}};
      handle_call(put, _From, S) ->
          {reply, full, S};
      handle_call(avail, _From, #{stock := N} = S) ->
          {reply, N > 0, S};
      handle_call(unsafe_take, _From, #{stock := N} = S) ->
          {reply, ok, S#{stock := N - 1}}.

      handle_cast(reset, #{cap := C} = S) ->
          {noreply, S#{stock := C}}.
      """)

    # 3. Server that observes caller identity via From PID (lease holder / distinct callers)
    {m3, from_lease_beam} =
      compile_erl.("from_lease", ~S"""
      -module(from_lease).
      -behaviour(gen_server).
      -export([init/1, handle_call/3, handle_cast/2]).

      init(mode_ok) -> {ok, #{owner => none, mode => ok}};
      init(mode_bug) -> {ok, #{owner => none, mode => bug}}.

      handle_call(acquire, {Pid, _Tag}, #{owner := none} = S) ->
          {reply, granted, S#{owner := Pid}};
      handle_call(acquire, {Pid, _Tag}, #{owner := Pid} = S) ->
          {reply, already_owner, S};
      handle_call(acquire, _From, S) ->
          {reply, busy, S};
      handle_call(release, {Pid, _Tag}, #{owner := Pid} = S) ->
          {reply, released, S#{owner := none}};
      handle_call(release, {_Pid, _Tag}, #{mode := bug, owner := _Other} = S) ->
          %% Bug: non-owner steals release when another client holds the lease!
          {reply, stolen, S#{owner := none}};
      handle_call(release, _From, S) ->
          {reply, not_owner, S}.

      handle_cast(noop, S) -> {noreply, S}.
      """)

    # 4. Server using Process.monitor on caller From PID (Elixir)
    ex_src = Path.join(tmp, "world_unbounded_ex.ex")

    File.write!(ex_src, ~S"""
    defmodule Muro.BeamUnboundedTest.MonitorLease do
      use GenServer

      @impl true
      def init(:ok), do: {:ok, %{owner: nil, ref: nil, downs: 0}}

      @impl true
      def handle_call(:claim, {pid, _tag}, %{owner: nil} = s) do
        ref = Process.monitor(pid)
        {:reply, :ok, %{s | owner: pid, ref: ref}}
      end

      def handle_call(:claim, _from, s), do: {:reply, :busy, s}

      @impl true
      def handle_cast(:noop, s), do: {:noreply, s}

      @impl true
      def handle_info({:DOWN, ref, :process, pid, _reason}, %{owner: pid, ref: ref} = s) do
        {:noreply, %{s | owner: nil, ref: nil, downs: s.downs + 1}}
      end

      def handle_info(_msg, s), do: {:noreply, s}
    end

    defmodule Muro.BeamUnboundedTest.TrapExitWatcher do
      use GenServer

      @impl true
      def init(:ok) do
        Process.flag(:trap_exit, true)
        {:ok, %{senders: []}}
      end

      @impl true
      def handle_call(:count, _from, s), do: {:reply, length(s.senders), s}

      @impl true
      def handle_cast(:noop, s), do: {:noreply, s}

      @impl true
      def handle_info({:EXIT, from_pid, _reason}, s) do
        senders = if from_pid in s.senders, do: s.senders, else: [from_pid | s.senders]
        {:noreply, %{s | senders: senders}}
      end
    end

    defmodule Muro.BeamUnboundedTest.WorldBounded do
      use GenServer

      @impl true
      def init(n), do: {:ok, %{n: n}}

      @impl true
      def handle_call(:inc, _from, %{n: n} = s) do
        n2 = rem(n + 1, 3)
        {:reply, n2, %{s | n: n2}}
      end

      def handle_call(:grow, _from, %{n: n} = s) do
        n2 = n + 1
        {:reply, n2, %{s | n: n2}}
      end

      def handle_call(:boom, _from, s), do: {:reply, div(1, 0), s}

      @impl true
      def handle_cast(:noop, s), do: {:noreply, s}

      @impl true
      def handle_info(:tick, %{n: n} = s), do: {:noreply, %{s | n: rem(n + 1, 3)}}
    end

    defmodule Muro.BeamUnboundedTest.WorldInitBoom do
      use GenServer

      @impl true
      def init(:cast_boom) do
        GenServer.cast(self(), :boom)
        {:ok, %{n: 0}}
      end

      @impl true
      def handle_call(:inc, _from, %{n: n} = s), do: {:reply, n + 1, %{s | n: n + 1}}

      @impl true
      def handle_cast(:boom, _s), do: {:noreply, %{n: -1}}

      @impl true
      def handle_info(_msg, s), do: {:noreply, s}
    end

    defmodule Muro.BeamUnboundedTest.UpV1 do
      use GenServer

      @impl true
      def init(n), do: {:ok, n}

      @impl true
      def handle_call(:inc, _from, n), do: {:reply, :ok, n + 1}

      @impl true
      def handle_cast(:noop, n), do: {:noreply, n}
    end

    defmodule Muro.BeamUnboundedTest.UpV2Ok do
      use GenServer

      @impl true
      def init(n), do: {:ok, %{n: n, v: 2}}

      @impl true
      def handle_call(:inc, _from, %{n: n} = s), do: {:reply, :ok, %{s | n: n + 1}}

      @impl true
      def handle_cast(:noop, s), do: {:noreply, s}

      @impl true
      def code_change(_old_vsn, n, _extra), do: {:ok, %{n: n, v: 2}}
    end

    defmodule Muro.BeamUnboundedTest.UpV2Bug do
      use GenServer

      @impl true
      def init(n), do: {:ok, %{n: n, v: 2}}

      @impl true
      def handle_call(:inc, _from, %{n: n} = s), do: {:reply, :ok, %{s | n: n + 1}}

      @impl true
      def handle_cast(:noop, s), do: {:noreply, s}

      # Bug: drops accumulated count on upgrade!
      @impl true
      def code_change(_old_vsn, _n, _extra), do: {:ok, %{n: 0, v: 2}}
    end
    """)

    prev = Code.get_compiler_option(:debug_info)
    Code.put_compiler_option(:debug_info, true)

    {:ok, ex_mods, _} =
      try do
        Kernel.ParallelCompiler.compile_to_path([ex_src], tmp, return_diagnostics: true)
      after
        Code.put_compiler_option(:debug_info, prev)
      end

    on_exit(fn ->
      for m <- [m1, m2, m3 | ex_mods] do
        :code.purge(m)
        :code.delete(m)
      end

      File.rm_rf!(tmp)
    end)

    {:ok,
     tmp: tmp,
     cyc_beam: cyc_beam,
     clamp_beam: clamp_beam,
     from_lease_beam: from_lease_beam,
     monitor_lease_beam: Path.join(tmp, "Elixir.Muro.BeamUnboundedTest.MonitorLease.beam"),
     trap_exit_beam: Path.join(tmp, "Elixir.Muro.BeamUnboundedTest.TrapExitWatcher.beam"),
     world_bounded_beam: Path.join(tmp, "Elixir.Muro.BeamUnboundedTest.WorldBounded.beam"),
     world_init_boom_beam: Path.join(tmp, "Elixir.Muro.BeamUnboundedTest.WorldInitBoom.beam"),
     up_v1_beam: Path.join(tmp, "Elixir.Muro.BeamUnboundedTest.UpV1.beam"),
     up_v2_ok_beam: Path.join(tmp, "Elixir.Muro.BeamUnboundedTest.UpV2Ok.beam"),
     up_v2_bug_beam: Path.join(tmp, "Elixir.Muro.BeamUnboundedTest.UpV2Bug.beam")}
  end

  # Concrete unreduced trace replay checker for single-server Explorer traces:
  # verifies every step in `report.trace` is a valid concrete transition from
  # the initial configuration under the unreduced client script and FIFO mailbox
  # semantics, and that callback replies/states match the live BEAM module.
  defp assert_concrete_replayable!(mod, spec, report) do
    [init_step | rest_steps] = report.trace
    assert init_step.kind == :init
    {:ok, beam_init_st} = mod.init(spec.init)
    assert init_step.state == beam_init_st

    client_map =
      Map.new(spec.clients, fn %{name: cname, steps: steps} ->
        {cname, {:ready, steps, :none}}
      end)

    {final_st, final_mb, _final_clients, saw_violation_step?} =
      Enum.reduce(rest_steps, {beam_init_st, [], client_map, false}, fn step,
                                                                        {st, mb, cs, viol?} ->
        case step.kind do
          :repeat ->
            {:ready, [{:repeat, body} | tail], last} = Map.fetch!(cs, step.client)

            next_steps =
              case step.choice do
                :continue -> body ++ [{:repeat, body} | tail]
                :stop -> tail
              end

            next_c = if next_steps == [], do: {:done, [], :none}, else: {:ready, next_steps, last}
            {st, mb, Map.put(cs, step.client, next_c), viol?}

          :loop ->
            {:ready, [{:loop, body} | _tail], last} = Map.fetch!(cs, step.client)
            next_c = {:ready, body ++ [{:loop, body}], last}
            {st, mb, Map.put(cs, step.client, next_c), viol?}

          :branch ->
            {:ready, [{:branch, left, right} | tail], last} = Map.fetch!(cs, step.client)
            chosen = if step.choice == 1, do: left, else: right
            next_steps = chosen ++ tail
            next_c = if next_steps == [], do: {:done, [], :none}, else: {:ready, next_steps, last}
            {st, mb, Map.put(cs, step.client, next_c), viol?}

          :enqueue_call ->
            {:ready, [{:call, msg, opts} | tail], _last} = Map.fetch!(cs, step.client)
            assert msg == step.message
            next_c = {{:waiting, opts}, tail, :none}
            {st, mb ++ [{:call, step.client, msg}], Map.put(cs, step.client, next_c), viol?}

          :enqueue_cast ->
            {:ready, [{:cast, msg} | tail], last} = Map.fetch!(cs, step.client)
            assert msg == step.message
            next_c = if tail == [], do: {:done, [], :none}, else: {:ready, tail, last}
            {st, mb ++ [{:cast, step.client, msg}], Map.put(cs, step.client, next_c), viol?}

          :call ->
            [{:call, cname, msg} | mb_tail] = mb
            assert cname == step.client
            assert msg == step.message
            {{:waiting, _opts}, tail, :none} = Map.fetch!(cs, cname)

            case mod.handle_call(msg, {self(), make_ref()}, st) do
              {:reply, reply, new_st} ->
                assert reply == step.reply
                assert new_st == step.state

                {next_c, had_err?} = replay_advance_reply(tail, reply)
                {new_st, mb_tail, Map.put(cs, cname, next_c), viol? or had_err?}
            end

          :cast ->
            [{:cast, cname, msg} | mb_tail] = mb
            assert cname == step.client
            assert msg == step.message
            {:noreply, new_st} = mod.handle_cast(msg, st)
            assert new_st == step.state
            {new_st, mb_tail, cs, viol?}

          :local ->
            {st, mb, cs, viol?}

          :client_error ->
            {st, mb, cs, true}
        end
      end)

    assert final_st == report.final_state

    # Verify the replayed terminal state actually exhibits a violation (invariant, ensures, expect, or client error)
    inv_ok? = match?({:ok, true}, Spec.eval_predicate(spec.invariant, final_st))

    ens_ok? =
      if final_mb == [] and report.reason =~ "ensures" do
        match?({:ok, true}, Spec.eval_predicate(spec.ensures, final_st))
      else
        true
      end

    assert not inv_ok? or not ens_ok? or saw_violation_step? or
             report.reason =~ "reply mismatch" or report.reason =~ "case_reply" or
             report.reason =~ "raised"
  end

  defp replay_advance_reply([], _reply), do: {{:done, [], :none}, false}

  defp replay_advance_reply([{:if_reply, pat, _text, t, e} | rest], reply) do
    chosen =
      case Spec.match_pattern(pat, reply) do
        {:ok, _} -> t ++ rest
        :nomatch -> e ++ rest
      end

    replay_advance_reply(chosen, reply)
  end

  defp replay_advance_reply([{:case_reply, clauses} | rest], reply) do
    case Enum.find(clauses, fn {pat, _, _} -> match?({:ok, _}, Spec.match_pattern(pat, reply)) end) do
      {_, _, steps} -> replay_advance_reply(steps ++ rest, reply)
      nil -> {{:done, [], :none}, true}
    end
  end

  defp replay_advance_reply(steps, reply), do: {{:ready, steps, {:ok, reply}}, false}

  # -- Spec parsing tests for :repeat and :loop --------------------------------

  test "spec parser accepts :repeat and :loop and refuses empty or malformed bodies" do
    assert {:ok, spec} =
             Spec.parse_string("""
             %{
               init: 0,
               clients: [
                 c1: [{:repeat, [{:call, :inc}]}],
                 c2: [{:loop, [{:branch, [{:call, :inc}], [{:call, :dec}]}]}]
               ]
             }
             """)

    assert [
             %{name: :c1, steps: [{:repeat, [{:call, :inc, _}]}]},
             %{name: :c2, steps: [{:loop, [{:branch, _, _}]}]}
           ] = spec.clients

    assert {:error, msg1} =
             Spec.parse_string("%{init: 0, clients: [c1: [{:repeat, []}]]}", "empty_repeat.exs")

    assert msg1 =~ "repeat body must be a non-empty list of steps"

    assert {:error, msg2} =
             Spec.parse_string("%{init: 0, clients: [c1: [{:loop, []}]]}", "empty_loop.exs")

    assert msg2 =~ "loop body must be a non-empty list of steps"

    assert {:error, msg3} =
             Spec.parse_string(
               """
               %{
                 servers: [s1: %{module: :m, init: 0}],
                 clients: [c1: [{:repeat, [{:call, :inc}]}]]
               }
               """,
               "unaddressed_repeat.exs"
             )

    assert msg3 =~ "name the server"
  end

  # -- Cycles & acceptance semantics for :repeat and :loop ---------------------

  test "cyclic bounded server closes with :repeat and checks invariant, expect, and ensures on every complete run",
       %{cyc_beam: cyc_beam} do
    # Safe spec: mod4 counter stays in 0..3; client may stop after 0, 1, 2, ... turns.
    {:ok, ok_spec} =
      Spec.parse_string("""
      %{
        module: :cyc_counter,
        init: :mod4,
        clients: [
          c1: [{:repeat, [{:branch, [{:call, :inc}], [{:call, :dec}]}]}]
        ],
        invariant: fn s -> s.n >= 0 and s.n <= 3 end,
        ensures: fn s -> s.n >= 0 and s.n <= 3 end
      }
      """)

    for mode <- [:auto, :symmetry, :por, :none] do
      assert {:ok, report} = Beam.check_spec([cyc_beam], ok_spec, reduction: mode)
      assert report.states > 0
      assert report.states < 50
    end

    # Failing ensures: client using :repeat can stop when s.n == 1, violating ensures s.n == 0.
    {:ok, bad_ensures_spec} =
      Spec.parse_string("""
      %{
        module: :cyc_counter,
        init: :mod4,
        clients: [
          c1: [{:repeat, [{:call, :inc}]}]
        ],
        invariant: fn s -> s.n >= 0 and s.n <= 3 end,
        ensures: fn s -> s.n == 0 end
      }
      """)

    for mode <- [:auto, :symmetry, :por, :none] do
      assert {:violation, v} = Beam.check_spec([cyc_beam], bad_ensures_spec, reduction: mode)
      assert v.reason == "ensures failed: s.n == 0"
      assert v.final_state == %{mode: :mod4, n: 1}
      assert_concrete_replayable!(:cyc_counter, bad_ensures_spec, v)
    end
  end

  test "cyclic bounded server closes with non-stopping :loop and checks invariant and expect on every reachable state",
       %{cyc_beam: cyc_beam} do
    {:ok, ok_loop_spec} =
      Spec.parse_string("""
      %{
        module: :cyc_counter,
        init: :mod4,
        clients: [
          c1: [{:loop, [{:call, :inc}]}],
          c2: [{:loop, [{:call, :dec}]}]
        ],
        invariant: fn s -> s.n >= 0 and s.n <= 3 end
      }
      """)

    results =
      for mode <- [:auto, :symmetry, :por, :none], into: %{} do
        {:ok, r} = Beam.check_spec([cyc_beam], ok_loop_spec, reduction: mode)
        {mode, r}
      end

    assert results[:auto].states < results[:none].states
    assert results[:por].states < results[:none].states
  end

  test "unbounded cast loop on bounded toggle closes under immediate-dispatch POR and hits max_states unreduced",
       %{cyc_beam: cyc_beam} do
    {:ok, cast_spec} =
      Spec.parse_string("""
      %{
        module: :cyc_counter,
        init: :mod4,
        clients: [
          c1: [{:repeat, [{:cast, :toggle}]}]
        ],
        invariant: fn s -> s.n == 0 or s.n == 1 end,
        ensures: fn s -> s.n == 0 or s.n == 1 end
      }
      """)

    assert {:ok, reduced} = Beam.check_spec([cyc_beam], cast_spec, reduction: :auto)
    assert reduced.states < 20
    assert reduced.reduction == :por

    # Without POR, the client can enqueue arbitrarily many casts before the server pops -> hits bound.
    assert {:error, msg} =
             Beam.check_spec([cyc_beam], cast_spec, reduction: :none, max_states: 50)

    assert msg =~ "more than 50 reachable states"
    assert msg =~ "not acceptance"
  end

  # -- Violation reached only after several repetitions ------------------------

  test "violation reached only after 5 repetitions is caught by both reduced and unreduced search with concrete replayable trace",
       %{cyc_beam: cyc_beam} do
    # A. Reply expectation violation on the 5th repetition (:repeat with 2 identical clients)
    {:ok, expect_rep_spec} =
      Spec.parse_string("""
      %{
        module: :cyc_counter,
        init: :bug5,
        clients: [
          c1: [{:repeat, [{:call, :inc, expect: :ok}]}],
          c2: [{:repeat, [{:call, :inc, expect: :ok}]}]
        ],
        invariant: fn s -> s.n >= 0 end
      }
      """)

    for mode <- [:auto, :symmetry, :por, :none] do
      assert {:violation, v} = Beam.check_spec([cyc_beam], expect_rep_spec, reduction: mode)
      assert v.reason =~ "reply mismatch"
      assert v.reason =~ "expected :ok, got :bad"
      assert v.final_state == %{mode: :bug5, n: 5}
      assert_concrete_replayable!(:cyc_counter, expect_rep_spec, v)
    end

    # B. Invariant violation on the 5th repetition (:loop with 2 identical clients)
    {:ok, inv_loop_spec} =
      Spec.parse_string("""
      %{
        module: :cyc_counter,
        init: :bug5,
        clients: [
          c1: [{:loop, [{:call, :inc}]}],
          c2: [{:loop, [{:call, :inc}]}]
        ],
        invariant: fn s -> s.n < 5 end
      }
      """)

    for mode <- [:auto, :symmetry, :por, :none] do
      assert {:violation, v} = Beam.check_spec([cyc_beam], inv_loop_spec, reduction: mode)
      assert v.reason == "invariant failed: s.n < 5"
      assert v.final_state == %{mode: :bug5, n: 5}
      assert_concrete_replayable!(:cyc_counter, inv_loop_spec, v)
    end
  end

  # -- Infinite growing state hits bound (never acceptance) --------------------

  test "infinite growing server state hits --max-states or --fuel and is never accepted", %{
    cyc_beam: cyc_beam
  } do
    for step_form <- ["{:repeat, [{:call, :inc}]}", "{:loop, [{:call, :inc}]}"] do
      {:ok, grow_spec} =
        Spec.parse_string("""
        %{
          module: :cyc_counter,
          init: :grow,
          clients: [
            c1: [#{step_form}],
            c2: [#{step_form}]
          ],
          invariant: fn s -> s.n >= 0 end
        }
        """)

      for mode <- [:auto, :symmetry, :por, :none] do
        assert {:error, msg} =
                 Beam.check_spec([cyc_beam], grow_spec, reduction: mode, max_states: 25)

        assert msg =~ "more than 25 reachable states"
        assert msg =~ "not acceptance"
      end

      assert {:error, fuel_msg} =
               Beam.check_spec([cyc_beam], grow_spec, fuel: 20, max_states: 100)

      assert fuel_msg =~ "out of fuel"
    end
  end

  # -- Symmetry reduction on identical clients & differential comparison -------

  test "symmetry reduction collapses identical clients dramatically while matching unreduced verdicts",
       %{clamp_beam: clamp_beam} do
    # 4 identical bounded clients taking and putting stock (capacity 2)
    {:ok, four_ok_spec} =
      Spec.parse_string("""
      %{
        module: :bounded_stock,
        init: 2,
        clients: [
          c1: [{:call, :take}, {:call, :put}],
          c2: [{:call, :take}, {:call, :put}],
          c3: [{:call, :take}, {:call, :put}],
          c4: [{:call, :take}, {:call, :put}]
        ],
        invariant: fn s -> s.stock >= 0 and s.stock <= 2 end,
        ensures: fn s -> s.stock == 2 end
      }
      """)

    {:ok, r_auto} = Beam.check_spec([clamp_beam], four_ok_spec, reduction: :auto)
    {:ok, r_sym} = Beam.check_spec([clamp_beam], four_ok_spec, reduction: :symmetry)
    {:ok, r_por} = Beam.check_spec([clamp_beam], four_ok_spec, reduction: :por)
    {:ok, r_none} = Beam.check_spec([clamp_beam], four_ok_spec, reduction: :none)

    assert r_auto.reduction == :symmetry_por
    assert r_sym.reduction == :symmetry
    assert r_por.reduction == :por
    assert r_none.reduction == :none

    assert r_sym.states < r_none.states
    assert r_por.states < r_none.states
    assert r_auto.states < r_sym.states
    assert r_auto.states < r_por.states
    # 4 identical clients should shrink by well over 5x under symmetry + POR
    assert r_auto.states * 5 < r_none.states

    # 3 identical unbounded clients with a check-then-act race bug
    {:ok, race_spec} =
      Spec.parse_string("""
      %{
        module: :bounded_stock,
        init: 1,
        clients: [
          c1: [{:repeat, [{:call, :avail}, {:if_reply, true, [{:call, :unsafe_take}], []}]}],
          c2: [{:repeat, [{:call, :avail}, {:if_reply, true, [{:call, :unsafe_take}], []}]}],
          c3: [{:repeat, [{:call, :avail}, {:if_reply, true, [{:call, :unsafe_take}], []}]}]
        ],
        invariant: fn s -> s.stock >= 0 end
      }
      """)

    for mode <- [:auto, :symmetry, :por, :none] do
      assert {:violation, v} = Beam.check_spec([clamp_beam], race_spec, reduction: mode)
      assert v.reason == "invariant failed: s.stock >= 0"
      assert v.final_state == %{stock: -1, cap: 1}
      assert_concrete_replayable!(:bounded_stock, race_spec, v)
    end
  end

  # -- Observable client identity: MUST fall back and NEVER falsely merge ------

  test "clients whose identity is observable through From PID fall back to full exploration and preserve violations",
       %{from_lease_beam: from_lease_beam} do
    # Buggy lease server: c2 steals c1's lease (only possible when two DISTINCT caller PIDs run!)
    {:ok, bug_spec} =
      Spec.parse_string("""
      %{
        module: :from_lease,
        init: :mode_bug,
        clients: [
          c1: [{:call, :acquire}, {:call, :release, expect: :released}],
          c2: [{:call, :acquire}, {:call, :release, expect: :released}]
        ]
      }
      """)

    assert {:violation, v_auto} = Beam.check_spec([from_lease_beam], bug_spec, reduction: :auto)
    assert {:violation, v_none} = Beam.check_spec([from_lease_beam], bug_spec, reduction: :none)
    assert v_auto.reduction == :none
    assert v_auto.states == v_none.states
    assert v_auto.transitions == v_none.transitions
    assert v_auto.reason =~ "reply mismatch"

    # Passing lease server with From PID: symmetry must fall back (:none), identical counts to unreduced!
    {:ok, ok_spec} =
      Spec.parse_string("""
      %{
        module: :from_lease,
        init: :mode_ok,
        clients: [
          c1: [{:repeat, [{:call, :acquire}, {:if_reply, :granted, [{:call, :release, expect: :released}], []}]}],
          c2: [{:repeat, [{:call, :acquire}, {:if_reply, :granted, [{:call, :release, expect: :released}], []}]}]
        ],
        invariant: fn s -> s.owner == :none or is_pid(s.owner) end,
        ensures: fn s -> s.owner == :none end
      }
      """)

    assert {:ok, r_auto} = Beam.check_spec([from_lease_beam], ok_spec, reduction: :auto)
    assert {:ok, r_none} = Beam.check_spec([from_lease_beam], ok_spec, reduction: :none)
    assert r_auto.reduction == :none
    assert r_auto.states == r_none.states
    assert r_auto.transitions == r_none.transitions
  end

  test "clients observed via monitors on From PID or exit_signal fall back to full exploration",
       %{
         monitor_lease_beam: monitor_lease_beam,
         trap_exit_beam: trap_exit_beam
       } do
    # A. Monitor on From PID
    {:ok, mon_spec} =
      Spec.parse_string("""
      %{
        module: Muro.BeamUnboundedTest.MonitorLease,
        init: :ok,
        clients: [
          c1: [{:call, :claim}, :crash],
          c2: [{:call, :claim}, :crash]
        ],
        invariant: fn s -> s.downs <= 2 end,
        ensures: fn s -> s.owner == nil end
      }
      """)

    assert {:ok, rm_auto} = Beam.check_spec([monitor_lease_beam], mon_spec, reduction: :auto)
    assert {:ok, rm_none} = Beam.check_spec([monitor_lease_beam], mon_spec, reduction: :none)
    assert rm_auto.reduction == :none
    assert rm_auto.states == rm_none.states

    # B. exit_signal exposes client PID to trap_exit server (2 distinct senders -> length(senders) == 2!)
    {:ok, sig_spec} =
      Spec.parse_string("""
      %{
        module: Muro.BeamUnboundedTest.TrapExitWatcher,
        init: :ok,
        clients: [
          c1: [{:exit_signal, :ping}],
          c2: [{:exit_signal, :ping}]
        ],
        invariant: fn s -> length(s.senders) < 2 end
      }
      """)

    assert {:violation, vs_auto} = Beam.check_spec([trap_exit_beam], sig_spec, reduction: :auto)
    assert {:violation, vs_none} = Beam.check_spec([trap_exit_beam], sig_spec, reduction: :none)
    assert vs_auto.reduction == :none
    assert vs_auto.states == vs_none.states
    assert vs_auto.reason == "invariant failed: length(s.senders) < 2"
  end

  # -- Similar-looking but distinguishable clients -----------------------------

  test "clients with similar messages but different expect, target server, or follow-up steps are never merged",
       %{cyc_beam: cyc_beam, world_bounded_beam: world_bounded_beam} do
    # 1. Same call message, different expect pattern (c2's expect fails!)
    {:ok, diff_expect} =
      Spec.parse_string("""
      %{
        module: :cyc_counter,
        init: :mod4,
        clients: [
          c1: [{:call, :get, expect: 0}],
          c2: [{:call, :get, expect: 99}]
        ]
      }
      """)

    for mode <- [:auto, :symmetry, :por, :none] do
      assert {:violation, v} = Beam.check_spec([cyc_beam], diff_expect, reduction: mode)
      assert v.reason =~ "reply mismatch for client c2"
      assert_concrete_replayable!(:cyc_counter, diff_expect, v)
    end

    # 2. Same call message in multi-server World, different target servers (:a safe, :b crashes on :boom or different init)
    {:ok, diff_server} =
      Spec.parse_string("""
      %{
        servers: [
          a: %{module: Muro.BeamUnboundedTest.WorldBounded, init: 0},
          b: %{module: Muro.BeamUnboundedTest.WorldBounded, init: 2}
        ],
        clients: [
          c1: [{:call, :a, :inc, expect: 1}],
          c2: [{:call, :b, :inc, expect: 1}]
        ]
      }
      """)

    for mode <- [:auto, :symmetry, :none] do
      assert {:violation, v} =
               Beam.check_spec([world_bounded_beam], diff_server, reduction: mode)

      assert v.reason =~ "reply mismatch for client c2"
      assert v.reason =~ "got 0"
    end

    # 3. Identical first step, different second step
    {:ok, diff_tail} =
      Spec.parse_string("""
      %{
        module: :cyc_counter,
        init: :mod4,
        clients: [
          c1: [{:call, :inc}, {:call, :dec}],
          c2: [{:call, :inc}, {:call, :inc}]
        ],
        invariant: fn s -> s.n < 3 end
      }
      """)

    for mode <- [:auto, :symmetry, :por, :none] do
      assert {:violation, v} = Beam.check_spec([cyc_beam], diff_tail, reduction: mode)
      assert v.reason == "invariant failed: s.n < 3"
      assert_concrete_replayable!(:cyc_counter, diff_tail, v)
    end
  end

  # -- World symmetry reduction with unbounded turns ---------------------------

  test "World explorer applies sound symmetry reduction for identical clients without From and supports unbounded turns",
       %{world_bounded_beam: world_bounded_beam} do
    {:ok, world_sym_spec} =
      Spec.parse_string("""
      %{
        servers: [
          s1: %{module: Muro.BeamUnboundedTest.WorldBounded, init: 0}
        ],
        clients: [
          c1: [{:repeat, [{:call, :s1, :inc}]}],
          c2: [{:repeat, [{:call, :s1, :inc}]}],
          c3: [{:repeat, [{:call, :s1, :inc}]}]
        ],
        invariant: fn st -> st.s1.n >= 0 and st.s1.n <= 2 end,
        ensures: fn st -> st.s1.n >= 0 and st.s1.n <= 2 end
      }
      """)

    assert {:ok, rw_auto} =
             Beam.check_spec([world_bounded_beam], world_sym_spec, reduction: :auto)

    assert {:ok, rw_none} =
             Beam.check_spec([world_bounded_beam], world_sym_spec, reduction: :none)

    assert rw_auto.reduction == :symmetry
    assert rw_none.reduction == :none
    assert rw_auto.states < rw_none.states
    assert Explorer.format_ok(rw_auto) =~ "(symmetry-reduced)"
    refute Explorer.format_ok(rw_none) =~ "reduced"

    # Also verify World detects a violation with identical clients under symmetry reduction
    {:ok, world_bug_spec} =
      Spec.parse_string("""
      %{
        servers: [
          s1: %{module: Muro.BeamUnboundedTest.WorldBounded, init: 0}
        ],
        clients: [
          c1: [{:repeat, [{:call, :s1, :inc}]}],
          c2: [{:repeat, [{:call, :s1, :inc}]}]
        ],
        invariant: fn st -> st.s1.n < 2 end
      }
      """)

    assert {:violation, vb_auto} =
             Beam.check_spec([world_bounded_beam], world_bug_spec, reduction: :auto)

    assert {:violation, vb_none} =
             Beam.check_spec([world_bounded_beam], world_bug_spec, reduction: :none)

    assert vb_auto.reason == vb_none.reason
    assert vb_auto.final_state == %{s1: %{n: 2}}

    # World infinite growing state hits --max-states (never acceptance)
    {:ok, world_grow_spec} =
      Spec.parse_string("""
      %{
        servers: [
          s1: %{module: Muro.BeamUnboundedTest.WorldBounded, init: 0}
        ],
        clients: [
          c1: [{:loop, [{:call, :s1, :grow}]}],
          c2: [{:loop, [{:call, :s1, :grow}]}]
        ],
        invariant: fn st -> st.s1.n >= 0 end
      }
      """)

    for mode <- [:auto, :none] do
      assert {:error, msg} =
               Beam.check_spec([world_bounded_beam], world_grow_spec,
                 reduction: mode,
                 max_states: 25
               )

      assert msg =~ "more than 25 reachable states"
      assert msg =~ "not acceptance"
    end
  end

  test "opaque PID/ref literals in parsed specs trigger symmetry fallback", _ctx do
    books = %{s1: %{uses_from?: false}}

    cases = [
      {"init pid",
       """
       %{
         module: :m,
         init: {:muro_pid, {:client, :c1}},
         clients: [
           c1: [{:call, :inc}],
           c2: [{:call, :inc}]
         ]
       }
       """},
      {"init ref",
       """
       %{
         module: :m,
         init: {:muro_ref, 1},
         clients: [
           c1: [{:call, :inc}],
           c2: [{:call, :inc}]
         ]
       }
       """},
      {"servers init pid",
       """
       %{
         servers: [
           s1: %{module: :m, init: {:muro_pid, {:client, :c1}}}
         ],
         clients: [
           c1: [{:call, :s1, :inc}],
           c2: [{:call, :s1, :inc}]
         ]
       }
       """},
      {"call message pid",
       """
       %{
         module: :m,
         init: 0,
         clients: [
           c1: [{:call, {:owner, {:muro_pid, {:client, :c1}}}}],
           c2: [{:call, {:owner, {:muro_pid, {:client, :c1}}}}]
         ]
       }
       """},
      {"cast message ref",
       """
       %{
         module: :m,
         init: 0,
         clients: [
           c1: [{:cast, {:muro_ref, 1}}],
           c2: [{:cast, {:muro_ref, 1}}]
         ]
       }
       """},
      {"expect pid",
       """
       %{
         module: :m,
         init: 0,
         clients: [
           c1: [{:call, :get, expect: {:ok, {:muro_pid, {:client, :c1}}}}],
           c2: [{:call, :get, expect: {:ok, {:muro_pid, {:client, :c1}}}}]
         ]
       }
       """},
      {"expect ref",
       """
       %{
         module: :m,
         init: 0,
         clients: [
           c1: [{:call, :get, expect: {:muro_ref, 1}}],
           c2: [{:call, :get, expect: {:muro_ref, 1}}]
         ]
       }
       """},
      {"expect_exit ref",
       """
       %{
         module: :m,
         init: 0,
         clients: [
           c1: [{:call, :get, expect_exit: {:muro_ref, 1}}],
           c2: [{:call, :get, expect_exit: {:muro_ref, 1}}]
         ]
       }
       """},
      {"if_reply pid",
       """
       %{
         module: :m,
         init: 0,
         clients: [
           c1: [{:call, :get}, {:if_reply, {:muro_pid, {:client, :c1}}, [{:call, :inc}], []}],
           c2: [{:call, :get}, {:if_reply, {:muro_pid, {:client, :c1}}, [{:call, :inc}], []}]
         ]
       }
       """},
      {"if_reply ref",
       """
       %{
         module: :m,
         init: 0,
         clients: [
           c1: [{:call, :get}, {:if_reply, {:ok, {:muro_ref, 1}}, [{:call, :inc}], []}],
           c2: [{:call, :get}, {:if_reply, {:ok, {:muro_ref, 1}}, [{:call, :inc}], []}]
         ]
       }
       """},
      {"case_reply ref",
       """
       %{
         module: :m,
         init: 0,
         clients: [
           c1: [{:call, :get}, {:case_reply, [{{:muro_ref, 1}, [{:call, :inc}]}, {:_, []}]}],
           c2: [{:call, :get}, {:case_reply, [{{:muro_ref, 1}, [{:call, :inc}]}, {:_, []}]}]
         ]
       }
       """},
      {"invariant pid",
       """
       %{
         module: :m,
         init: 0,
         clients: [
           c1: [{:call, :inc}],
           c2: [{:call, :inc}]
         ],
         invariant: fn s -> s != {:muro_pid, {:client, :c1}} end
       }
       """},
      {"invariant ref",
       """
       %{
         module: :m,
         init: 0,
         clients: [
           c1: [{:call, :inc}],
           c2: [{:call, :inc}]
         ],
         invariant: fn s -> s != {:muro_ref, 1} end
       }
       """},
      {"ensures pid",
       """
       %{
         module: :m,
         init: 0,
         clients: [
           c1: [{:call, :inc}],
           c2: [{:call, :inc}]
         ],
         ensures: fn s -> s != {:muro_pid, {:client, :c1}} end
       }
       """},
      {"ensures ref",
       """
       %{
         module: :m,
         init: 0,
         clients: [
           c1: [{:call, :inc}],
           c2: [{:call, :inc}]
         ],
         ensures: fn s -> s != {:muro_ref, 1} end
       }
       """},
      {"upgrade invariant ref",
       """
       %{
         module: :m,
         init: 0,
         clients: [
           c1: [{:call, :inc}],
           c2: [{:call, :inc}]
         ],
         upgrade: %{
           module: :m2,
           invariant: fn s -> s != {:muro_ref, 1} end
         }
       }
       """},
      {"upgrade ensures pid",
       """
       %{
         module: :m,
         init: 0,
         clients: [
           c1: [{:call, :inc}],
           c2: [{:call, :inc}]
         ],
         upgrade: %{
           module: :m2,
           ensures: fn s -> s != {:muro_pid, {:client, :c1}} end
         }
       }
       """},
      {"upgrade migrates ref",
       """
       %{
         module: :m,
         init: 0,
         clients: [
           c1: [{:call, :inc}],
           c2: [{:call, :inc}]
         ],
         upgrade: %{
           module: :m2,
           migrates: fn _old, new -> new != {:muro_ref, 1} end
         }
       }
       """}
    ]

    for {label, src} <- cases do
      {:ok, spec} = Spec.parse_string(src, label)
      res = Reduction.client_symmetry_groups(spec, books)

      assert res == %{groups: [], active?: false, fallback: :opaque_literal},
             "expected :opaque_literal fallback for #{label}, got #{inspect(res)}"
    end

    # Raw opaque tuples remain supported if present directly in spec terms.
    raw_spec = %{
      init: {:muro_pid, :c1},
      clients: [
        %{name: :c1, steps: [{:call, :inc, %{}}]},
        %{name: :c2, steps: [{:call, :inc, %{}}]}
      ]
    }

    assert %{groups: [], active?: false, fallback: :opaque_literal} =
             Reduction.client_symmetry_groups(raw_spec, books)

    # Ordinary 2-tuples in parsed patterns and predicates do not trigger fallback.
    {:ok, plain_spec} =
      Spec.parse_string("""
      %{
        module: :m,
        init: {:ok, 0},
        clients: [
          c1: [{:call, {:inc, 1}, expect: {:ok, 1}}, {:if_reply, {:ok, 1}, [{:call, :done}], []}],
          c2: [{:call, {:inc, 1}, expect: {:ok, 1}}, {:if_reply, {:ok, 1}, [{:call, :done}], []}]
        ],
        invariant: fn s -> s != {:error, :bad} end,
        ensures: fn s -> s == {:ok, 2} end
      }
      """)

    assert %{groups: [[0, 1]], active?: true, fallback: nil} =
             Reduction.client_symmetry_groups(plain_spec, books)
  end

  test "violation reports preserve reduction stats when symmetry pruned on the failing configuration",
       %{up_v1_beam: v1, up_v2_ok_beam: v2_ok, world_init_boom_beam: world_init_boom_beam} do
    # Explorer: expand_clients prunes symmetric ready clients at depth 0, then expand_upgrade fails.
    {:ok, exp_spec} =
      Spec.parse_string("""
      %{
        module: Muro.BeamUnboundedTest.UpV1,
        init: 0,
        clients: [
          c1: [{:call, :inc}],
          c2: [{:call, :inc}]
        ],
        upgrade: %{
          module: Muro.BeamUnboundedTest.UpV2Ok,
          invariant: fn s -> s.v == 99 end
        }
      }
      """)

    assert {:violation, ve} = Beam.check_spec([v1], exp_spec, to: v2_ok, reduction: :auto)
    assert ve.reduction == :symmetry

    # World: expand_clients prunes symmetric ready clients at depth 0, then expand_servers fails.
    {:ok, srv_spec} =
      Spec.parse_string("""
      %{
        servers: [
          s1: %{module: Muro.BeamUnboundedTest.WorldInitBoom, init: :cast_boom}
        ],
        clients: [
          c1: [{:call, :s1, :inc}],
          c2: [{:call, :s1, :inc}]
        ],
        invariant: fn st -> st.s1.n >= 0 end
      }
      """)

    assert {:violation, vs} =
             Beam.check_spec([world_init_boom_beam], srv_spec, reduction: :auto)

    assert vs.reduction == :symmetry
  end

  test "hot upgrade mode uses symmetry reduction while keeping POR disabled for mid-flight upgrades",
       %{up_v1_beam: v1, up_v2_ok_beam: v2_ok, up_v2_bug_beam: v2_bug} do
    {:ok, spec} =
      Spec.parse_string("""
      %{
        module: Muro.BeamUnboundedTest.UpV1,
        init: 0,
        clients: [
          c1: [{:call, :inc}],
          c2: [{:call, :inc}],
          c3: [{:call, :inc}]
        ],
        invariant: fn n -> n >= 0 end,
        ensures: fn n -> n == 3 end,
        upgrade: %{
          module: Muro.BeamUnboundedTest.UpV2Ok,
          invariant: fn s -> s.n >= 0 and s.v == 2 end,
          ensures: fn s -> s.n == 3 and s.v == 2 end
        }
      }
      """)

    assert {:ok, r_auto} = Beam.check_spec([v1], spec, to: v2_ok, reduction: :auto)
    assert {:ok, r_none} = Beam.check_spec([v1], spec, to: v2_ok, reduction: :none)
    assert r_auto.reduction == :symmetry
    assert r_none.reduction == :none
    assert r_auto.states < r_none.states

    {:ok, bug_spec} =
      Spec.parse_string("""
      %{
        module: Muro.BeamUnboundedTest.UpV1,
        init: 0,
        clients: [
          c1: [{:call, :inc}],
          c2: [{:call, :inc}]
        ],
        invariant: fn n -> n >= 0 end,
        ensures: fn n -> n == 2 end,
        upgrade: %{
          module: Muro.BeamUnboundedTest.UpV2Bug,
          invariant: fn s -> s.n >= 0 and s.v == 2 end,
          ensures: fn s -> s.n == 2 and s.v == 2 end
        }
      }
      """)

    assert {:violation, v_auto} = Beam.check_spec([v1], bug_spec, to: v2_bug, reduction: :auto)
    assert {:violation, v_none} = Beam.check_spec([v1], bug_spec, to: v2_bug, reduction: :none)
    assert v_auto.reason == v_none.reason
    assert v_auto.reason =~ "ensures failed"
  end

  # -- CLI --reduction flag tests ---------------------------------------------

  test "CLI --reduction flag supports auto, symmetry, por, none and rejects invalid values", %{
    cyc_beam: cyc_beam,
    tmp: tmp
  } do
    spec_path = Path.join(tmp, "cli_sym.exs")

    File.write!(spec_path, """
    %{
      module: :cyc_counter,
      init: :mod4,
      clients: [
        c1: [{:call, :inc}],
        c2: [{:call, :inc}]
      ],
      invariant: fn s -> s.n >= 0 and s.n <= 3 end,
      ensures: fn s -> s.n == 2 end
    }
    """)

    for {flag, expected_substr} <- [
          {"auto", "(symmetry and partial-order reduced)"},
          {"symmetry", "(symmetry-reduced)"},
          {"por", "(partial-order-reduced)"},
          {"none", "reachable states, 12 transitions\n"}
        ] do
      assert {:ok, out, ""} =
               Muro.CLI.Lower.run([
                 "--from",
                 "beam",
                 cyc_beam,
                 "--spec",
                 spec_path,
                 "--reduction",
                 flag
               ])

      assert out =~ expected_substr
    end

    assert {:raise, "", msg} =
             Muro.CLI.Lower.run([
               "--from",
               "beam",
               cyc_beam,
               "--spec",
               spec_path,
               "--reduction",
               "bogus"
             ])

    assert msg =~ "--reduction must be auto, symmetry, por, or none"

    assert {:ok, :auto} = Reduction.parse_mode(:auto)
    assert {:ok, :none} = Reduction.parse_mode(:none)
  end
end
