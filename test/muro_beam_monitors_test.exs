defmodule Muro.BeamMonitorsTest do
  use ExUnit.Case, async: false

  alias Muro.{Check, Parser}
  alias Muro.Beam
  alias Muro.Beam.{Explorer, Lower, Reader, Spec}

  setup do
    tmp =
      Path.join(
        System.tmp_dir!(),
        "muro_beam_monitors_#{System.unique_integer([:positive])}"
      )

    File.mkdir_p!(tmp)

    on_exit(fn -> File.rm_rf!(tmp) end)
    {:ok, tmp: tmp}
  end

  defp compile_erl(tmp, mod_name, src) do
    erl = Path.join(tmp, "#{mod_name}.erl")
    File.write!(erl, src)

    {:ok, mod} =
      :compile.file(String.to_charlist(erl), [
        :debug_info,
        {:outdir, String.to_charlist(tmp)},
        :return_errors
      ])

    {mod, Path.join(tmp, "#{mod}.beam")}
  end

  defp compile_ex(tmp, filename, src) do
    ex = Path.join(tmp, filename)
    File.write!(ex, src)

    prev = Code.get_compiler_option(:debug_info)
    Code.put_compiler_option(:debug_info, true)

    {:ok, mods, _} =
      try do
        Kernel.ParallelCompiler.compile_to_path([ex], tmp, return_diagnostics: true)
      after
        Code.put_compiler_option(:debug_info, prev)
      end

    on_exit(fn ->
      for m <- mods do
        :code.purge(m)
        :code.delete(m)
      end
    end)

    for m <- mods, into: %{} do
      {m, Path.join(tmp, "#{Atom.to_string(m)}.beam")}
    end
  end

  defp load_erl_mod(beam_path, mod) do
    bin = File.read!(beam_path)
    {:module, ^mod} = :code.load_binary(mod, String.to_charlist(beam_path), bin)

    on_exit(fn ->
      :code.purge(mod)
      :code.delete(mod)
    end)

    mod
  end

  defp check_src(beams, spec_src, label) do
    {:ok, spec} = Spec.parse_string(spec_src, label)
    Beam.check_spec(beams, spec)
  end

  # -- 1. Monitors, From, and client crashes (Erlang & Elixir) ----------------

  test "Erlang lease server: buggy version leaks lock on client crash; fixed version passes and agrees with BEAM VM",
       %{tmp: tmp} do
    # Buggy server tracks owner PID from From but forgets to monitor the caller.
    {_mod_bug, bug_beam} =
      compile_erl(
        tmp,
        "erl_lease_bug",
        ~S"""
        -module(erl_lease_bug).
        -behaviour(gen_server).
        -export([init/1, handle_call/3, handle_cast/2, handle_info/2]).

        init(_) -> {ok, #{owner => none}}.

        handle_call(acquire, {Pid, _Tag}, #{owner := none} = S) ->
            {reply, ok, S#{owner := Pid}};
        handle_call(acquire, _From, S) ->
            {reply, busy, S};
        handle_call(release, {Pid, _Tag}, #{owner := Pid} = S) ->
            {reply, ok, S#{owner := none}};
        handle_call(release, _From, S) ->
            {reply, not_owner, S};
        handle_call(owner, _From, #{owner := O} = S) ->
            {reply, O, S}.

        handle_cast(_Msg, S) -> {noreply, S}.
        handle_info(_Msg, S) -> {noreply, S}.
        """
      )

    # Fixed server monitors caller PID on acquire, demonitors with [:flush] on
    # release, and releases on matching DOWN (both crash and normal exit).
    {mod_ok, ok_beam} =
      compile_erl(
        tmp,
        "erl_lease_ok",
        ~S"""
        -module(erl_lease_ok).
        -behaviour(gen_server).
        -export([init/1, handle_call/3, handle_cast/2, handle_info/2]).

        init(_) -> {ok, #{owner => none, ref => none}}.

        handle_call(acquire, {Pid, _Tag}, #{owner := none} = S) ->
            Ref = erlang:monitor(process, Pid),
            {reply, ok, S#{owner := Pid, ref := Ref}};
        handle_call(acquire, _From, S) ->
            {reply, busy, S};
        handle_call(release, {Pid, _Tag}, #{owner := Pid, ref := Ref} = S) ->
            erlang:demonitor(Ref, [flush]),
            {reply, ok, S#{owner := none, ref := none}};
        handle_call(release, _From, S) ->
            {reply, not_owner, S};
        handle_call(owner, _From, #{owner := O} = S) ->
            {reply, O, S}.

        handle_cast(_Msg, S) -> {noreply, S}.

        handle_info({'DOWN', Ref, process, Pid, _Reason}, #{owner := Pid, ref := Ref} = S) ->
            {noreply, S#{owner := none, ref := none}};
        handle_info({'DOWN', _Ref, process, _Pid, _Reason}, S) ->
            {noreply, S}.
        """
      )

    spec = """
    %{
      init: :ok,
      clients: [
        c1: [
          {:call, :acquire},
          {:case_reply, [
            {:ok, [{:branch, [{:call, :release, expect: :ok}], [{:branch, [{:crash, :boom}], [:exit]}]}]},
            {:busy, []}
          ]}
        ],
        c2: [
          {:call, :acquire},
          {:case_reply, [
            {:ok, [{:call, :release, expect: :ok}]},
            {:busy, []}
          ]}
        ]
      ],
      invariant: fn s -> s.owner == :none or is_pid(s.owner) end,
      ensures: fn s -> s.owner == :none end
    }
    """

    assert {:violation, v} = check_src([bug_beam], spec, "erl_lease_bug.exs")
    assert v.reason == "ensures failed: s.owner == :none"
    trace = Explorer.format_violation(v)
    assert trace =~ "erl_lease_bug.erl:7"
    assert trace =~ "c1 crash(:boom)" or trace =~ "c1 exit(:normal)"

    assert {:ok, report} = check_src([ok_beam], spec, "erl_lease_ok.exs")
    assert report.states > 0

    # Agreement check against real BEAM VM: client acquires and crashes,
    # server receives :DOWN and frees the lock for a second client.
    load_erl_mod(ok_beam, mod_ok)
    {:ok, srv} = :gen_server.start(mod_ok, :ok, [])
    on_exit(fn -> if Process.alive?(srv), do: :gen_server.stop(srv) end)

    parent = self()

    holder =
      spawn(fn ->
        :ok = :gen_server.call(srv, :acquire)
        send(parent, :acquired)

        receive do
          :die -> exit(:boom)
        end
      end)

    assert_receive :acquired
    assert :busy == :gen_server.call(srv, :acquire)
    mref = Process.monitor(holder)
    send(holder, :die)
    assert_receive {:DOWN, ^mref, :process, ^holder, :boom}
    # Give server a synchronous round-trip after DOWN arrives.
    assert :ok == :gen_server.call(srv, :acquire)
    assert :ok == :gen_server.call(srv, :release)
    assert :none == :gen_server.call(srv, :owner)
  end

  test "Elixir lease server with body From destructuring, elem(from, 0), and Process.monitor/demonitor passes and catches stale-ref bug",
       %{tmp: tmp} do
    mods =
      compile_ex(
        tmp,
        "ex_lease.ex",
        ~S"""
        defmodule Muro.BeamMonitorsTest.ExLeaseOk do
          use GenServer

          @impl true
          def init(_), do: {:ok, %{owner: nil, ref: nil}}

          @impl true
          def handle_call(:acquire, from, %{owner: nil} = s) do
            {pid, _} = from
            ref = Process.monitor(pid)
            {:reply, :ok, %{s | owner: pid, ref: ref}}
          end

          def handle_call(:acquire, _from, s), do: {:reply, :busy, s}

          def handle_call(:release, from, %{owner: owner, ref: ref} = s) do
            pid = elem(from, 0)

            if pid == owner do
              Process.demonitor(ref, [:flush])
              {:reply, :ok, %{s | owner: nil, ref: nil}}
            else
              {:reply, :not_owner, s}
            end
          end

          @impl true
          def handle_info({:DOWN, ref, :process, pid, _reason}, %{owner: pid, ref: ref} = s) do
            {:noreply, %{s | owner: nil, ref: nil}}
          end

          def handle_info({:DOWN, _ref, :process, _pid, _reason}, s) do
            {:noreply, s}
          end
        end

        defmodule Muro.BeamMonitorsTest.ExLeaseBug do
          use GenServer

          @impl true
          def init(_), do: {:ok, %{owner: nil, ref: nil}}

          @impl true
          def handle_call(:acquire, {pid, _}, %{owner: nil} = s) do
            ref = Process.monitor(pid)
            {:reply, :ok, %{s | owner: pid, ref: ref}}
          end

          def handle_call(:acquire, _from, s), do: {:reply, :busy, s}

          # Bug: forgets to demonitor on release, and handle_info ignores ref so
          # a late crash from c1 steals c2's active lease!
          def handle_call(:release, {pid, _}, %{owner: pid} = s) do
            {:reply, :ok, %{s | owner: nil, ref: nil}}
          end

          def handle_call(:release, _from, s), do: {:reply, :not_owner, s}

          @impl true
          def handle_info({:DOWN, _ref, :process, _pid, _reason}, s) do
            {:noreply, %{s | owner: nil, ref: nil}}
          end
        end
        """
      )

    ok_beam = mods[Muro.BeamMonitorsTest.ExLeaseOk]
    bug_beam = mods[Muro.BeamMonitorsTest.ExLeaseBug]

    spec = """
    %{
      init: :ok,
      clients: [
        c1: [
          {:call, :acquire},
          {:case_reply, [
            {:ok, [{:call, :release, expect: :ok}, {:crash, :late_crash}]},
            {:busy, []}
          ]}
        ],
        c2: [
          {:call, :acquire},
          {:case_reply, [
            {:ok, [{:call, :release, expect: :ok}]},
            {:busy, []}
          ]}
        ]
      ],
      invariant: fn s ->
        (s.owner == nil and s.ref == nil) or (is_pid(s.owner) and is_reference(s.ref))
      end,
      ensures: fn s -> s.owner == nil and s.ref == nil end
    }
    """

    # Buggy server: c1 releases, c2 acquires, then c1 crashes and wipes c2's lease,
    # causing c2's release to return :not_owner instead of :ok!
    assert {:violation, v} = check_src([bug_beam], spec, "ex_lease_bug.exs")
    assert v.reason =~ "reply mismatch for client c2: expected :ok, got :not_owner"
    trace = Explorer.format_violation(v)
    assert trace =~ "ex_lease.ex:"
    assert trace =~ "c1 crash(:late_crash)"

    # Fixed server passes cleanly.
    assert {:ok, _report} = check_src([ok_beam], spec, "ex_lease_ok.exs")

    # Live BEAM VM agreement for ExLeaseOk.
    {:ok, srv} = GenServer.start(Muro.BeamMonitorsTest.ExLeaseOk, :ok)
    on_exit(fn -> if Process.alive?(srv), do: GenServer.stop(srv) end)

    parent = self()

    c1 =
      spawn(fn ->
        :ok = GenServer.call(srv, :acquire)
        :ok = GenServer.call(srv, :release)
        send(parent, :c1_released)

        receive do
          :crash -> exit(:late_crash)
        end
      end)

    assert_receive :c1_released
    assert :ok == GenServer.call(srv, :acquire)
    mref = Process.monitor(c1)
    send(c1, :crash)
    assert_receive {:DOWN, ^mref, :process, ^c1, :late_crash}
    assert :ok == GenServer.call(srv, :release)
  end

  # -- 2. Monitor edge cases (dead proc, reg name, self, double, demonitor) ---

  test "monitoring dead process, registered name, self, double monitor, and demonitor options match OTP",
       %{tmp: tmp} do
    {mod, beam} =
      compile_erl(
        tmp,
        "erl_mon_edges",
        ~S"""
        -module(erl_mon_edges).
        -behaviour(gen_server).
        -export([init/1, handle_call/3, handle_cast/2, handle_info/2]).

        init(Mode) -> {ok, #{mode => Mode, saved => none, refs => [], downs => []}}.

        handle_call(save_caller, {Pid, _Tag}, S) ->
            {reply, ok, S#{saved := Pid}};
        handle_call(monitor_saved, _From, #{saved := none} = S) ->
            {reply, none, S};
        handle_call(monitor_saved, _From, #{saved := Pid} = S) ->
            Ref = erlang:monitor(process, Pid),
            {reply, Ref, S#{refs := [Ref | maps:get(refs, S)]}};
        handle_call({monitor_name, Name}, _From, S) ->
            Ref = erlang:monitor(process, Name),
            {reply, Ref, S};
        handle_call(monitor_self, _From, S) ->
            Ref = erlang:monitor(process, self()),
            Info = erlang:demonitor(Ref, [info]),
            {reply, {is_reference(Ref), Info}, S};
        handle_call(double_monitor_saved, _From, #{saved := none} = S) ->
            {reply, none, S};
        handle_call(double_monitor_saved, _From, #{saved := Pid} = S) ->
            R1 = erlang:monitor(process, Pid),
            R2 = erlang:monitor(process, Pid),
            Distinct = R1 =/= R2,
            {reply, Distinct, S#{refs := [R1, R2]}};
        handle_call({demonitor_first, Opts}, _From, #{refs := [R1 | Rest]} = S) ->
            Res = erlang:demonitor(R1, Opts),
            {reply, Res, S#{refs := Rest}};
        handle_call(demonitor_one_arg, _From, #{refs := []} = S) ->
            {reply, none, S};
        handle_call(demonitor_one_arg, _From, #{refs := [R1 | Rest]} = S) ->
            Res = erlang:demonitor(R1),
            {reply, Res, S#{refs := Rest}};
        handle_call(downs, _From, #{downs := Ds} = S) ->
            {reply, Ds, S};
        handle_call(stop_me, _From, S) ->
            {stop, shutdown, ok, S}.

        handle_cast(_Msg, S) -> {noreply, S}.

        handle_info({'DOWN', _Ref, process, Obj, Reason}, #{downs := Ds} = S) ->
            {noreply, S#{downs := [{Obj, Reason} | Ds]}}.
        """
      )

    # A. Monitoring an already dead client PID immediately queues {:DOWN, ..., :noproc}.
    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 init: :dead_pid,
                 clients: [
                   c1: [{:call, :save_caller, expect: :ok}, {:crash, :gone}],
                   c2: [{:call, :monitor_saved}]
                 ],
                 ensures: fn s ->
                   case s.downs do
                     [] -> true
                     [{pid, :noproc}] -> is_pid(pid)
                     [{pid, :gone}] -> is_pid(pid)
                     _ -> false
                   end
                 end
               }
               """,
               "mon_dead_pid.exs"
             )

    # Confirm the dead-pid :noproc path is genuinely explored (not vacuously skipped).
    assert {:violation, v_noproc_mon} =
             check_src(
               [beam],
               """
               %{
                 init: :dead_pid,
                 clients: [
                   c1: [{:call, :save_caller, expect: :ok}, {:crash, :gone}],
                   c2: [{:call, :monitor_saved}]
                 ],
                 ensures: fn s ->
                   case s.downs do
                     [{_pid, :noproc}] -> false
                     _ -> true
                   end
                 end
               }
               """,
               "mon_dead_pid_reach.exs"
             )

    assert [{_pid, :noproc}] = v_noproc_mon.final_state.downs

    # B. Monitoring self returns a reference, demonitor([:info]) is false, no DOWN.
    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 init: :self,
                 clients: [c1: [{:call, :monitor_self, expect: {true, false}}]],
                 ensures: fn s -> s.downs == [] end
               }
               """,
               "mon_self.exs"
             )

    # C. Monitoring missing and stopped registered server names delivers {Name, :nonode@nohost}.
    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 servers: [
                   watcher: %{module: :erl_mon_edges, init: :reg},
                   worker: %{module: :erl_mon_edges, init: :work}
                 ],
                 clients: [
                   c1: [
                     {:call, :watcher, {:monitor_name, :missing_srv}},
                     {:call, :watcher, {:monitor_name, :worker}},
                     {:call, :worker, :stop_me, expect: :ok},
                     {:call, :watcher, {:monitor_name, :worker}}
                   ]
                 ],
                 ensures: fn st ->
                   st.watcher.downs == [
                     {{:worker, :nonode@nohost}, :noproc},
                     {{:worker, :nonode@nohost}, :shutdown},
                     {{:missing_srv, :nonode@nohost}, :noproc}
                   ]
                 end
               }
               """,
               "mon_reg_name.exs"
             )

    # D. Double monitor gives two distinct refs; demonitoring one still leaves the second active.
    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 init: :double,
                 clients: [
                   c1: [{:call, :save_caller, expect: :ok}, {:crash, :bye}],
                   c2: [
                     {:call, :double_monitor_saved},
                     {:case_reply, [
                       {true, [{:call, :demonitor_one_arg, expect: true}]},
                       {:none, []}
                     ]}
                   ]
                 ],
                 ensures: fn s ->
                   # Either c2 ran before save_caller (0 downs), or both fired before demonitor (2 downs),
                   # or one was demonitored in time (1 down).
                   length(s.downs) == 0 or length(s.downs) == 1 or length(s.downs) == 2
                 end
               }
               """,
               "mon_double.exs"
             )

    # Confirm that double monitor without demonitoring produces 2 distinct DOWNs!
    assert {:violation, v_double} =
             check_src(
               [beam],
               """
               %{
                 init: :double,
                 clients: [
                   c1: [{:call, :save_caller, expect: :ok}, {:crash, :bye}],
                   c2: [{:call, :double_monitor_saved}]
                 ],
                 ensures: fn s -> length(s.downs) < 2 end
               }
               """,
               "mon_double_two.exs"
             )

    assert length(v_double.final_state.downs) == 2

    # E. demonitor(Ref, [:info]) and [:flush, :info] on active vs already-fired monitor.
    {_dmod, dbeam} =
      compile_erl(
        tmp,
        "erl_demonitor_opts",
        ~S"""
        -module(erl_demonitor_opts).
        -behaviour(gen_server).
        -export([init/1, handle_call/3, handle_cast/2, handle_info/2]).

        init(_) -> {ok, #{ref => none, downs => 0}}.

        handle_call({watch, Target}, _From, S) ->
            Ref = erlang:monitor(process, Target),
            {reply, ok, S#{ref := Ref}};
        handle_call({unwatch, Opts}, _From, #{ref := Ref} = S) ->
            Res = erlang:demonitor(Ref, Opts),
            {reply, Res, S};
        handle_call(stop_me, _From, S) ->
            {stop, normal, ok, S}.

        handle_cast(_Msg, S) -> {noreply, S}.
        handle_info({'DOWN', _Ref, process, _Obj, _Reason}, #{downs := N} = S) ->
            {noreply, S#{downs := N + 1}}.
        """
      )

    # Active monitor: demonitor([:info]) returns true, no DOWN ever arrives.
    assert {:ok, _} =
             check_src(
               [dbeam],
               """
               %{
                 servers: [
                   w: %{module: :erl_demonitor_opts, init: :ok},
                   t: %{module: :erl_demonitor_opts, init: :ok}
                 ],
                 clients: [
                   c1: [
                     {:call, :w, {:watch, :t}, expect: :ok},
                     {:call, :w, {:unwatch, [:info]}, expect: true},
                     {:call, :t, :stop_me, expect: :ok}
                   ]
                 ],
                 ensures: fn st -> st.w.downs == 0 end
               }
               """,
               "demon_active_info.exs"
             )

    # Already-fired monitor: [:info] returns false and leaves DOWN in mailbox (downs == 1);
    # [:flush, :info] returns false and flushes DOWN if still in mailbox (downs in [0, 1]).
    assert {:ok, _} =
             check_src(
               [dbeam],
               """
               %{
                 servers: [
                   w: %{module: :erl_demonitor_opts, init: :ok},
                   t: %{module: :erl_demonitor_opts, init: :ok}
                 ],
                 clients: [
                   c1: [
                     {:call, :w, {:watch, :t}, expect: :ok},
                     {:call, :t, :stop_me, expect: :ok},
                     {:call, :w, {:unwatch, [:info]}, expect: false}
                   ]
                 ],
                 ensures: fn st -> st.w.downs == 1 end
               }
               """,
               "demon_fired_info.exs"
             )

    assert {:ok, _} =
             check_src(
               [dbeam],
               """
               %{
                 servers: [
                   w: %{module: :erl_demonitor_opts, init: :ok},
                   t: %{module: :erl_demonitor_opts, init: :ok}
                 ],
                 clients: [
                   c1: [
                     {:call, :w, {:watch, :t}, expect: :ok},
                     {:call, :t, :stop_me, expect: :ok},
                     {:call, :w, {:unwatch, [:flush, :info]}, expect: false}
                   ]
                 ],
                 ensures: fn st -> st.w.downs == 0 or st.w.downs == 1 end
               }
               """,
               "demon_fired_flush_info.exs"
             )

    # Live BEAM VM agreement on monitor(self), dead PID, and missing reg name.
    load_erl_mod(beam, mod)
    {:ok, srv} = :gen_server.start(mod, :vm, [])
    on_exit(fn -> if Process.alive?(srv), do: :gen_server.stop(srv) end)
    assert {true, false} == :gen_server.call(srv, :monitor_self)
    _ref = :gen_server.call(srv, {:monitor_name, :muro_definitely_missing_name_552})

    assert [{{:muro_definitely_missing_name_552, node()}, :noproc}] ==
             :gen_server.call(srv, :downs)
  end

  # -- 3. Links, unlink, trap_exit, and exit/1, exit/2 (Erlang & Elixir) ------

  @tag :capture_log
  test "links, double link + single unlink, trap_exit, and normal vs non-normal exits match OTP",
       %{tmp: tmp} do
    mods =
      compile_ex(
        tmp,
        "ex_links.ex",
        ~S"""
        defmodule Muro.BeamMonitorsTest.ExLinkSrv do
          use GenServer

          @impl true
          def init(trap) do
            prev = Process.flag(:trap_exit, trap)
            {:ok, %{trap: trap, prev_trap: prev, exits: [], saved: nil}}
          end

          @impl true
          def handle_call(:link_me, {pid, _}, s) do
            Process.link(pid)
            Process.link(pid)
            {:reply, :ok, %{s | saved: pid}}
          end

          def handle_call(:unlink_me, {pid, _}, s) do
            Process.unlink(pid)
            {:reply, :ok, s}
          end

          def handle_call(:link_saved, _from, %{saved: nil} = s) do
            {:reply, :none, s}
          end

          def handle_call(:link_saved, _from, %{saved: pid} = s) do
            res = Process.link(pid)
            {:reply, res, s}
          end

          def handle_call({:link_srv, name}, _from, s) do
            pid = Process.whereis(name)
            res = Process.link(pid)
            {:reply, res, s}
          end

          def handle_call({:set_trap, b}, _from, s) do
            old = Process.flag(:trap_exit, b)
            {:reply, old, %{s | trap: b}}
          end

          def handle_call({:stop_with, reason}, _from, s) do
            {:stop, reason, :ok, s}
          end

          def handle_call(:alive?, _from, s), do: {:reply, :yes, s}

          @impl true
          def handle_cast({:exit1, reason}, _s) do
            exit(reason)
          end

          def handle_cast({:exit2_self, reason}, s) do
            Process.exit(self(), reason)
            {:noreply, %{s | saved: :after_self_exit}}
          end

          def handle_cast({:exit2_srv, name, reason}, s) do
            pid = Process.whereis(name)
            Process.exit(pid, reason)
            {:noreply, s}
          end

          @impl true
          def handle_info({:EXIT, _pid, reason}, %{exits: es} = s) do
            {:noreply, %{s | exits: [reason | es]}}
          end
        end
        """
      )

    beam = mods[Muro.BeamMonitorsTest.ExLinkSrv]

    # A. Double link + single unlink removes the link completely (client crash does not affect server).
    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 init: false,
                 clients: [
                   c1: [
                     {:call, :link_me, expect: :ok},
                     {:call, :unlink_me, expect: :ok},
                     {:crash, :boom}
                   ],
                   c2: [{:call, :alive?, expect: :yes}]
                 ],
                 ensures: fn s -> s.prev_trap == false and s.exits == [] end
               }
               """,
               "double_link_single_unlink.exs"
             )

    # B. Linked client exits :normal -> untrapped server survives; trapped server gets {:EXIT, pid, :normal}.
    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 init: false,
                 clients: [
                   c1: [{:call, :link_me, expect: :ok}, {:exit, :normal}],
                   c2: [{:call, :alive?, expect: :yes}]
                 ],
                 ensures: fn s -> s.exits == [] end
               }
               """,
               "link_normal_untrapped.exs"
             )

    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 init: true,
                 clients: [
                   c1: [{:call, :link_me, expect: :ok}, {:exit, :normal}],
                   c2: [{:call, :alive?, expect: :yes}]
                 ],
                 ensures: fn s -> s.exits == [:normal] end
               }
               """,
               "link_normal_trapped.exs"
             )

    # C. Linked client crashes (:boom) -> trapped server survives and receives {:EXIT, pid, :boom};
    #    untrapped server dies (client c2 expecting :noproc or :boom observes it).
    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 init: true,
                 clients: [
                   c1: [{:call, :link_me, expect: :ok}, {:crash, :boom}],
                   c2: [{:call, :alive?, expect: :yes}]
                 ],
                 ensures: fn s -> s.exits == [:boom] end
               }
               """,
               "link_crash_trapped.exs"
             )

    # Untrapped server dies when linked client crashes; another server watching it receives DOWN :boom!
    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 servers: [
                   sup: %{module: Muro.BeamMonitorsTest.ExLinkSrv, init: true},
                   worker: %{module: Muro.BeamMonitorsTest.ExLinkSrv, init: false}
                 ],
                 clients: [
                   c1: [
                     {:call, :sup, {:link_srv, :worker}, expect: true},
                     {:call, :worker, :link_me, expect: :ok},
                     {:crash, :client_died}
                   ]
                 ],
                 ensures: fn st -> st.sup.exits == [:client_died] end
               }
               """,
               "link_cascade_to_sup.exs"
             )

    # D. link(dead_pid): with trap_exit true returns true and queues {:EXIT, dead_pid, :noproc};
    #    with trap_exit false raises noproc (violation by default, crash exit if may_crash: true).
    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 init: true,
                 clients: [
                   c1: [{:call, :link_me, expect: :ok}, {:call, :unlink_me, expect: :ok}, :exit],
                   c2: [{:call, :link_saved}]
                 ],
                 ensures: fn s ->
                   s.exits == [] or s.exits == [:normal] or s.exits == [:noproc]
                 end
               }
               """,
               "link_dead_trapped.exs"
             )

    # Confirm the dead-pid {:EXIT, pid, :noproc} interleaving actually happens when trap_exit is true.
    assert {:violation, v_link_noproc} =
             check_src(
               [beam],
               """
               %{
                 init: true,
                 clients: [
                   c1: [{:call, :link_me, expect: :ok}, {:call, :unlink_me, expect: :ok}, :exit],
                   c2: [{:call, :link_saved}]
                 ],
                 ensures: fn s -> s.exits != [:noproc] end
               }
               """,
               "link_dead_trapped_reach.exs"
             )

    assert v_link_noproc.final_state.exits == [:noproc]

    assert {:violation, v_noproc} =
             check_src(
               [beam],
               """
               %{
                 init: false,
                 clients: [
                   c1: [{:call, :link_me, expect: :ok}, {:call, :unlink_me, expect: :ok}, :exit],
                   c2: [{:call, :link_saved}]
                 ]
               }
               """,
               "link_dead_untrapped_viol.exs"
             )

    assert v_noproc.reason =~ "raised noproc"

    # E. exit(:kill) via exit/1 is TRAPPABLE by linked server, whereas exit(pid, :kill) via exit/2
    #    kills unconditionally with :killed even when trap_exit is true!
    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 servers: [
                   sup: %{module: Muro.BeamMonitorsTest.ExLinkSrv, init: true},
                   w: %{module: Muro.BeamMonitorsTest.ExLinkSrv, init: false}
                 ],
                 clients: [
                   c1: [
                     {:call, :sup, {:link_srv, :w}, expect: true},
                     {:cast, :w, {:exit1, :kill}}
                   ]
                 ],
                 ensures: fn st -> st.sup.exits == [:kill] end
               }
               """,
               "exit1_kill_trappable.exs"
             )

    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 servers: [
                   watcher: %{module: Muro.BeamMonitorsTest.ExLinkSrv, init: true},
                   victim: %{module: Muro.BeamMonitorsTest.ExLinkSrv, init: true},
                   killer: %{module: Muro.BeamMonitorsTest.ExLinkSrv, init: false}
                 ],
                 clients: [
                   c1: [
                     {:call, :watcher, {:link_srv, :victim}, expect: true},
                     {:cast, :killer, {:exit2_srv, :victim, :kill}}
                   ]
                 ],
                 ensures: fn st -> st.watcher.exits == [:killed] end
               }
               """,
               "exit2_kill_untrappable.exs"
             )

    # F. exit(self(), :normal) with trap_exit: false kills self (saved never set to :after_self_exit),
    #    while with trap_exit: true survives and receives {:EXIT, self(), :normal}!
    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 servers: [
                   sup: %{module: Muro.BeamMonitorsTest.ExLinkSrv, init: true},
                   w: %{module: Muro.BeamMonitorsTest.ExLinkSrv, init: false}
                 ],
                 clients: [
                   c1: [
                     {:call, :sup, {:link_srv, :w}, expect: true},
                     {:cast, :w, {:exit2_self, :normal}}
                   ]
                 ],
                 ensures: fn st -> st.sup.exits == [:normal] and st.w.saved == nil end
               }
               """,
               "exit2_self_normal_untrapped.exs"
             )

    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 init: true,
                 clients: [c1: [{:cast, {:exit2_self, :normal}}]],
                 ensures: fn s -> s.saved == :after_self_exit and s.exits == [:normal] end
               }
               """,
               "exit2_self_normal_trapped.exs"
             )

    # G. exit(self(), :kill) kills immediately even with trap_exit: true (no :after_self_exit).
    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 servers: [
                   sup: %{module: Muro.BeamMonitorsTest.ExLinkSrv, init: true},
                   w: %{module: Muro.BeamMonitorsTest.ExLinkSrv, init: true}
                 ],
                 clients: [
                   c1: [
                     {:call, :sup, {:link_srv, :w}, expect: true},
                     {:cast, :w, {:exit2_self, :kill}}
                   ]
                 ],
                 ensures: fn st -> st.sup.exits == [:killed] and st.w.saved == nil end
               }
               """,
               "exit2_self_kill.exs"
             )

    # H. Link cascade back to self during exit(linked_peer, :boom) kills self immediately.
    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 servers: [
                   obs: %{module: Muro.BeamMonitorsTest.ExLinkSrv, init: true},
                   a: %{module: Muro.BeamMonitorsTest.ExLinkSrv, init: false},
                   b: %{module: Muro.BeamMonitorsTest.ExLinkSrv, init: false}
                 ],
                 clients: [
                   c1: [
                     {:call, :obs, {:link_srv, :a}, expect: true},
                     {:call, :a, {:link_srv, :b}, expect: true},
                     {:cast, :a, {:exit2_srv, :b, :boom}}
                   ]
                 ],
                 ensures: fn st -> st.obs.exits == [:boom] end
               }
               """,
               "link_cascade_back_to_self.exs"
             )

    # I. Client {:exit_signal, ...} delivers :kill or normal/custom exit signal to server.
    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 init: true,
                 clients: [
                   c1: [{:exit_signal, :shutdown}, {:call, :alive?, expect: :yes}]
                 ],
                 ensures: fn s -> s.exits == [:shutdown] end
               }
               """,
               "client_exit_signal_trapped.exs"
             )

    # Live BEAM VM agreement check for exit(:kill) trappable vs exit(pid, :kill) untrappable.
    {:ok, sup} = GenServer.start(Muro.BeamMonitorsTest.ExLinkSrv, true)
    {:ok, w1} = GenServer.start(Muro.BeamMonitorsTest.ExLinkSrv, false)
    {:ok, w2} = GenServer.start(Muro.BeamMonitorsTest.ExLinkSrv, true)

    on_exit(fn ->
      for p <- [sup, w1, w2], Process.alive?(p), do: GenServer.stop(p)
    end)

    Process.register(w1, :muro_vm_w1_552)
    Process.register(w2, :muro_vm_w2_552)
    assert true == GenServer.call(sup, {:link_srv, :muro_vm_w1_552})
    assert true == GenServer.call(sup, {:link_srv, :muro_vm_w2_552})

    m1 = Process.monitor(w1)
    GenServer.cast(w1, {:exit1, :kill})
    assert_receive {:DOWN, ^m1, :process, ^w1, :kill}

    m2 = Process.monitor(w2)
    Process.exit(w2, :kill)
    assert_receive {:DOWN, ^m2, :process, ^w2, :killed}

    state = :sys.get_state(sup)
    assert state.exits == [:killed, :kill]
  end

  # -- 4. Stop, terminate/2, and cleanup-leak counterexample ------------------

  test "terminate/2 runs on stop and exit/1, does not run on external :kill or untrapped link death, and agrees with BEAM VM",
       %{tmp: tmp} do
    {aud_mod, aud_beam} =
      compile_erl(
        tmp,
        "erl_audit",
        ~S"""
        -module(erl_audit).
        -behaviour(gen_server).
        -export([init/1, handle_call/3, handle_cast/2, handle_info/2]).

        init(_) -> {ok, #{log => []}}.

        handle_call({watch, Name}, _From, S) ->
            erlang:monitor(process, Name),
            {reply, ok, S};
        handle_call(log, _From, #{log := L} = S) ->
            {reply, L, S}.

        handle_cast(Event, #{log := L} = S) ->
            {noreply, S#{log := [Event | L]}}.

        handle_info({'DOWN', _Ref, process, {Name, _Node}, Reason}, #{log := L} = S) ->
            {noreply, S#{log := [{down, Name, Reason} | L]}}.
        """
      )

    {wk_mod, wk_beam} =
      compile_erl(
        tmp,
        "erl_worker_term",
        ~S"""
        -module(erl_worker_term).
        -behaviour(gen_server).
        -export([init/1, handle_call/3, handle_cast/2, handle_info/2, terminate/2]).

        init({Audit, Trap}) ->
            erlang:process_flag(trap_exit, Trap),
            {ok, #{audit => Audit}}.

        handle_call({stop_reply, Reason}, _From, S) ->
            {stop, Reason, bye, S};
        handle_call(stop_noreply, _From, S) ->
            {stop, shutdown, S};
        handle_call(link_me, {Pid, _Tag}, S) ->
            erlang:link(Pid),
            {reply, ok, S}.

        handle_cast({stop_cast, Reason}, S) ->
            {stop, Reason, S};
        handle_cast({do_exit, Reason}, _S) ->
            erlang:exit(Reason).

        handle_info({'EXIT', _Pid, Reason}, S) ->
            {stop, Reason, S}.

        terminate(Reason, #{audit := Audit}) ->
            gen_server:cast(Audit, {terminated, Reason}),
            ok.
        """
      )

    # A. {:stop, reason, reply, state} runs terminate/2 before notifying monitors.
    assert {:ok, _} =
             check_src(
               [aud_beam, wk_beam],
               """
               %{
                 servers: [
                   audit: %{module: :erl_audit, init: :ok},
                   worker: %{module: :erl_worker_term, init: {:audit, false}}
                 ],
                 clients: [
                   c1: [
                     {:call, :audit, {:watch, :worker}, expect: :ok},
                     {:call, :worker, {:stop_reply, :normal}, expect: :bye}
                   ]
                 ],
                 ensures: fn st ->
                   st.audit.log == [{:down, :worker, :normal}, {:terminated, :normal}]
                 end
               }
               """,
               "term_stop_reply.exs"
             )

    # B. exit/1 runs terminate/2 before notifying monitors.
    assert {:ok, _} =
             check_src(
               [aud_beam, wk_beam],
               """
               %{
                 servers: [
                   audit: %{module: :erl_audit, init: :ok},
                   worker: %{module: :erl_worker_term, init: {:audit, false}}
                 ],
                 clients: [
                   c1: [
                     {:call, :audit, {:watch, :worker}, expect: :ok},
                     {:cast, :worker, {:do_exit, :custom}}
                   ]
                 ],
                 ensures: fn st ->
                   st.audit.log == [{:down, :worker, :custom}, {:terminated, :custom}]
                 end
               }
               """,
               "term_exit1.exs"
             )

    # C. Untrapped link death skips terminate/2 (caught as cleanup violation!),
    #    whereas trap_exit: true receives {:EXIT, ...} -> {:stop, ...} and DOES run terminate/2.
    cleanup_spec = fn trap ->
      """
      %{
        servers: [
          audit: %{module: :erl_audit, init: :ok},
          worker: %{module: :erl_worker_term, init: {:audit, #{trap}}}
        ],
        clients: [
          c1: [
            {:call, :audit, {:watch, :worker}, expect: :ok},
            {:call, :worker, :link_me, expect: :ok},
            {:crash, :peer_gone}
          ]
        ],
        ensures: fn st ->
          st.audit.log == [{:down, :worker, :peer_gone}, {:terminated, :peer_gone}]
        end
      }
      """
    end

    assert {:violation, v_leak} = check_src([aud_beam, wk_beam], cleanup_spec.(false), "leak.exs")
    assert v_leak.final_state.audit.log == [{:down, :worker, :peer_gone}]

    assert {:ok, _} = check_src([aud_beam, wk_beam], cleanup_spec.(true), "trapped_clean.exs")

    # D. External :kill skips terminate/2 even when trap_exit is true.
    assert {:ok, _} =
             check_src(
               [aud_beam, wk_beam],
               """
               %{
                 servers: [
                   audit: %{module: :erl_audit, init: :ok},
                   worker: %{module: :erl_worker_term, init: {:audit, true}}
                 ],
                 clients: [
                   c1: [
                     {:call, :audit, {:watch, :worker}, expect: :ok},
                     {:exit_signal, :worker, :kill}
                   ]
                 ],
                 ensures: fn st ->
                   st.audit.log == [{:down, :worker, :killed}]
                 end
               }
               """,
               "kill_skips_term.exs"
             )

    # E. {:stop, reason, state} from handle_call without reply is accepted when client has expect_exit.
    assert {:ok, _} =
             check_src(
               [aud_beam, wk_beam],
               """
               %{
                 servers: [
                   audit: %{module: :erl_audit, init: :ok},
                   worker: %{module: :erl_worker_term, init: {:audit, false}}
                 ],
                 clients: [
                   c1: [
                     {:call, :audit, {:watch, :worker}, expect: :ok},
                     {:call, :worker, :stop_noreply, expect_exit: :shutdown}
                   ]
                 ],
                 ensures: fn st ->
                   st.audit.log == [{:down, :worker, :shutdown}, {:terminated, :shutdown}]
                 end
               }
               """,
               "stop_noreply_expect_exit.exs"
             )

    # Live BEAM VM agreement for terminate/2 order on {:stop, :normal, :bye, S}.
    load_erl_mod(aud_beam, aud_mod)
    load_erl_mod(wk_beam, wk_mod)
    {:ok, aud} = :gen_server.start({:local, :muro_vm_audit_552}, aud_mod, :ok, [])

    {:ok, wk} =
      :gen_server.start({:local, :muro_vm_wk_552}, wk_mod, {:muro_vm_audit_552, false}, [])

    on_exit(fn ->
      for p <- [wk, aud], Process.alive?(p), do: :gen_server.stop(p)
    end)

    :ok = :gen_server.call(aud, {:watch, :muro_vm_wk_552})
    :bye = :gen_server.call(wk, {:stop_reply, :normal})
    # Ensure DOWN has been delivered before querying audit log.
    Process.sleep(20)

    assert [{:down, :muro_vm_wk_552, :normal}, {:terminated, :normal}] ==
             :gen_server.call(aud, :log)
  end

  # -- 5. Server callback crashes (may_crash: false vs true) & blocked callers -

  test "callback errors stay violations by default, become observable crash exits under may_crash: true, and overflow stays a violation",
       %{tmp: tmp} do
    mods =
      compile_ex(
        tmp,
        "ex_crashes.ex",
        ~S"""
        defmodule Muro.BeamMonitorsTest.CrashWorker do
          use GenServer

          @impl true
          def init(cfg), do: {:ok, cfg}

          @impl true
          def handle_call(:div0, _from, s) do
            x = div(1, 0)
            {:reply, x, s}
          end

          def handle_call({:overflow, n}, _from, s) do
            x = n + 1
            {:reply, x, s}
          end

          def handle_call({:call_peer, peer, msg}, _from, s) do
            res = GenServer.call(peer, msg)
            {:reply, res, s}
          end

          def handle_call(:ok, _from, s), do: {:reply, :ok, s}

          @impl true
          def handle_cast(:div0, s) do
            _ = div(1, 0)
            {:noreply, s}
          end

          @impl true
          def terminate(reason, %{audit: audit} = _s) do
            GenServer.cast(audit, {:worker_term, reason})
            :ok
          end

          def terminate(_reason, _s), do: :ok
        end

        defmodule Muro.BeamMonitorsTest.CrashWatcher do
          use GenServer

          @impl true
          def init(target) do
            Process.monitor(target)
            {:ok, %{events: []}}
          end

          @impl true
          def handle_call(:events, _from, %{events: es} = s), do: {:reply, es, s}

          @impl true
          def handle_cast(ev, %{events: es} = s) do
            {:noreply, %{s | events: [ev | es]}}
          end

          @impl true
          def handle_info({:DOWN, _ref, :process, {name, _node}, reason}, %{events: es} = s) do
            {:noreply, %{s | events: [{:down, name, reason} | es]}}
          end
        end
        """
      )

    wk_beam = mods[Muro.BeamMonitorsTest.CrashWorker]
    wa_beam = mods[Muro.BeamMonitorsTest.CrashWatcher]

    # A. Default may_crash: false keeps div(1, 0) as a violation even with a monitor!
    assert {:violation, v_default} =
             check_src(
               [wk_beam, wa_beam],
               """
               %{
                 servers: [
                   worker: %{module: Muro.BeamMonitorsTest.CrashWorker, init: %{}},
                   watcher: %{module: Muro.BeamMonitorsTest.CrashWatcher, init: :worker}
                 ],
                 clients: [c1: [{:cast, :worker, :div0}]]
               }
               """,
               "crash_default_viol.exs"
             )

    assert v_default.reason =~ "handle_cast/2 raised badarith"

    # B. With may_crash: true, div(1, 0) runs terminate/2 and delivers {:DOWN, ..., :badarith}.
    assert {:ok, _} =
             check_src(
               [wk_beam, wa_beam],
               """
               %{
                 servers: [
                   watcher: %{module: Muro.BeamMonitorsTest.CrashWatcher, init: :worker},
                   worker: %{module: Muro.BeamMonitorsTest.CrashWorker, init: %{audit: :watcher}, may_crash: true}
                 ],
                 clients: [
                   c1: [
                     {:call, :worker, :div0, expect_exit: :badarith},
                     {:call, :worker, :ok, expect_exit: :noproc}
                   ]
                 ],
                 ensures: fn st ->
                   st.watcher.events == [{:worker_term, :badarith}, {:down, :worker, :noproc}]
                 end
               }
               """,
               "crash_may_crash_single.exs"
             )

    # Watcher started after worker observes both terminate and :DOWN :badarith.
    assert {:ok, _} =
             check_src(
               [wk_beam, wa_beam],
               """
               %{
                 servers: [
                   worker: %{module: Muro.BeamMonitorsTest.CrashWorker, init: %{}, may_crash: true},
                   watcher: %{module: Muro.BeamMonitorsTest.CrashWatcher, init: :worker}
                 ],
                 clients: [
                   c1: [
                     {:call, :worker, :div0, expect_exit: :badarith},
                     {:call, :worker, :ok, expect_exit: :noproc}
                   ]
                 ],
                 ensures: fn st ->
                   st.watcher.events == [{:down, :worker, :badarith}]
                 end
               }
               """,
               "crash_may_crash_watched.exs"
             )

    # C. Top-level may_crash: true on a single-server spec with expect_exit mismatch vs match.
    assert {:ok, _} =
             check_src(
               [wk_beam],
               """
               %{
                 init: %{},
                 may_crash: true,
                 clients: [c1: [{:call, :div0, expect_exit: :badarith}]]
               }
               """,
               "single_may_crash_ok.exs"
             )

    assert {:violation, v_mismatch} =
             check_src(
               [wk_beam],
               """
               %{
                 init: %{},
                 may_crash: true,
                 clients: [c1: [{:call, :div0, expect_exit: :other_reason}]]
               }
               """,
               "single_may_crash_mismatch.exs"
             )

    assert v_mismatch.reason =~
             "call exit mismatch for client c1: expected :other_reason, got :badarith"

    # D. Integer overflow stays a violation EVEN when may_crash: true!
    assert {:violation, v_ovf} =
             check_src(
               [wk_beam],
               """
               %{
                 init: %{},
                 may_crash: true,
                 clients: [c1: [{:call, {:overflow, 9_223_372_036_854_775_807}, expect_exit: :overflow}]]
               }
               """,
               "overflow_still_viol.exs"
             )

    assert v_ovf.reason =~ "raised overflow"

    # E. Server A (may_crash: true) calling crashing Server B (may_crash: true) causes A to exit
    #    and Server C monitoring A sees A go down!
    assert {:ok, _} =
             check_src(
               [wk_beam, wa_beam],
               """
               %{
                 servers: [
                   b: %{module: Muro.BeamMonitorsTest.CrashWorker, init: %{}, may_crash: true},
                   a: %{module: Muro.BeamMonitorsTest.CrashWorker, init: %{}, may_crash: true},
                   c: %{module: Muro.BeamMonitorsTest.CrashWatcher, init: :a}
                 ],
                 clients: [
                   c1: [{:call, :a, {:call_peer, :b, :div0}, expect_exit: :badarith}]
                 ],
                 ensures: fn st ->
                   st.c.events == [{:down, :a, :badarith}]
                 end
               }
               """,
               "crash_server_call_chain.exs"
             )

    # F. When a concurrent client might kill :a after :a already replied :ok,
    #    expect_exit catches the interleaving where :a replied instead of exiting.
    assert {:violation, v_reply_instead} =
             check_src(
               [wk_beam, wa_beam],
               """
               %{
                 servers: [
                   b: %{module: Muro.BeamMonitorsTest.CrashWorker, init: %{}},
                   a: %{module: Muro.BeamMonitorsTest.CrashWorker, init: %{}}
                 ],
                 clients: [
                   c1: [{:call, :a, {:call_peer, :b, :ok}, expect_exit: _}],
                   c2: [{:exit_signal, :a, :kill}]
                 ]
               }
               """,
               "kill_blocked_server_with_expect_exit.exs"
             )

    assert v_reply_instead.reason =~ "expected call exit _ for client c1, got reply :ok"
  end

  test "killing a server blocked on GenServer.call resolves its active caller instead of deadlocking",
       %{tmp: tmp} do
    mods =
      compile_ex(
        tmp,
        "ex_blocked_kill.ex",
        ~S"""
        defmodule Muro.BeamMonitorsTest.BlockedCaller do
          use GenServer

          @impl true
          def init(peer), do: {:ok, peer}

          @impl true
          def handle_call(:go, _from, peer) do
            res = GenServer.call(peer, :slow)
            {:reply, res, peer}
          end
        end

        defmodule Muro.BeamMonitorsTest.SlowPeer do
          use GenServer

          @impl true
          def init(target), do: {:ok, target}

          @impl true
          def handle_call(:slow, _from, target) do
            Process.exit(Process.whereis(target), :kill)
            {:reply, :done, target}
          end
        end
        """
      )

    a_beam = mods[Muro.BeamMonitorsTest.BlockedCaller]
    b_beam = mods[Muro.BeamMonitorsTest.SlowPeer]

    # Server A calls B; while A is blocked waiting for B, B kills A with :kill.
    # Client c1 (expect_exit: :killed) MUST wake up cleanly (no deadlock!).
    assert {:ok, _} =
             check_src(
               [a_beam, b_beam],
               """
               %{
                 servers: [
                   a: %{module: Muro.BeamMonitorsTest.BlockedCaller, init: :b},
                   b: %{module: Muro.BeamMonitorsTest.SlowPeer, init: :a}
                 ],
                 clients: [
                   c1: [{:call, :a, :go, expect_exit: :killed}]
                 ]
               }
               """,
               "kill_blocked_caller_ok.exs"
             )

    # Without expect_exit, c1 reports "server a exited (:killed) without a reply" (not deadlock).
    assert {:violation, v} =
             check_src(
               [a_beam, b_beam],
               """
               %{
                 servers: [
                   a: %{module: Muro.BeamMonitorsTest.BlockedCaller, init: :b},
                   b: %{module: Muro.BeamMonitorsTest.SlowPeer, init: :a}
                 ],
                 clients: [
                   c1: [{:call, :a, :go, expect: :done}]
                 ]
               }
               """,
               "kill_blocked_caller_viol.exs"
             )

    assert v.reason == "server a exited (:killed) without a reply"
  end

  # -- 6. whereis, Process.whereis, is_process_alive, guards, and term order --

  test "whereis, Process.whereis, is_process_alive, is_pid, is_reference, and Erlang term ordering agree with BEAM",
       %{tmp: tmp} do
    mods =
      compile_ex(
        tmp,
        "ex_bifs.ex",
        ~S"""
        defmodule Muro.BeamMonitorsTest.ProcBifs do
          use GenServer

          @impl true
          def init(_), do: {:ok, %{seen: %{}}}

          @impl true
          def handle_call({:inspect_self, v_int, v_atom, v_tup, v_map, v_nil, v_cons}, from, s)
              when is_pid(elem(from, 0)) do
            caller = elem(from, 0)
            ref = Process.monitor(caller)
            Process.demonitor(ref, [:flush])
            me = self()

            res = %{
              caller_is_pid: is_pid(caller),
              caller_is_tuple: is_tuple(caller),
              ref_is_ref: is_reference(ref),
              ref_is_tuple: is_tuple(ref),
              self_alive: Process.alive?(me),
              caller_alive: :erlang.is_process_alive(caller),
              missing_ex: Process.whereis(:no_such_srv),
              missing_erl: :erlang.whereis(:no_such_srv),
              order_ok:
                v_int < v_atom and v_atom < ref and ref < caller and caller < v_tup and
                  v_tup < v_map and v_map < v_nil and v_nil < v_cons
            }

            seen = Map.put(Map.put(s.seen, caller, true), ref, true)
            {:reply, res, %{s | seen: seen}}
          end

          def handle_call({:check_srv, name}, _from, s) do
            pid = Process.whereis(name)
            alive = if is_pid(pid), do: Process.alive?(pid), else: false
            {:reply, {is_pid(pid), alive}, s}
          end

          def handle_call(:stop_me, _from, s), do: {:stop, :normal, :ok, s}
        end
        """
      )

    beam = mods[Muro.BeamMonitorsTest.ProcBifs]

    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 servers: [
                   a: %{module: Muro.BeamMonitorsTest.ProcBifs, init: :ok},
                   b: %{module: Muro.BeamMonitorsTest.ProcBifs, init: :ok}
                 ],
                 clients: [
                   c1: [
                     {:call, :a, {:inspect_self, 1, :a, {1}, %{}, [], [1]},
                      expect: %{
                        caller_is_pid: true,
                        caller_is_tuple: false,
                        ref_is_ref: true,
                        ref_is_tuple: false,
                        self_alive: true,
                        caller_alive: true,
                        missing_ex: nil,
                        missing_erl: :undefined,
                        order_ok: true
                      }},
                     {:call, :a, {:check_srv, :b}, expect: {true, true}},
                     {:call, :b, :stop_me, expect: :ok},
                     {:call, :a, {:check_srv, :b}, expect: {false, false}}
                   ]
                 ],
                 invariant: fn st -> is_map(st.a.seen) end
               }
               """,
               "proc_bifs.exs"
             )

    # Live BEAM VM agreement check on the exact same module.
    {:ok, a} = GenServer.start(Muro.BeamMonitorsTest.ProcBifs, :ok)
    on_exit(fn -> if Process.alive?(a), do: GenServer.stop(a) end)

    assert %{
             caller_is_pid: true,
             caller_is_tuple: false,
             ref_is_ref: true,
             ref_is_tuple: false,
             self_alive: true,
             caller_alive: true,
             missing_ex: nil,
             missing_erl: :undefined,
             order_ok: true
           } == GenServer.call(a, {:inspect_self, 1, :a, {1}, %{}, [], [1]})
  end

  # -- 7. --print-muro round-trip for new primitives --------------------------

  test "--print-muro output for modules using From, monitor, demonitor, link, trap_exit, exit, whereis, and terminate parses and type-checks",
       %{tmp: tmp} do
    {_mod, beam} =
      compile_erl(
        tmp,
        "erl_full_roundtrip",
        ~S"""
        -module(erl_full_roundtrip).
        -behaviour(gen_server).
        -export([init/1, handle_call/3, handle_cast/2, handle_info/2, terminate/2]).

        init(Trap) ->
            erlang:process_flag(trap_exit, Trap),
            {ok, #{owner => none, ref => none}}.

        handle_call(acquire, {Pid, _Tag}, S) ->
            Ref = erlang:monitor(process, Pid),
            erlang:link(Pid),
            _ = erlang:is_process_alive(Pid),
            _ = erlang:whereis(other),
            {reply, ok, S#{owner := Pid, ref := Ref}};
        handle_call(release, From, #{owner := Pid, ref := Ref} = S) ->
            case element(1, From) =:= Pid of
                true ->
                    erlang:demonitor(Ref, [flush]),
                    erlang:unlink(Pid),
                    {reply, ok, S#{owner := none, ref := none}};
                false ->
                    {reply, deny, S}
            end.

        handle_cast({kill_other, Name}, S) ->
            case erlang:whereis(Name) of
                undefined -> {noreply, S};
                Pid ->
                    erlang:exit(Pid, kill),
                    {noreply, S}
            end;
        handle_cast(die, _S) ->
            erlang:exit(shutdown).

        handle_info({'DOWN', Ref, process, _Pid, _Reason}, #{ref := Ref} = S) ->
            {noreply, S#{owner := none, ref := none}};
        handle_info({'EXIT', _Pid, _Reason}, S) ->
            {noreply, S}.

        terminate(_Reason, _S) -> ok.
        """
      )

    assert {:ok, lowered} = Beam.lower_file(beam)
    assert lowered.uses_ops?
    assert lowered.uses_from?
    assert lowered.has_terminate?
    assert Lower.needs_world?(lowered)

    muro_src = Lower.format_muro(lowered)
    assert muro_src =~ "beam_terminate"
    assert muro_src =~ "b_op"
    assert muro_src =~ "b_pid"
    assert muro_src =~ "b_ref"

    assert {:ok, parsed} = Parser.parse(muro_src)
    assert :ok = Check.check_sig(parsed, fuel: 50_000)
  end

  # -- 8. Refusals (Erlang, Elixir, runtime, hot upgrade, and spec) -----------

  test "refuses unmodelled process primitives, From uses, recursive ops, terminate calls, and invalid specs with file:line",
       %{tmp: tmp} do
    erl_refusals = [
      {"ref_mon3",
       ~S"""
       -module(ref_mon3).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       handle_call(x, {Pid, _}, S) -> {reply, erlang:monitor(process, Pid, [{alias, explicit_unalias}]), S}.
       """, ["monitor/3", "ref_mon3.erl:5"]},
      {"ref_mon_port",
       ~S"""
       -module(ref_mon_port).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       handle_call(x, {Pid, _}, S) -> {reply, erlang:monitor(port, Pid), S}.
       """, ["only supports :process monitors", "ref_mon_port.erl:5"]},
      {"ref_flag_prio",
       ~S"""
       -module(ref_flag_prio).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       handle_call(x, _From, S) -> {reply, erlang:process_flag(priority, high), S}.
       """, ["only :trap_exit is supported", "ref_flag_prio.erl:5"]},
      {"ref_flag3",
       ~S"""
       -module(ref_flag3).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       handle_call(x, {Pid, _}, S) -> {reply, erlang:process_flag(Pid, save_calls, 1), S}.
       """, ["process_flag/3", "ref_flag3.erl:5"]},
      {"ref_make_ref",
       ~S"""
       -module(ref_make_ref).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       handle_call(x, _From, S) -> {reply, erlang:make_ref(), S}.
       """, ["erlang:make_ref/0", "ref_make_ref.erl:5"]},
      {"ref_throw",
       ~S"""
       -module(ref_throw).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       handle_call(x, _From, S) -> erlang:throw(oops), {reply, ok, S}.
       """, ["erlang:throw/1", "ref_throw.erl:5"]},
      {"ref_error1",
       ~S"""
       -module(ref_error1).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       handle_call(x, _From, S) -> erlang:error(boom), {reply, ok, S}.
       """, ["erlang:error/1", "ref_error1.erl:5"]},
      {"ref_from_body_tag",
       ~S"""
       -module(ref_from_body_tag).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       handle_call(x, From, S) -> {_Pid, Tag} = From, {reply, Tag, S}.
       """, ["use of From argument", "ref_from_body_tag.erl:5"]},
      {"ref_from_return",
       ~S"""
       -module(ref_from_return).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       handle_call(x, From, S) -> {reply, From, S}.
       """, ["use of From argument", "ref_from_return.erl:5"]},
      {"ref_from_reply",
       ~S"""
       -module(ref_from_reply).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       handle_call(x, From, S) -> gen_server:reply(From, ok), {reply, ok, S}.
       """, ["use of From argument", "ref_from_reply.erl:5"]},
      {"ref_format_status",
       ~S"""
       -module(ref_format_status).
       -behaviour(gen_server).
       -export([init/1, handle_call/3, format_status/1]).
       init(S) -> {ok, S}.
       handle_call(x, _From, S) -> {reply, S, S}.
       format_status(S) -> S.
       """, ["callback format_status/1 is not supported", "ref_format_status.erl:6"]}
    ]

    for {name, src, needles} <- erl_refusals do
      {_m, beam} = compile_erl(tmp, name, src)
      assert {:error, msg} = Reader.read_file(beam)

      for needle <- needles do
        assert msg =~ needle, "expected #{inspect(needle)} in #{msg}"
      end
    end

    # Lower-level refusals: GenServer.call inside terminate/2, and monitor/link in recursive helper.
    {_m1, term_call_beam} =
      compile_erl(
        tmp,
        "ref_term_call",
        ~S"""
        -module(ref_term_call).
        -behaviour(gen_server).
        -export([init/1, handle_call/3, terminate/2]).
        init(S) -> {ok, S}.
        handle_call(stop, _From, S) -> {stop, normal, ok, S}.
        terminate(_Reason, Peer) -> gen_server:call(Peer, bye), ok.
        """
      )

    assert {:error, tc_msg} = Beam.lower_file(term_call_beam)
    assert tc_msg =~ "GenServer.call/2 inside terminate/2 is not supported"
    assert tc_msg =~ "ref_term_call.erl:6"

    {_m2, rec_mon_beam} =
      compile_erl(
        tmp,
        "ref_rec_mon",
        ~S"""
        -module(ref_rec_mon).
        -behaviour(gen_server).
        -export([init/1, handle_call/3]).
        init(S) -> {ok, S}.
        handle_call({watch_all, Pids}, _From, S) -> {reply, watch_all(Pids), S}.
        watch_all([]) -> ok;
        watch_all([P | Ps]) -> erlang:monitor(process, P), watch_all(Ps).
        """
      )

    assert {:error, rm_msg} = Beam.lower_file(rec_mon_beam)
    assert rm_msg =~ "inside recursive local helper watch_all/1 is not supported"

    # Elixir refusals: Process.monitor/2, Process.flag(:priority, :high), elem(from, 1).
    ex_mods =
      compile_ex(
        tmp,
        "ref_ex_prims.ex",
        ~S"""
        defmodule Muro.BeamMonitorsTest.RefMon2Ex do
          use GenServer
          def init(s), do: {:ok, s}
          def handle_call(:go, {pid, _}, s), do: {:reply, Process.monitor(pid, []), s}
        end

        defmodule Muro.BeamMonitorsTest.RefFlagEx do
          use GenServer
          def init(s), do: {:ok, s}
          def handle_call(:go, _from, s), do: {:reply, Process.flag(:priority, :high), s}
        end

        defmodule Muro.BeamMonitorsTest.RefElem1Ex do
          use GenServer
          def init(s), do: {:ok, s}
          def handle_call(:go, from, s), do: {:reply, elem(from, 1), s}
        end
        """
      )

    assert {:error, m2_err} = Reader.read_file(ex_mods[Muro.BeamMonitorsTest.RefMon2Ex])
    assert m2_err =~ "monitor/3"
    assert m2_err =~ "ref_ex_prims.ex:4"

    assert {:error, fl_err} = Reader.read_file(ex_mods[Muro.BeamMonitorsTest.RefFlagEx])
    assert fl_err =~ "only :trap_exit is supported"
    assert fl_err =~ "ref_ex_prims.ex:10"

    assert {:error, el_err} = Reader.read_file(ex_mods[Muro.BeamMonitorsTest.RefElem1Ex])
    assert el_err =~ "use of From argument"
    assert el_err =~ "ref_ex_prims.ex:16"

    # Runtime refusal: sending a message to a client pid is refused (clients have no receive loop).
    {_m3, send_cli_beam} =
      compile_erl(
        tmp,
        "ref_send_client",
        ~S"""
        -module(ref_send_client).
        -behaviour(gen_server).
        -export([init/1, handle_call/3]).
        init(S) -> {ok, S}.
        handle_call(ping, {Pid, _Tag}, S) ->
            Pid ! hello,
            {reply, ok, S}.
        """
      )

    assert {:error, sc_err} =
             check_src(
               [send_cli_beam],
               "%{init: :ok, clients: [c1: [{:call, :ping, expect: :ok}]]}",
               "send_client.exs"
             )

    assert sc_err =~ "ref_send_client.erl:5: ref_send_client:handle_call/3:"
    assert sc_err =~ "cannot send to client process c1 (client mailboxes are not modeled)"

    # Spec validation refusals.
    assert {:error, e1} =
             Spec.parse_string("%{init: 0, clients: [c1: [{:crash, :normal}]]}", "s1.exs")

    assert e1 =~ "crash reason cannot be :normal"

    assert {:error, e2} =
             Spec.parse_string(
               "%{init: 0, clients: [c1: [{:call, :x, expect: :ok, expect_exit: :boom}]]}",
               "s2.exs"
             )

    assert e2 =~ "cannot set both :expect and :expect_exit"

    assert {:error, e3} =
             Spec.parse_string(
               "%{init: 0, may_crash: :yes, clients: [c1: [{:call, :x}]]}",
               "s3.exs"
             )

    assert e3 =~ ":may_crash must be a boolean"

    assert {:error, e4} =
             Spec.parse_string(
               "%{servers: [a: %{module: :m, init: 0}], may_crash: true, clients: [c1: [{:call, :a, :x}]]}",
               "s4.exs"
             )

    assert e4 =~ "spec cannot set both :servers and top-level :may_crash"
  end

  test "hot upgrade is refused when module uses terminate/2, From, monitors, or links", %{
    tmp: tmp
  } do
    {_m1, v1_beam} =
      compile_erl(
        tmp,
        "up_mon_v1",
        ~S"""
        -module(up_mon_v1).
        -behaviour(gen_server).
        -export([init/1, handle_call/3]).
        init(S) -> {ok, S}.
        handle_call(get, {Pid, _Tag}, S) -> {reply, is_pid(Pid), S}.
        """
      )

    {_m2, v2_beam} =
      compile_erl(
        tmp,
        "up_mon_v2",
        ~S"""
        -module(up_mon_v2).
        -behaviour(gen_server).
        -export([init/1, handle_call/3, code_change/3]).
        init(S) -> {ok, S}.
        handle_call(get, _From, S) -> {reply, S, S}.
        code_change(_Old, S, _Extra) -> {ok, S}.
        """
      )

    {:ok, spec} =
      Spec.parse_string(
        """
        %{
          module: :up_mon_v1,
          init: 0,
          clients: [c1: [{:call, :get}]],
          upgrade: %{module: :up_mon_v2}
        }
        """,
        "up_mon.exs"
      )

    assert {:error, msg} = Beam.check_spec([v1_beam], spec, to: v2_beam)

    assert msg =~
             "hot upgrade with handle_info, terminate, timers, timeouts, monitors, links, exits, From, or effects is not supported"
  end

  test "terminate/2 error is violation by default and replaces exit reason under may_crash: true",
       %{tmp: tmp} do
    {_m1, bad_term_beam} =
      compile_erl(
        tmp,
        "erl_bad_term",
        ~S"""
        -module(erl_bad_term).
        -behaviour(gen_server).
        -export([init/1, handle_call/3, handle_cast/2, terminate/2]).
        init(S) -> {ok, S}.
        handle_call(stop, _From, S) -> {stop, normal, ok, S}.
        handle_cast(_M, S) -> {noreply, S}.
        terminate(_Reason, _S) -> 1 div 0.
        """
      )

    {_m2, obs_beam} =
      compile_erl(
        tmp,
        "erl_term_obs",
        ~S"""
        -module(erl_term_obs).
        -behaviour(gen_server).
        -export([init/1, handle_call/3, handle_info/2]).
        init(Target) ->
            erlang:monitor(process, Target),
            {ok, #{reasons => []}}.
        handle_call(get, _From, S) -> {reply, S, S}.
        handle_info({'DOWN', _Ref, process, _Obj, Reason}, #{reasons := Rs} = S) ->
            {noreply, S#{reasons := [Reason | Rs]}}.
        """
      )

    assert {:violation, v} =
             check_src(
               [bad_term_beam, obs_beam],
               """
               %{
                 servers: [
                   w: %{module: :erl_bad_term, init: :ok},
                   obs: %{module: :erl_term_obs, init: :w}
                 ],
                 clients: [c1: [{:call, :w, :stop, expect: :ok}]]
               }
               """,
               "bad_term_default.exs"
             )

    assert v.reason =~ "terminate/2 raised badarith on :normal"

    assert {:ok, _} =
             check_src(
               [bad_term_beam, obs_beam],
               """
               %{
                 servers: [
                   w: %{module: :erl_bad_term, init: :ok, may_crash: true},
                   obs: %{module: :erl_term_obs, init: :w}
                 ],
                 clients: [c1: [{:call, :w, :stop, expect: :ok}]] ,
                 ensures: fn st -> st.obs.reasons == [:badarith] end
               }
               """,
               "bad_term_may_crash.exs"
             )
  end

  test "exit(other, :normal) is ignored unless trapping, and non-recursive helpers may call monitor/link",
       %{tmp: tmp} do
    {_m, beam} =
      compile_erl(
        tmp,
        "erl_helper_ops",
        ~S"""
        -module(erl_helper_ops).
        -behaviour(gen_server).
        -export([init/1, handle_call/3, handle_cast/2, handle_info/2]).

        init(Trap) ->
            erlang:process_flag(trap_exit, Trap),
            {ok, #{exits => [], downs => []}}.

        handle_call(watch_me, {Pid, _Tag}, S) ->
            Ref = attach(Pid),
            {reply, is_reference(Ref), S};
        handle_call(ping, _From, S) ->
            {reply, pong, S}.

        handle_cast({send_normal, Target}, S) ->
            Pid = erlang:whereis(Target),
            erlang:exit(Pid, normal),
            {noreply, S}.

        handle_info({'DOWN', _Ref, process, _Pid, Reason}, #{downs := Ds} = S) ->
            {noreply, S#{downs := [Reason | Ds]}};
        handle_info({'EXIT', _Pid, Reason}, #{exits := Es} = S) ->
            {noreply, S#{exits := [Reason | Es]}}.

        attach(Pid) ->
            erlang:link(Pid),
            erlang:monitor(process, Pid).
        """
      )

    # Non-recursive helper calls link + monitor; exit(other, :normal) ignored when untrapped,
    # delivered when trapped.
    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 servers: [
                   untrapped: %{module: :erl_helper_ops, init: false},
                   trapped: %{module: :erl_helper_ops, init: true},
                   sender: %{module: :erl_helper_ops, init: false}
                 ],
                 clients: [
                   c1: [
                     {:call, :trapped, :watch_me, expect: true},
                     {:cast, :sender, {:send_normal, :untrapped}},
                     {:cast, :sender, {:send_normal, :trapped}},
                     {:call, :untrapped, :ping, expect: :pong},
                     {:call, :trapped, :ping, expect: :pong},
                     {:crash, :done}
                   ]
                 ],
                 ensures: fn st ->
                   st.untrapped.exits == [] and
                     st.trapped.downs == [:done] and
                     length(st.trapped.exits) == 2
                 end
               }
               """,
               "helper_ops_and_normal_exit.exs"
             )
  end

  test "CLI muro lower --from beam handles monitor + client crash specs end to end", %{tmp: tmp} do
    {_m, beam} =
      compile_erl(
        tmp,
        "cli_lease",
        ~S"""
        -module(cli_lease).
        -behaviour(gen_server).
        -export([init/1, handle_call/3, handle_info/2]).
        init(_) -> {ok, #{owner => none, ref => none}}.
        handle_call(take, {Pid, _}, #{owner := none} = S) ->
            Ref = erlang:monitor(process, Pid),
            {reply, ok, S#{owner := Pid, ref := Ref}};
        handle_call(take, _From, S) ->
            {reply, busy, S}.
        handle_info({'DOWN', Ref, process, Pid, _}, #{owner := Pid, ref := Ref} = S) ->
            {noreply, S#{owner := none, ref := none}}.
        """
      )

    spec_path = Path.join(tmp, "cli_lease.exs")

    File.write!(
      spec_path,
      """
      %{
        init: :ok,
        clients: [
          c1: [{:call, :take, expect: :ok}, {:crash, :boom}]
        ],
        ensures: fn s -> s.owner == :none end
      }
      """
    )

    assert {:ok, out, ""} =
             Muro.CLI.Lower.run(["--from", "beam", beam, "--spec", spec_path])

    assert out =~ "beam cli_lease: holds in "
  end
end
