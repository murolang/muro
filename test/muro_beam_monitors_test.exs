defmodule Muro.BeamMonitorsTest do
  use ExUnit.Case, async: false

  alias Muro.{Check, Parser}
  alias Muro.Beam
  alias Muro.Beam.{Explorer, Lower, Reader, Spec}
  import ExUnit.CaptureLog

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

  test "callback errors stay violations by default, become observable crash exits under may_crash: true, and arbitrary-precision arithmetic succeeds",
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

          def handle_call({:bad_enum, m}, _from, s) do
            {:reply, Enum.map(m, fn x -> x end), s}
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

    # D. Arbitrary-precision arithmetic past signed 64-bit max succeeds rather than crashing,
    #    while unsupported_enumerable stays a violation EVEN when may_crash: true!
    assert {:ok, _} =
             check_src(
               [wk_beam],
               """
               %{
                 init: %{},
                 may_crash: true,
                 clients: [
                   c1: [
                     {:call, {:overflow, 9_223_372_036_854_775_807},
                      expect: 9_223_372_036_854_775_808}
                   ]
                 ]
               }
               """,
               "bigint_no_overflow.exs"
             )

    assert {:violation, v_enum} =
             check_src(
               [wk_beam],
               """
               %{
                 init: %{},
                 may_crash: true,
                 clients: [c1: [{:call, {:bad_enum, %{a: 1}}, expect_exit: :unsupported_enumerable}]]
               }
               """,
               "unsupported_enum_still_viol.exs"
             )

    assert v_enum.reason =~ "raised unsupported_enumerable"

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

  # -- 9. Regression tests for PR #643 review findings (with live OTP 29 checks)

  test "regression #1: mid-resume and post-resume terminate/2 link-cascade death resolve callers without CaseClauseError",
       %{tmp: tmp} do
    mods =
      compile_ex(
        tmp,
        "reg1_resume_kill.ex",
        ~S"""
        defmodule Muro.BeamMonitorsTest.Reg1Peer do
          use GenServer
          def init(s), do: {:ok, s}
          def handle_call(:ping, _from, s), do: {:reply, :pong, s}
        end

        defmodule Muro.BeamMonitorsTest.Reg1Watcher do
          use GenServer

          def init(target) do
            Process.monitor(target)
            {:ok, %{downs: []}}
          end

          def handle_call(:downs, _from, %{downs: ds} = s), do: {:reply, ds, s}

          def handle_info({:DOWN, _ref, :process, {name, _node}, reason}, %{downs: ds} = s) do
            {:noreply, %{s | downs: [{name, reason} | ds]}}
          end
        end

        defmodule Muro.BeamMonitorsTest.Reg1MidResume do
          use GenServer

          def init({peer, b}) do
            Process.link(Process.whereis(peer))
            {:ok, %{peer: peer, b: b}}
          end

          def handle_call(:go, _from, %{peer: peer, b: b} = s) do
            :pong = GenServer.call(b, :ping)
            Process.exit(Process.whereis(peer), :boom)
            {:reply, :reply_ok, s}
          end
        end

        defmodule Muro.BeamMonitorsTest.Reg1PostResumeTerm do
          use GenServer

          def init({peer, b}) do
            Process.link(Process.whereis(peer))
            {:ok, %{peer: peer, b: b}}
          end

          def handle_call(:go, _from, %{b: b} = s) do
            :pong = GenServer.call(b, :ping)
            {:stop, :normal, :reply_ok, s}
          end

          def terminate(_reason, %{peer: peer}) do
            Process.exit(Process.whereis(peer), :boom)
            :ok
          end
        end

        defmodule Muro.BeamMonitorsTest.Reg1InnerStop do
          use GenServer
          def init(s), do: {:ok, s}
          def handle_call(:stop_noreply, _from, s), do: {:stop, :shutdown, s}
        end

        defmodule Muro.BeamMonitorsTest.Reg1OuterCallFailTermKill do
          use GenServer

          def init({peer, inner}) do
            Process.link(Process.whereis(peer))
            {:ok, %{peer: peer, inner: inner}}
          end

          def handle_call(:go, _from, %{inner: inner} = s) do
            res = GenServer.call(inner, :stop_noreply)
            {:reply, res, s}
          end

          def terminate(_reason, %{peer: peer}) do
            Process.exit(Process.whereis(peer), :boom)
            :ok
          end
        end
        """
      )

    peer_beam = mods[Muro.BeamMonitorsTest.Reg1Peer]
    watch_beam = mods[Muro.BeamMonitorsTest.Reg1Watcher]
    mid_beam = mods[Muro.BeamMonitorsTest.Reg1MidResume]
    term_beam = mods[Muro.BeamMonitorsTest.Reg1PostResumeTerm]
    inner_beam = mods[Muro.BeamMonitorsTest.Reg1InnerStop]
    outer_beam = mods[Muro.BeamMonitorsTest.Reg1OuterCallFailTermKill]

    # A. Server dies mid-resume via link cascade back to self.
    assert {:ok, _} =
             check_src(
               [peer_beam, watch_beam, mid_beam],
               """
               %{
                 servers: [
                   peer: %{module: Muro.BeamMonitorsTest.Reg1Peer, init: :ok},
                   b: %{module: Muro.BeamMonitorsTest.Reg1Peer, init: :ok},
                   a: %{module: Muro.BeamMonitorsTest.Reg1MidResume, init: {:peer, :b}},
                   w: %{module: Muro.BeamMonitorsTest.Reg1Watcher, init: :a}
                 ],
                 clients: [
                   c1: [{:call, :a, :go, expect_exit: :boom}]
                 ],
                 ensures: fn st -> st.w.downs == [{:a, :boom}] end
               }
               """,
               "reg1_mid_resume_ok.exs"
             )

    assert {:violation, v_mid} =
             check_src(
               [peer_beam, mid_beam],
               """
               %{
                 servers: [
                   peer: %{module: Muro.BeamMonitorsTest.Reg1Peer, init: :ok},
                   b: %{module: Muro.BeamMonitorsTest.Reg1Peer, init: :ok},
                   a: %{module: Muro.BeamMonitorsTest.Reg1MidResume, init: {:peer, :b}}
                 ],
                 clients: [
                   c1: [{:call, :a, :go, expect: :reply_ok}]
                 ]
               }
               """,
               "reg1_mid_resume_viol.exs"
             )

    assert v_mid.reason == "server a exited (:boom) without a reply"

    # B. Server resumes, returns {:stop, :normal, :reply_ok, s}, and dies in terminate/2 via link cascade.
    assert {:ok, _} =
             check_src(
               [peer_beam, watch_beam, term_beam],
               """
               %{
                 servers: [
                   peer: %{module: Muro.BeamMonitorsTest.Reg1Peer, init: :ok},
                   b: %{module: Muro.BeamMonitorsTest.Reg1Peer, init: :ok},
                   a: %{module: Muro.BeamMonitorsTest.Reg1PostResumeTerm, init: {:peer, :b}},
                   w: %{module: Muro.BeamMonitorsTest.Reg1Watcher, init: :a}
                 ],
                 clients: [
                   c1: [{:call, :a, :go, expect_exit: :boom}]
                 ],
                 ensures: fn st -> st.w.downs == [{:a, :boom}] end
               }
               """,
               "reg1_post_resume_term_ok.exs"
             )

    assert {:violation, v_term} =
             check_src(
               [peer_beam, term_beam],
               """
               %{
                 servers: [
                   peer: %{module: Muro.BeamMonitorsTest.Reg1Peer, init: :ok},
                   b: %{module: Muro.BeamMonitorsTest.Reg1Peer, init: :ok},
                   a: %{module: Muro.BeamMonitorsTest.Reg1PostResumeTerm, init: {:peer, :b}}
                 ],
                 clients: [
                   c1: [{:call, :a, :go, expect: :reply_ok}]
                 ]
               }
               """,
               "reg1_post_resume_term_viol.exs"
             )

    assert v_term.reason == "server a exited (:boom) without a reply"

    # C. Server failing a GenServer.call whose terminate/2 dies via link cascade resolves
    #    its outer caller cleanly without CaseClauseError or duplicate :server_exit steps.
    assert {:ok, _} =
             check_src(
               [peer_beam, watch_beam, inner_beam, outer_beam],
               """
               %{
                 servers: [
                   peer: %{module: Muro.BeamMonitorsTest.Reg1Peer, init: :ok},
                   inner: %{module: Muro.BeamMonitorsTest.Reg1InnerStop, init: :ok},
                   outer: %{module: Muro.BeamMonitorsTest.Reg1OuterCallFailTermKill, init: {:peer, :inner}, may_crash: true},
                   w: %{module: Muro.BeamMonitorsTest.Reg1Watcher, init: :outer}
                 ],
                 clients: [
                   c1: [{:call, :outer, :go, expect_exit: :boom}]
                 ],
                 ensures: fn st -> st.w.downs == [{:outer, :boom}] end
               }
               """,
               "reg1_call_fail_term_kill_ok.exs"
             )

    # Live OTP 29 check: post-resume terminate/2 killed by linked peer exit signal
    # never delivers :reply_ok; caller exits with {:boom, {GenServer, :call, ...}}.
    live_mods =
      compile_ex(
        tmp,
        "reg1_live_otp.ex",
        ~S"""
        defmodule Muro.BeamMonitorsTest.Reg1LivePostResumeTerm do
          use GenServer

          def init({peer, b}) do
            Process.link(peer)
            {:ok, %{peer: peer, b: b}}
          end

          def handle_call(:go, _from, %{b: b} = s) do
            :pong = GenServer.call(b, :ping)
            {:stop, :normal, :reply_ok, s}
          end

          def terminate(_reason, %{peer: peer}) do
            Process.exit(peer, :boom)
            receive do :never -> :ok after 500 -> :ok end
          end
        end
        """
      )

    _ = live_mods
    {:ok, peer_pid} = GenServer.start(Muro.BeamMonitorsTest.Reg1Peer, :ok)
    {:ok, b_pid} = GenServer.start(Muro.BeamMonitorsTest.Reg1Peer, :ok)

    {:ok, a_pid} =
      GenServer.start(Muro.BeamMonitorsTest.Reg1LivePostResumeTerm, {peer_pid, b_pid})

    on_exit(fn ->
      for p <- [a_pid, b_pid, peer_pid], Process.alive?(p), do: GenServer.stop(p)
    end)

    mref = Process.monitor(a_pid)

    call_res =
      try do
        {:reply, GenServer.call(a_pid, :go)}
      catch
        :exit, reason -> {:exit, reason}
      end

    assert {:exit, {:boom, {GenServer, :call, _}}} = call_res
    assert_receive {:DOWN, ^mref, :process, ^a_pid, :boom}, 500
  end

  test "regression #2: may_crash preserves cast, send, and send_after before runtime errors across lower_fx, CPS, and terminate/2",
       %{tmp: tmp} do
    mods =
      compile_ex(
        tmp,
        "reg2_fx_crash.ex",
        ~S"""
        defmodule Muro.BeamMonitorsTest.Reg2Audit do
          use GenServer
          def init(_), do: {:ok, []}
          def handle_call(:events, _from, s), do: {:reply, s, s}
          def handle_cast(ev, s), do: {:noreply, [ev | s]}
          def handle_info(ev, s), do: {:noreply, [ev | s]}
        end

        defmodule Muro.BeamMonitorsTest.Reg2FxWorker do
          use GenServer
          def init(audit), do: {:ok, audit}

          def handle_cast({:crash_fx, d}, audit) do
            GenServer.cast(audit, :before_cast)
            send(audit, :before_send)
            Process.send_after(audit, :before_timer, 10)
            _ = div(1, d)
            GenServer.cast(audit, :after_unreachable)
            {:noreply, audit}
          end

          def handle_call({:stop_crash_term, d}, _from, audit) do
            {:stop, :normal, :ok, {audit, d}}
          end

          def terminate(_reason, {audit, d}) do
            GenServer.cast(audit, :term_before)
            _ = div(1, d)
            GenServer.cast(audit, :term_unreachable)
            :ok
          end

          def terminate(_reason, _audit), do: :ok
        end

        defmodule Muro.BeamMonitorsTest.Reg2CpsWorker do
          use GenServer
          def init(audit), do: {:ok, audit}

          def handle_cast({:crash_after_op, d}, audit) do
            _ref = Process.monitor(audit)
            GenServer.cast(audit, :cps_cast)
            send(audit, :cps_send)
            _ = div(1, d)
            GenServer.cast(audit, :cps_unreachable)
            {:noreply, audit}
          end

          def handle_cast({:crash_case_clause, x}, audit) do
            GenServer.cast(audit, :before_case)

            case x do
              :y ->
                _ = Process.monitor(audit)
                :ok
            end

            {:noreply, audit}
          end

          def handle_cast({:crash_bif_arg, tup, idx}, audit) do
            _ref = Process.monitor(audit)
            GenServer.cast(audit, :before_bif)
            _ = elem(tup, idx)
            {:noreply, audit}
          end

          def handle_cast({:crash_fx_helper, d}, audit) do
            _ref = Process.monitor(audit)
            GenServer.cast(audit, :before_helper)
            _ = fx_crash_helper(audit, d)
            GenServer.cast(audit, :after_helper_unreachable)
            {:noreply, audit}
          end

          defp fx_crash_helper(audit, d) do
            GenServer.cast(audit, :inside_helper)
            div(1, d)
          end
        end
        """
      )

    # Erlang fixture exercising case-based badmatch in CPS mode after a cast.
    {erl_mod, erl_beam} =
      compile_erl(
        tmp,
        "reg2_erl_cps_badmatch",
        ~S"""
        -module(reg2_erl_cps_badmatch).
        -behaviour(gen_server).
        -export([init/1, handle_call/3, handle_cast/2]).
        init(Audit) -> {ok, Audit}.
        handle_call(get, _From, S) -> {reply, S, S}.
        handle_cast({go, Val}, Audit) ->
            _Ref = erlang:monitor(process, Audit),
            gen_server:cast(Audit, erl_before_badmatch),
            {ok, _} = Val,
            gen_server:cast(Audit, erl_unreachable),
            {noreply, Audit}.
        """
      )

    audit_beam = mods[Muro.BeamMonitorsTest.Reg2Audit]
    fx_beam = mods[Muro.BeamMonitorsTest.Reg2FxWorker]
    cps_beam = mods[Muro.BeamMonitorsTest.Reg2CpsWorker]

    # A. lower_fx path: ensures st.audit == [] MUST be rejected (violation), and all 3 effects arrive.
    assert {:violation, v_fx} =
             check_src(
               [audit_beam, fx_beam],
               """
               %{
                 servers: [
                   audit: %{module: Muro.BeamMonitorsTest.Reg2Audit, init: :ok},
                   w: %{module: Muro.BeamMonitorsTest.Reg2FxWorker, init: :audit, may_crash: true}
                 ],
                 clients: [c1: [{:cast, :w, {:crash_fx, 0}}]],
                 ensures: fn st -> st.audit == [] end
               }
               """,
               "reg2_fx_empty_rejected.exs"
             )

    assert v_fx.reason == "ensures failed: st.audit == []"

    assert {:ok, _} =
             check_src(
               [audit_beam, fx_beam],
               """
               %{
                 servers: [
                   audit: %{module: Muro.BeamMonitorsTest.Reg2Audit, init: :ok},
                   w: %{module: Muro.BeamMonitorsTest.Reg2FxWorker, init: :audit, may_crash: true}
                 ],
                 clients: [c1: [{:cast, :w, {:crash_fx, 0}}]],
                 ensures: fn st ->
                   length(st.audit) == 3 and
                     (hd(st.audit) == :before_timer or hd(st.audit) == :before_send)
                 end
               }
               """,
               "reg2_fx_preserved.exs"
             )

    # B. terminate/2 path: cast before div(1, 0) in terminate/2 is preserved.
    assert {:violation, _} =
             check_src(
               [audit_beam, fx_beam],
               """
               %{
                 servers: [
                   audit: %{module: Muro.BeamMonitorsTest.Reg2Audit, init: :ok},
                   w: %{module: Muro.BeamMonitorsTest.Reg2FxWorker, init: :audit, may_crash: true}
                 ],
                 clients: [c1: [{:call, :w, {:stop_crash_term, 0}, expect: :ok}]],
                 ensures: fn st -> st.audit == [] end
               }
               """,
               "reg2_term_empty_rejected.exs"
             )

    assert {:ok, _} =
             check_src(
               [audit_beam, fx_beam],
               """
               %{
                 servers: [
                   audit: %{module: Muro.BeamMonitorsTest.Reg2Audit, init: :ok},
                   w: %{module: Muro.BeamMonitorsTest.Reg2FxWorker, init: :audit, may_crash: true}
                 ],
                 clients: [c1: [{:call, :w, {:stop_crash_term, 0}, expect: :ok}]],
                 ensures: fn st -> st.audit == [:term_before] end
               }
               """,
               "reg2_term_preserved.exs"
             )

    # C. CPS path: cast/send before div(1, 0), before case_clause, before BIF badarg,
    #    before effectful helper crash (cps_unpair), and before Erlang badmatch.
    for {label, msg, expected_audit} <- [
          {:crash_after_op, {:crash_after_op, 0}, [:cps_send, :cps_cast]},
          {:crash_case_clause, {:crash_case_clause, :x}, [:before_case]},
          {:crash_bif_arg, {:crash_bif_arg, {:only_one}, 5}, [:before_bif]},
          {:crash_fx_helper, {:crash_fx_helper, 0}, [:inside_helper, :before_helper]}
        ] do
      assert {:ok, _} =
               check_src(
                 [audit_beam, cps_beam],
                 """
                 %{
                   servers: [
                     audit: %{module: Muro.BeamMonitorsTest.Reg2Audit, init: :ok},
                     w: %{module: Muro.BeamMonitorsTest.Reg2CpsWorker, init: :audit, may_crash: true}
                   ],
                   clients: [c1: [{:cast, :w, #{inspect(msg)}}]],
                   ensures: fn st -> st.audit == #{inspect(expected_audit)} end
                 }
                 """,
                 "reg2_cps_#{label}.exs"
               )
    end

    assert {:ok, _} =
             check_src(
               [audit_beam, erl_beam],
               """
               %{
                 servers: [
                   audit: %{module: Muro.BeamMonitorsTest.Reg2Audit, init: :ok},
                   w: %{module: :#{erl_mod}, init: :audit, may_crash: true}
                 ],
                 clients: [c1: [{:cast, :w, {:go, :not_a_tuple}}]],
                 ensures: fn st -> st.audit == [:erl_before_badmatch] end
               }
               """,
               "reg2_erl_cps_badmatch.exs"
             )

    # D. Verify --print-muro round-trips cleanly with the new runtime.muro helpers.
    {:ok, lowered_cps} = Beam.lower_file(cps_beam)
    muro_src = Lower.format_muro(lowered_cps)
    assert {:ok, parsed_book} = Parser.parse(muro_src)
    assert :ok = Check.check_sig(parsed_book, fuel: 50_000)

    # E. Live OTP 29 agreement check for lower_fx, CPS, and terminate/2.
    {:ok, aud} = GenServer.start(Muro.BeamMonitorsTest.Reg2Audit, :ok)
    {:ok, fx_w} = GenServer.start(Muro.BeamMonitorsTest.Reg2FxWorker, aud)
    {:ok, fx_term_w} = GenServer.start(Muro.BeamMonitorsTest.Reg2FxWorker, aud)
    {:ok, cps_w} = GenServer.start(Muro.BeamMonitorsTest.Reg2CpsWorker, aud)

    on_exit(fn ->
      for p <- [cps_w, fx_term_w, fx_w, aud], Process.alive?(p), do: GenServer.stop(p)
    end)

    capture_log(fn ->
      m1 = Process.monitor(fx_w)
      GenServer.cast(fx_w, {:crash_fx, 0})
      assert_receive {:DOWN, ^m1, :process, ^fx_w, {:badarith, _}}, 500

      m2 = Process.monitor(fx_term_w)
      assert :ok == GenServer.call(fx_term_w, {:stop_crash_term, 0})
      assert_receive {:DOWN, ^m2, :process, ^fx_term_w, {:badarith, _}}, 500

      m3 = Process.monitor(cps_w)
      GenServer.cast(cps_w, {:crash_after_op, 0})
      assert_receive {:DOWN, ^m3, :process, ^cps_w, {:badarith, _}}, 500
    end)

    Process.sleep(40)
    events = GenServer.call(aud, :events)
    assert :before_cast in events
    assert :before_send in events
    assert :before_timer in events
    assert :term_before in events
    assert :cps_cast in events
    assert :cps_send in events
    refute :after_unreachable in events
    refute :term_unreachable in events
    refute :cps_unreachable in events
  end

  test "regression #3: finish_stop skips reply when terminate/2 is killed by exit signal and delivers reply on caught exit/1",
       %{tmp: tmp} do
    mods =
      compile_ex(
        tmp,
        "reg3_term_kill.ex",
        ~S"""
        defmodule Muro.BeamMonitorsTest.Reg3Target do
          use GenServer

          def init(mode), do: {:ok, mode}

          def handle_call(:stop_reply, _from, mode) do
            {:stop, :normal, :reply_ok, mode}
          end

          def terminate(_reason, :exit2_kill), do: Process.exit(self(), :kill)
          def terminate(_reason, :exit2_boom), do: Process.exit(self(), :boom)
          def terminate(_reason, :exit2_normal), do: Process.exit(self(), :normal)

          def terminate(_reason, :exit2_boom_trapped) do
            Process.flag(:trap_exit, true)
            Process.exit(self(), :boom)
            :ok
          end

          def terminate(_reason, :exit1_boom), do: exit(:boom)
          def terminate(_reason, _), do: :ok
        end

        defmodule Muro.BeamMonitorsTest.Reg3Watcher do
          use GenServer

          def init(target) do
            Process.monitor(target)
            {:ok, %{downs: []}}
          end

          def handle_call(:downs, _from, %{downs: ds} = s), do: {:reply, ds, s}

          def handle_info({:DOWN, _ref, :process, {name, _node}, reason}, %{downs: ds} = s) do
            {:noreply, %{s | downs: [{name, reason} | ds]}}
          end
        end

        defmodule Muro.BeamMonitorsTest.Reg3LinkedPeer do
          use GenServer

          def init(target) do
            Process.link(Process.whereis(target))
            {:ok, :alive}
          end

          def handle_call(:alive, _from, s), do: {:reply, :yes, s}
        end
        """
      )

    target_beam = mods[Muro.BeamMonitorsTest.Reg3Target]
    watch_beam = mods[Muro.BeamMonitorsTest.Reg3Watcher]
    peer_beam = mods[Muro.BeamMonitorsTest.Reg3LinkedPeer]

    # A. Uncatchable exit/2 to self in terminate/2 skips :reply_ok delivery.
    for {mode, expected_reason} <- [
          {:exit2_kill, :killed},
          {:exit2_boom, :boom},
          {:exit2_normal, :normal}
        ] do
      assert {:violation, v_rep} =
               check_src(
                 [target_beam],
                 """
                 %{
                   init: #{inspect(mode)},
                   clients: [c1: [{:call, :stop_reply, expect: :reply_ok}]]
                 }
                 """,
                 "reg3_#{mode}_no_reply.exs"
               )

      assert v_rep.reason ==
               "server Muro.BeamMonitorsTest.Reg3Target exited (#{inspect(expected_reason)}) without a reply"

      assert {:ok, _} =
               check_src(
                 [target_beam, watch_beam],
                 """
                 %{
                   servers: [
                     t: %{module: Muro.BeamMonitorsTest.Reg3Target, init: #{inspect(mode)}},
                     w: %{module: Muro.BeamMonitorsTest.Reg3Watcher, init: :t}
                   ],
                   clients: [c1: [{:call, :t, :stop_reply, expect_exit: #{inspect(expected_reason)}}]],
                   ensures: fn st -> st.w.downs == [{:t, #{inspect(expected_reason)}}] end
                 }
                 """,
                 "reg3_#{mode}_expect_exit.exs"
               )
    end

    # When terminate/2 calls untrapped exit(self(), :normal), t's own untrapped link survives
    # while a client caller gets no reply and a may_crash server caller exits with
    # {:normal, {GenServer, :call, [:t, :stop_reply]}} (killing the caller's linked peer).
    assert {:ok, _} =
             check_src(
               [target_beam, peer_beam],
               """
               %{
                 servers: [
                   t: %{module: Muro.BeamMonitorsTest.Reg3Target, init: :exit2_normal},
                   p: %{module: Muro.BeamMonitorsTest.Reg3LinkedPeer, init: :t}
                 ],
                 clients: [
                   c1: [
                     {:call, :t, :stop_reply, expect_exit: :normal},
                     {:call, :p, :alive, expect: :yes}
                   ]
                 ]
               }
               """,
               "reg3_exit2_normal_link_survives.exs"
             )

    mods_caller =
      compile_ex(
        tmp,
        "reg3_srv_caller.ex",
        ~S"""
        defmodule Muro.BeamMonitorsTest.Reg3SrvCaller do
          use GenServer

          def init(target), do: {:ok, target}

          def handle_call(:go, _from, target) do
            {:reply, GenServer.call(target, :stop_reply), target}
          end
        end
        """
      )

    srv_caller_beam = mods_caller[Muro.BeamMonitorsTest.Reg3SrvCaller]

    assert {:violation, v_caller_peer} =
             check_src(
               [target_beam, peer_beam, srv_caller_beam],
               """
               %{
                 servers: [
                   t: %{module: Muro.BeamMonitorsTest.Reg3Target, init: :exit2_normal},
                   t_peer: %{module: Muro.BeamMonitorsTest.Reg3LinkedPeer, init: :t},
                   c_srv: %{module: Muro.BeamMonitorsTest.Reg3SrvCaller, init: :t, may_crash: true},
                   c_peer: %{module: Muro.BeamMonitorsTest.Reg3LinkedPeer, init: :c_srv}
                 ],
                 clients: [
                   c1: [
                     {:call, :c_srv, :go, expect_exit: {:normal, {GenServer, :call, [:t, :stop_reply]}}},
                     {:call, :t_peer, :alive, expect: :yes},
                     {:call, :c_peer, :alive, expect: :yes}
                   ]
                 ]
               }
               """,
               "reg3_exit2_normal_srv_caller_kills_peer.exs"
             )

    assert v_caller_peer.reason == "server c_peer is down"

    # B. Caught 1-arity exit/1 and trapped exit/2 to self still deliver :reply_ok.
    for {mode, expected_down} <- [{:exit1_boom, :boom}, {:exit2_boom_trapped, :normal}] do
      assert {:ok, _} =
               check_src(
                 [target_beam, watch_beam],
                 """
                 %{
                   servers: [
                     t: %{module: Muro.BeamMonitorsTest.Reg3Target, init: #{inspect(mode)}},
                     w: %{module: Muro.BeamMonitorsTest.Reg3Watcher, init: :t}
                   ],
                   clients: [c1: [{:call, :t, :stop_reply, expect: :reply_ok}]],
                   ensures: fn st -> st.w.downs == [{:t, #{inspect(expected_down)}}] end
                 }
                 """,
                 "reg3_#{mode}_delivers_reply.exs"
               )
    end

    # C. Live OTP 29 agreement check across all five terminate/2 exit modes.
    capture_log(fn ->
      for {mode, expected_outcome, expected_down} <- [
            {:exit2_kill, {:exit, :killed}, :killed},
            {:exit2_boom, {:exit, :boom}, :boom},
            {:exit2_normal, {:exit, :normal}, :normal},
            {:exit1_boom, {:reply, :reply_ok}, :boom},
            {:exit2_boom_trapped, {:reply, :reply_ok}, :normal}
          ] do
        {:ok, pid} = GenServer.start(Muro.BeamMonitorsTest.Reg3Target, mode)
        mref = Process.monitor(pid)

        outcome =
          try do
            {:reply, GenServer.call(pid, :stop_reply)}
          catch
            :exit, {r, {GenServer, :call, _}} -> {:exit, r}
          end

        assert outcome == expected_outcome
        assert_receive {:DOWN, ^mref, :process, ^pid, ^expected_down}, 500
      end
    end)
  end

  test "regression #4: failed GenServer.call on :normal stop exits caller with non-normal reason and kills linked peers",
       %{tmp: tmp} do
    mods =
      compile_ex(
        tmp,
        "reg4_normal_call_fail.ex",
        ~S"""
        defmodule Muro.BeamMonitorsTest.Reg4Target do
          use GenServer
          def init(s), do: {:ok, s}
          def handle_call(:stop_noreply, _from, s), do: {:stop, :normal, s}
          def handle_call(:ping, _from, s), do: {:reply, :pong, s}
          def handle_cast(:stop_normal, s), do: {:stop, :normal, s}
        end

        defmodule Muro.BeamMonitorsTest.Reg4Peer do
          use GenServer

          def init(nil), do: {:ok, :alive}

          def init(link_to) do
            Process.link(Process.whereis(link_to))
            {:ok, :alive}
          end

          def handle_call(:alive, _from, s), do: {:reply, :yes, s}
        end

        defmodule Muro.BeamMonitorsTest.Reg4Caller do
          use GenServer

          def init({target, peer, audit, override_normal?}) do
            Process.link(Process.whereis(peer))
            {:ok, %{target: target, audit: audit, override_normal?: override_normal?}}
          end

          def handle_call(:go_call, _from, %{target: target} = s) do
            res = GenServer.call(target, :stop_noreply)
            {:reply, res, s}
          end

          def handle_cast(:go, %{target: target} = s) do
            _ = GenServer.call(target, :stop_noreply)
            {:noreply, s}
          end

          def handle_cast(:go_ping, %{target: target} = s) do
            _ = GenServer.call(target, :ping)
            {:noreply, s}
          end

          def terminate(reason, %{audit: audit, override_normal?: override?}) do
            if audit != nil do
              GenServer.cast(audit, {:caller_term, reason})
            end

            if override? do
              exit(:normal)
            else
              :ok
            end
          end
        end

        defmodule Muro.BeamMonitorsTest.Reg4Observer do
          use GenServer

          def init({target, link_trap?}) do
            if link_trap? do
              Process.flag(:trap_exit, true)
              Process.link(Process.whereis(target))
            else
              Process.monitor(target)
            end

            {:ok, []}
          end

          def handle_cast(ev, s), do: {:noreply, [ev | s]}

          def handle_info({:DOWN, _ref, :process, {name, _node}, reason}, s) do
            {:noreply, [{:down, name, reason} | s]}
          end

          def handle_info({:EXIT, _pid, reason}, s) do
            {:noreply, [{:exit, reason} | s]}
          end
        end
        """
      )

    target_beam = mods[Muro.BeamMonitorsTest.Reg4Target]
    peer_beam = mods[Muro.BeamMonitorsTest.Reg4Peer]
    caller_beam = mods[Muro.BeamMonitorsTest.Reg4Caller]
    obs_beam = mods[Muro.BeamMonitorsTest.Reg4Observer]

    # A. Caller's untrapped linked peer (and transitive peer2) MUST die when target stops :normal
    #    without replying, while target's own untrapped link survives.
    assert {:violation, v_peer_dead} =
             check_src(
               [target_beam, peer_beam, caller_beam],
               """
               %{
                 servers: [
                   target: %{module: Muro.BeamMonitorsTest.Reg4Target, init: :ok},
                   peer1: %{module: Muro.BeamMonitorsTest.Reg4Peer, init: nil},
                   caller: %{module: Muro.BeamMonitorsTest.Reg4Caller, init: {:target, :peer1, nil, false}, may_crash: true}
                 ],
                 clients: [
                   c1: [
                     {:call, :caller, :go_call, expect_exit: {:normal, {GenServer, :call, [:target, :stop_noreply]}}},
                     {:call, :peer1, :alive, expect: :yes}
                   ]
                 ]
               }
               """,
               "reg4_peer_dies_viol.exs"
             )

    assert v_peer_dead.reason == "server peer1 is down"

    # Full chain: caller -> peer1 -> peer2 all die with {:normal, {GenServer, :call, [:target, :stop_noreply]}},
    # target_peer linked to target survives, monitor/trapper/terminate observe the wrapped reason.
    assert {:ok, _} =
             check_src(
               [target_beam, peer_beam, caller_beam, obs_beam],
               """
               %{
                 servers: [
                   target: %{module: Muro.BeamMonitorsTest.Reg4Target, init: :ok},
                   target_peer: %{module: Muro.BeamMonitorsTest.Reg4Peer, init: :target},
                   peer1: %{module: Muro.BeamMonitorsTest.Reg4Peer, init: nil},
                   peer2: %{module: Muro.BeamMonitorsTest.Reg4Peer, init: :peer1},
                   watcher: %{module: Muro.BeamMonitorsTest.Reg4Observer, init: {:target, false}},
                   caller: %{module: Muro.BeamMonitorsTest.Reg4Caller, init: {:target, :peer1, :watcher, false}, may_crash: true},
                   mon_caller: %{module: Muro.BeamMonitorsTest.Reg4Observer, init: {:caller, false}},
                   mon_p2: %{module: Muro.BeamMonitorsTest.Reg4Observer, init: {:peer2, false}},
                   trapper: %{module: Muro.BeamMonitorsTest.Reg4Observer, init: {:caller, true}}
                 ],
                 clients: [
                   c1: [
                     {:call, :caller, :go_call, expect_exit: {:normal, {GenServer, :call, [:target, :stop_noreply]}}},
                     {:call, :target_peer, :alive, expect: :yes}
                   ]
                 ],
                 ensures: fn st ->
                   st.mon_caller ==
                     [{:down, :caller, {:normal, {GenServer, :call, [:target, :stop_noreply]}}}] and
                     st.mon_p2 ==
                       [{:down, :peer2, {:normal, {GenServer, :call, [:target, :stop_noreply]}}}] and
                     st.trapper ==
                       [{:exit, {:normal, {GenServer, :call, [:target, :stop_noreply]}}}] and
                     st.watcher == [
                       {:caller_term, {:normal, {GenServer, :call, [:target, :stop_noreply]}}},
                       {:down, :target, :normal}
                     ]
                 end
               }
               """,
               "reg4_full_chain_ok.exs"
             )

    # B. Also verify the queued-call path: target stops :normal from handle_cast while
    #    caller's :ping call is queued in target's mailbox.
    assert {:ok, _} =
             check_src(
               [target_beam, peer_beam, caller_beam, obs_beam],
               """
               %{
                 servers: [
                   target: %{module: Muro.BeamMonitorsTest.Reg4Target, init: :ok},
                   peer1: %{module: Muro.BeamMonitorsTest.Reg4Peer, init: nil},
                   caller: %{module: Muro.BeamMonitorsTest.Reg4Caller, init: {:target, :peer1, nil, false}, may_crash: true},
                   mon_p1: %{module: Muro.BeamMonitorsTest.Reg4Observer, init: {:peer1, false}}
                 ],
                 clients: [
                   c1: [{:cast, :caller, :go_ping}],
                   c2: [{:cast, :target, :stop_normal}]
                 ],
                 ensures: fn st ->
                   st.mon_p1 == [] or
                     st.mon_p1 == [{:down, :peer1, {:normal, {GenServer, :call, [:target, :ping]}}}] or
                     st.mon_p1 == [{:down, :peer1, :noproc}]
                 end
               }
               """,
               "reg4_queued_call_normal_stop.exs"
             )

    # C. If caller's terminate/2 explicitly overrides with exit(:normal), peer1 survives.
    assert {:ok, _} =
             check_src(
               [target_beam, peer_beam, caller_beam],
               """
               %{
                 servers: [
                   target: %{module: Muro.BeamMonitorsTest.Reg4Target, init: :ok},
                   peer1: %{module: Muro.BeamMonitorsTest.Reg4Peer, init: nil},
                   caller: %{module: Muro.BeamMonitorsTest.Reg4Caller, init: {:target, :peer1, nil, true}, may_crash: true}
                 ],
                 clients: [
                   c1: [
                     {:call, :caller, :go_call, expect_exit: :normal},
                     {:call, :peer1, :alive, expect: :yes}
                   ]
                 ]
               }
               """,
               "reg4_terminate_override_normal.exs"
             )

    # D. Live OTP 29 agreement check: caller linked to peer1 -> peer2 dies with
    #    {:normal, {GenServer, :call, ...}}, killing peer1 and peer2, while target_peer survives.
    {:ok, target} = GenServer.start(Muro.BeamMonitorsTest.Reg4Target, :ok)

    target_peer =
      spawn(fn ->
        Process.link(target)

        receive do
          :stop -> :ok
        end
      end)

    peer1 =
      spawn(fn ->
        receive do
          :stop -> :ok
        end
      end)

    peer2 =
      spawn(fn ->
        Process.link(peer1)

        receive do
          :stop -> :ok
        end
      end)

    Process.register(peer1, :muro_reg4_live_peer1)

    {:ok, caller} =
      GenServer.start(
        Muro.BeamMonitorsTest.Reg4Caller,
        {target, :muro_reg4_live_peer1, nil, false}
      )

    on_exit(fn ->
      for p <- [caller, peer2, peer1, target_peer, target] do
        if Process.alive?(p), do: Process.exit(p, :kill)
      end
    end)

    m_caller = Process.monitor(caller)
    m_p1 = Process.monitor(peer1)
    m_p2 = Process.monitor(peer2)
    m_tp = Process.monitor(target_peer)

    capture_log(fn ->
      GenServer.cast(caller, :go)

      assert_receive {:DOWN, ^m_caller, :process, ^caller, {:normal, {GenServer, :call, _}}}, 500
      assert_receive {:DOWN, ^m_p1, :process, ^peer1, {:normal, {GenServer, :call, _}}}, 500
      assert_receive {:DOWN, ^m_p2, :process, ^peer2, {:normal, {GenServer, :call, _}}}, 500
      refute_receive {:DOWN, ^m_tp, :process, ^target_peer, _}, 50
      assert Process.alive?(target_peer)
    end)
  end

  test "regression #5: Spec predicate ordering (<, <=, >, >=, min, max) matches Erlang/OTP term order on PIDs and references",
       %{tmp: tmp} do
    # A. Direct Spec.eval_predicate checks on all pairwise Erlang term ranks,
    #    nested structures, min/max, and fn-clause guards, compared against live OTP 29.
    {:ok, spec} =
      Spec.parse_string(
        """
        %{
          init: :ok,
          clients: [c1: [{:call, :get}]],
          invariant: fn st ->
            st.i < st.a and
              st.a < st.r1 and
              st.r1 < st.r2 and
              st.r2 < st.p1 and
              st.p1 < st.p2 and
              st.p2 < st.t0 and
              st.t0 < st.t1 and
              st.t1 < st.m and
              st.m < st.nil_list and
              st.nil_list < st.cons_list and
              st.r1 <= st.p1 and
              st.p1 >= st.r1 and
              st.p1 > st.r1 and
              st.t1 > st.p2 and
              min(st.r1, st.p1) == st.r1 and
              max(st.r1, st.p1) == st.p1 and
              min(st.p1, st.t1) == st.p1 and
              max(st.p1, st.t1) == st.t1 and
              min(st.a, st.r1) == st.a and
              max(st.a, st.r1) == st.r1 and
              {st.r1} < {st.p1} and
              [st.r1] < [st.p1] and
              %{k: st.r1} < %{k: st.p1}
          end,
          ensures: fn
            %{r1: r, p1: p, t1: t} when r < p and p < t -> true
            _ -> false
          end
        }
        """,
        "reg5_spec_order.exs"
      )

    state = %{
      i: 0,
      a: :z,
      r1: {:muro_ref, 1},
      r2: {:muro_ref, 2},
      p1: {:muro_pid, {:client, :c1}},
      p2: {:muro_pid, :srv},
      t0: {},
      t1: {1},
      m: %{},
      nil_list: [],
      cons_list: [1]
    }

    assert {:ok, true} == Spec.eval_predicate(spec.invariant, state)
    assert {:ok, true} == Spec.eval_predicate(spec.ensures, state)

    # Compare every pairwise comparison against live OTP 29 term order.
    live_terms = [0, :z, make_ref(), self(), {}, {1}, %{}, [], [1]]

    muro_terms = [
      0,
      :z,
      {:muro_ref, 1},
      {:muro_pid, :a},
      {},
      {1},
      %{},
      [],
      [1]
    ]

    {:ok, cmp_spec} =
      Spec.parse_string(
        """
        %{
          init: :ok,
          clients: [c1: [{:call, :get}]],
          invariant: fn st ->
            (st.x < st.y) == st.lt and
              (st.x <= st.y) == st.le and
              (st.x > st.y) == st.gt and
              (st.x >= st.y) == st.ge and
              (min(st.x, st.y) == st.x) == st.mn and
              (max(st.x, st.y) == st.x) == st.mx
          end
        }
        """,
        "reg5_pairwise.exs"
      )

    for {lx, mx} <- Enum.zip(live_terms, muro_terms),
        {ly, my} <- Enum.zip(live_terms, muro_terms) do
      st = %{
        x: mx,
        y: my,
        lt: lx < ly,
        le: lx <= ly,
        gt: lx > ly,
        ge: lx >= ly,
        mn: min(lx, ly) == lx,
        mx: max(lx, ly) == lx
      }

      assert {:ok, true} == Spec.eval_predicate(cmp_spec.invariant, st)
    end

    # B. End-to-end check_spec with invariant and ensures comparing ref, pid, and {1}.
    {_mod, beam} =
      compile_erl(
        tmp,
        "reg5_order_srv",
        ~S"""
        -module(reg5_order_srv).
        -behaviour(gen_server).
        -export([init/1, handle_call/3, handle_info/2]).
        init(_) -> {ok, #{ref => none, pid => none}}.
        handle_call(watch, {Pid, _Tag}, _S) ->
            Ref = erlang:monitor(process, Pid),
            {reply, ok, #{ref => Ref, pid => Pid}}.
        handle_info({'DOWN', _Ref, process, _Pid, _Reason}, S) -> {noreply, S}.
        """
      )

    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 init: :ok,
                 clients: [c1: [{:call, :watch, expect: :ok}]],
                 invariant: fn s ->
                   s.ref == :none or
                     (s.ref < s.pid and s.pid < {1} and
                        min(s.ref, s.pid) == s.ref and max(s.pid, {1}) == {1})
                 end,
                 ensures: fn s ->
                   s.ref < s.pid and s.pid < {1} and
                     min(s.pid, {1}) == s.pid and max(s.ref, s.pid) == s.pid
                 end
               }
               """,
               "reg5_e2e_order.exs"
             )
  end
end
