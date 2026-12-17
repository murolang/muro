defmodule Muro.EmitElixirOrderTest do
  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  alias Muro.Emit

  @moduletag timeout: 120_000

  setup do
    on_exit(fn ->
      for {mod, _} <- :code.all_loaded(),
          name = Atom.to_string(mod),
          String.starts_with?(name, "Elixir.OrderParity") do
        :code.purge(mod)
        :code.delete(mod)
      end
    end)

    :ok
  end

  describe "session parity between legacy --backend fsm and default Elixir emit" do
    test "meet, indexed, recursive, session-calls, computed, and value-protocols match on every event" do
      {old_meet, new_meet, new_src} = emit_pair!("examples/meet.muro")
      assert new_meet.kept() == 0
      refute new_src =~ "muro_fsm_"
      assert function_exported?(new_meet, :init, 2)
      assert function_exported?(new_meet, :step, 4)
      assert function_exported?(new_meet, :done?, 2)
      assert function_exported?(new_meet, :expected, 2)
      assert function_exported?(new_meet, :trace, 4)
      refute function_exported?(new_meet, :down, 3)

      for {session, traces} <- [
            {"ping",
             [
               [],
               [{:recv, 0}],
               [{:recv, 0}, {:send, 1}],
               [{:recv, -1}],
               [{:send, 0}],
               [{:recv, 0}, {:send, 1}, {:recv, 2}]
             ]},
            {"back", [[{:send, 1}, {:recv, 0}], [{:recv, 0}], [{:send, 1}]]},
            {"choice",
             [[{:send, {:pick, :b0}}], [{:send, {:pick, :b1}}, {:send, 3}], [{:send, :b0}]]},
            {"offered", [[{:recv, {:pick, :b1}}, {:recv, 2}], [{:recv, {:pick, :b0}}]]},
            {"box", [[{:send, {:b0, %{"x" => 1, "y" => 2}}}], [{:send, %{}}]]},
            {"sized", [[{:recv, 2}, {:send, [0, 1]}], [{:recv, 2}, {:send, [0]}]]},
            {"window", [[{:recv, 8}, {:send, 8}], [{:recv, 8}, {:send, 9}]]},
            {"grant-end", [[{:send, 5}, {:recv, 5}], [{:send, 5}, {:recv, 6}]]}
          ] do
        old_child = child(old_meet, session)
        new_child = child(new_meet, session)

        for trace <- traces do
          assert new_child.check_trace(trace) == old_child.check_trace(trace)

          assert new_child.check_trace(trace, complete: true) ==
                   old_child.check_trace(trace, complete: true)

          assert new_meet.trace(session, [], trace, true) ==
                   old_meet.muro_fsm_trace(session, [], trace, true)

          assert walk_session(new_child, trace) == walk_session(old_child, trace)
        end

        assert new_child.send(:nope, 1) == old_child.send(:nope, 1)
        assert new_child.done?(:nope) == old_child.done?(:nope)
        assert new_child.expected(:nope) == old_child.expected(:nope)
      end

      {old_calls, new_calls, _} = emit_pair!("examples/session-calls.muro")
      assert new_calls.bump(4) == 5
      assert new_calls.kept() == 0

      for {args, trace} <- [
            {[1], [{:send, 4}]},
            {[0], [{:send, 0}, {:send, 1}, {:send, 2}]},
            {[0], [{:send, 1}]}
          ] do
        old_stream = child(old_calls, "stream")
        new_stream = child(new_calls, "stream")

        assert new_stream.check_trace(trace, args: args) ==
                 old_stream.check_trace(trace, args: args)

        assert new_stream.check_trace(trace, args: args, complete: true) ==
                 old_stream.check_trace(trace, args: args, complete: true)
      end

      {old_comp, new_comp, _} = emit_pair!("examples/computed.muro")
      assert new_comp.mark(:self) == true
      assert new_comp.mark(:other) == false
      assert new_comp.effective(:self) == {:just, true}

      for trace <- [
            [{:recv, :self}, {:send, 1}],
            [{:recv, :other}],
            [{:recv, :other}, {:send, 1}],
            [{:recv, :bogus}]
          ] do
        assert child(new_comp, "answer").check_trace(trace, complete: true) ==
                 child(old_comp, "answer").check_trace(trace, complete: true)
      end

      {old_vp, new_vp, _} = emit_pair!("examples/value-protocols.muro")

      for trace <- [
            [{:recv, :bytes}, {:send, :rst}],
            [{:recv, :headers}, {:recv, :eof}],
            [{:recv, :bytes}, {:send, :go}]
          ] do
        assert child(new_vp, "server").check_trace(trace, complete: true) ==
                 child(old_vp, "server").check_trace(trace, complete: true)
      end
    end

    test "may-fail-free emits down/3 and child down/1,2 matching legacy fsm" do
      {old_mod, new_mod, new_src} = emit_pair!("examples/may-fail-free.muro")
      refute new_src =~ "muro_fsm_"
      assert function_exported?(new_mod, :down, 3)

      old_srv = child(old_mod, "server-wait")
      new_srv = child(new_mod, "server-wait")

      for trace <- [
            [:down],
            [{:recv, :ok}],
            [{:down, :ok}],
            [:down, {:recv, :ok}],
            [{:send, :ok}]
          ] do
        assert new_srv.check_trace(trace) == old_srv.check_trace(trace)

        assert new_srv.check_trace(trace, complete: true) ==
                 old_srv.check_trace(trace, complete: true)

        assert new_mod.trace("server-wait", [], trace, true) ==
                 old_mod.muro_fsm_trace("server-wait", [], trace, true)
      end

      assert {:ok, s_old} = old_srv.down(old_srv.init())
      assert {:ok, s_new} = new_srv.down(new_srv.init())
      assert new_srv.done?(s_new) == old_srv.done?(s_old)
      assert new_srv.expected(s_new) == old_srv.expected(s_old)
    end
  end

  describe "choreography and choreography-family parity" do
    test "release-plan and two-phase-commit monitors match legacy fsm, including g_trace/3" do
      {old_rp, new_rp, new_src} = emit_pair!("examples/release-plan.muro")
      assert new_rp.kept() == 0
      refute new_src =~ "muro_fsm_"

      for {fun, arity} <- [
            {:g_init, 1},
            {:g_step, 3},
            {:g_done?, 2},
            {:g_expected, 2},
            {:g_trace, 3}
          ] do
        assert function_exported?(new_rp, fun, arity)
      end

      old_plan = child(old_rp, "plan")
      new_plan = child(new_rp, "plan")

      traces = [
        [],
        [{:release, :front, :deploy}, {:front, :release, :deployed}],
        [
          {:release, :front, :deploy},
          {:front, :release, :deployed},
          {:release, :worker, :deploy},
          {:worker, :release, :deployed}
        ],
        [{:release, :front, :deploy}, {:release, :worker, :deploy}],
        [{:release, :worker, :deploy}],
        [:junk]
      ]

      for trace <- traces do
        assert new_plan.check_trace(trace) == old_plan.check_trace(trace)

        assert new_plan.check_trace(trace, complete: true) ==
                 old_plan.check_trace(trace, complete: true)

        assert new_rp.g_trace("plan", trace, false) ==
                 old_rp.muro_fsm_g_trace("plan", trace, false)

        assert new_rp.g_trace("plan", trace, true) ==
                 old_rp.muro_fsm_g_trace("plan", trace, true)
      end

      assert new_rp.g_trace("plan", :nope, true) == old_rp.muro_fsm_g_trace("plan", :nope, true)

      for proj <- ["rf", "rw"] do
        assert child(new_rp, proj).check_trace([{:send, :tt}, {:recv, :tt}], complete: true) ==
                 child(old_rp, proj).check_trace([{:send, :tt}, {:recv, :tt}], complete: true)
      end

      {old_tpc, new_tpc, _} = emit_pair!("examples/two-phase-commit.muro")
      assert new_tpc.kept() == 0
      old_mon = child(old_tpc, "two-phase-commit")
      new_mon = child(new_tpc, "two-phase-commit")

      s_old = old_mon.init()
      s_new = new_mon.init()
      assert new_mon.expected(s_new) == old_mon.expected(s_old)
      assert new_mon.step(s_new, :alice, :bob, :nope) == old_mon.step(s_old, :alice, :bob, :nope)
    end

    test "release-rollout choreography family matches legacy fsm, including cf_* functions" do
      {old_rr, new_rr, new_src} = emit_pair!("examples/release-rollout.muro")
      assert new_rr.kept() == 0
      refute new_src =~ "muro_fsm_"

      for {fun, arity} <- [
            {:cf_init, 1},
            {:cf_shared, 3},
            {:cf_step, 4},
            {:cf_expected_shared, 2},
            {:cf_expected, 3},
            {:cf_done?, 3},
            {:cf_keys, 2},
            {:cf_trace, 3}
          ] do
        assert function_exported?(new_rr, fun, arity)
      end

      old_roll = child(old_rr, "rollout")
      new_roll = child(new_rr, "rollout")

      preamble = [
        {:shared, {:release, :registry, :publish}},
        {:shared, {:registry, :release, :published}}
      ]

      eu_full = [
        {:key, "eu", {:release, :front, :deploy}},
        {:key, "eu", {:front, :release, :deployed}},
        {:key, "eu", {:release, :worker, :deploy}},
        {:key, "eu", {:worker, :release, :deployed}}
      ]

      traces = [
        [],
        [{:key, "eu", {:release, :front, :deploy}}],
        preamble,
        preamble ++ eu_full,
        preamble ++ Enum.take(eu_full, 2) ++ [{:key, "us", {:release, :front, :deploy}}],
        preamble ++ [{:shared, {:release, :registry, :publish}}],
        [:bad_event]
      ]

      for trace <- traces do
        assert new_roll.check_trace(trace) == old_roll.check_trace(trace)

        assert new_roll.check_trace(trace, complete: true) ==
                 old_roll.check_trace(trace, complete: true)

        assert new_rr.cf_trace("rollout", trace, true) ==
                 old_rr.muro_fsm_cf_trace("rollout", trace, true)
      end
    end
  end

  describe "keyed-family parity" do
    test "keyed-slots, keyed-commands, keyed-rollback, and keyed-publish match legacy fsm" do
      {old_slots, new_slots, new_src} = emit_pair!("examples/keyed-slots.muro")
      refute new_src =~ "muro_fsm_"

      old_disp = child(old_slots, "slots")
      new_disp = child(new_slots, "slots")
      old_srv = child(old_slots, "server-wait")
      new_srv = child(new_slots, "server-wait")

      traces = [
        [
          {:arrive, "a", :init, 0},
          {:arrive, "a", :signal, 1},
          {:arrive, "b", :init, 0},
          {:resolved, 0},
          {:resolved, 1},
          {:resolved, 2}
        ],
        [
          {:arrive, "a", :init, 0},
          {:server, 0, :down},
          {:rerun, 0},
          {:server, 0, {:recv, :ok}},
          {:resolved, 0}
        ],
        [{:arrive, "a", :init, 0}, {:arrive, "a", :signal, 1}, {:resolved, 1}],
        [{:arrive, "a", :init, 0}, {:resolved, 0}, {:arrive, "a", :init, 0}],
        [{:arrive, "a", :init, 0}, {:arrive, "a", :signal, 1}, {:withdraw, 1}, {:resolved, 0}],
        [{:arrive, "a", :init, 0}, {:server, 0, :down}]
      ]

      for trace <- traces do
        assert new_disp.check_trace(trace) == old_disp.check_trace(trace)
      end

      assert {:open, 0, o_st} = old_disp.arrive(old_disp.new(), "a", :init, 0)
      assert {:open, 0, n_st} = new_disp.arrive(new_disp.new(), "a", :init, 0)
      assert {:held, 1, o_st} = old_disp.arrive(o_st, "a", :signal, 1)
      assert {:held, 1, n_st} = new_disp.arrive(n_st, "a", :signal, 1)
      assert new_disp.waiting_on(n_st, 1) == old_disp.waiting_on(o_st, 1)
      assert new_disp.snapshot(n_st) == old_disp.snapshot(o_st)

      assert {:ok, o_rel, o_st2} = old_srv.finish(old_srv.init(), :down, o_st, 0)
      assert {:ok, n_rel, n_st2} = new_srv.finish(new_srv.init(), :down, n_st, 0)
      assert n_rel == o_rel
      assert new_disp.snapshot(n_st2) == old_disp.snapshot(o_st2)

      assert {:ok, [], _} = new_disp.finish(n_st, 0, new_srv.init(), :down, :rerun)

      assert new_disp.finish(n_st, 0, new_srv.init(), :down, :rerun) ==
               old_disp.finish(o_st, 0, old_srv.init(), :down, :rerun)

      {old_cmd, new_cmd, _} = emit_pair!("examples/keyed-commands.muro")
      old_c = child(old_cmd, "commands")
      new_c = child(new_cmd, "commands")

      for trace <- [
            [{:arrive, "k", :cmd, 0}, {:arrive, "k", :cmd, 1}, {:resolved, 0}, {:resolved, 1}],
            [{:arrive, "k", :cmd, 0}, {:arrive, "k", :cmd, 1}, {:resolved, 1}]
          ] do
        assert new_c.check_trace(trace) == old_c.check_trace(trace)
      end

      {old_rb, new_rb, _} = emit_pair!("examples/keyed-rollback.muro")
      old_r = child(old_rb, "rollout")
      new_r = child(new_rb, "rollout")

      for trace <- [
            [
              {:arrive, "a", :front, 0},
              {:resolved, 0},
              {:revert, 0},
              {:resolved, 0},
              {:arrive, "a", :worker, 1},
              {:resolved, 1}
            ],
            [
              {:arrive, "a", :front, 0},
              {:resolved, 0},
              {:arrive, "a", :worker, 1},
              {:resolved, 1},
              {:revert, 1}
            ],
            [
              {:arrive, "a", :front, 0},
              {:resolved, 0},
              {:arrive, "a", :worker, 1},
              {:revert, 0}
            ]
          ] do
        assert new_r.check_trace(trace) == old_r.check_trace(trace)
      end

      {old_pub, new_pub, _} = emit_pair!("examples/keyed-publish.muro")
      old_p = child(old_pub, "rollout")
      new_p = child(new_pub, "rollout")

      for trace <- [
            [
              {:arrive, "a", :drained, 0},
              {:resolved, 0},
              {:close_keys},
              {:resolved, 0}
            ],
            [
              {:arrive, "a", :drained, 0},
              {:close_keys},
              {:arrive, "b", :drained, 0}
            ]
          ] do
        assert new_p.check_trace(trace) == old_p.check_trace(trace)
      end
    end
  end

  describe "repr and session combined in one module" do
    test "repr_session.muro emits decode/encode, runs, and order checks together" do
      {old_mod, new_mod, new_src} = emit_pair!("test/fixtures/pytest_order/repr_session.muro")
      refute new_src =~ "muro_fsm_"
      assert new_mod.book() == 0
      assert {:ok, true, table} = new_mod.decode_bool(true)
      assert new_mod.encode_bool(true, table) == true

      old_ping = child(old_mod, "ping")
      new_ping = child(new_mod, "ping")

      for trace <- [[{:recv, true}], [{:recv, false}], [{:recv, "nope"}], [{:send, true}]] do
        assert new_ping.check_trace(trace, complete: true) ==
                 old_ping.check_trace(trace, complete: true)
      end
    end
  end

  describe "name clash avoidance and deterministic renaming" do
    test "runs named after order-check functions keep their names and colliding checks take _2, _3, ..." do
      src = """
      def init : run Nat := 10
      def step : run Π (n : Nat) → Nat := λ (n : Nat) → suc n
      def step_2 : run Nat := step_3
      def step_3 : run internal Nat := 30
      def expected : run Nat := 40
      def trace : run Nat := 50
      def g_init : run Nat := 60
      def g_step : run Nat := 70
      def g_expected : run Nat := 80
      def g_trace : run Nat := 90
      def cf_init : run Nat := 100
      def cf_shared : run Nat := 110
      def cf_step : run Nat := 120
      def cf_expected_shared : run Nat := 130
      def cf_expected : run Nat := 140
      def cf_keys : run Nat := 150
      def cf_trace : run Nat := 160
      def muro_order_walk : run Nat := 170

      choreography plan
        roles release shared, registry shared, front
        release -> registry : publish
        release -> front : deploy

      session ab := seen release with front in plan
      family rollout : plan per key
      """

      {old_mod, new_mod, new_src} = emit_text_pair!("clash.muro", src)
      refute new_src =~ "muro_fsm_"

      # User runs keep their exact names.
      assert new_mod.init() == 10
      assert new_mod.step(5) == 6
      assert new_mod.step_2() == 30
      assert new_mod.expected() == 40
      assert new_mod.trace() == 50
      assert new_mod.g_init() == 60
      assert new_mod.g_step() == 70
      assert new_mod.g_expected() == 80
      assert new_mod.g_trace() == 90
      assert new_mod.cf_init() == 100
      assert new_mod.cf_shared() == 110
      assert new_mod.cf_step() == 120
      assert new_mod.cf_expected_shared() == 130
      assert new_mod.cf_expected() == 140
      assert new_mod.cf_keys() == 150
      assert new_mod.cf_trace() == 160
      assert new_mod.muro_order_walk_2() == 170

      # Colliding order-check functions take deterministic numeric suffixes.
      assert function_exported?(new_mod, :init_2, 2)
      assert function_exported?(new_mod, :step_4, 4)
      assert function_exported?(new_mod, :done?, 2)
      assert function_exported?(new_mod, :expected_2, 2)
      assert function_exported?(new_mod, :trace_2, 4)
      assert function_exported?(new_mod, :g_init_2, 1)
      assert function_exported?(new_mod, :g_step_2, 3)
      assert function_exported?(new_mod, :g_done?, 2)
      assert function_exported?(new_mod, :g_expected_2, 2)
      assert function_exported?(new_mod, :g_trace_2, 3)
      assert function_exported?(new_mod, :cf_init_2, 1)
      assert function_exported?(new_mod, :cf_shared_2, 3)
      assert function_exported?(new_mod, :cf_step_2, 4)
      assert function_exported?(new_mod, :cf_expected_shared_2, 2)
      assert function_exported?(new_mod, :cf_expected_2, 3)
      assert function_exported?(new_mod, :cf_done?, 3)
      assert function_exported?(new_mod, :cf_keys_2, 2)
      assert function_exported?(new_mod, :cf_trace_2, 3)

      # Direct renamed parent API and child modules behave identically to legacy fsm.
      assert new_mod.g_trace_2(
               "plan",
               [{:release, :registry, :publish}, {:release, :front, :deploy}],
               true
             ) ==
               :ok

      assert child(new_mod, "ab").check_trace([{:send, :tt}], complete: true) ==
               child(old_mod, "ab").check_trace([{:send, :tt}], complete: true)

      assert child(new_mod, "plan").check_trace(
               [{:release, :registry, :publish}, {:release, :front, :deploy}],
               complete: true
             ) ==
               child(old_mod, "plan").check_trace(
                 [{:release, :registry, :publish}, {:release, :front, :deploy}],
                 complete: true
               )

      assert child(new_mod, "rollout").check_trace(
               [
                 {:shared, {:release, :registry, :publish}},
                 {:key, "eu", {:release, :front, :deploy}}
               ],
               complete: true
             ) ==
               child(old_mod, "rollout").check_trace(
                 [
                   {:shared, {:release, :registry, :publish}},
                   {:key, "eu", {:release, :front, :deploy}}
                 ],
                 complete: true
               )
    end

    test "runs shadowing Kernel functions and sessions named muro_fsm_step compile and work" do
      src = """
      def length : run Π (n : Nat) → Nat := λ (n : Nat) → n
      def elem : run Π (a : Nat) → Π (b : Nat) → Nat := λ (a : Nat) → λ (b : Nat) → a
      def is_list : run Π (n : Nat) → Nat := λ (n : Nat) → suc n
      def down : run Nat := 7

      session muro_fsm_step := recv (n : Nat) (send (Vec Nat n) end)
      """

      {old_mod, new_mod, new_src} = emit_text_pair!("kernel_clash.muro", src)
      assert new_src =~ "import Kernel, except:"
      assert new_mod.length(3) == 3
      assert new_mod.elem(4, 5) == 4
      assert new_mod.is_list(2) == 3
      assert new_mod.down() == 7

      # The literal session name "muro_fsm_step" is preserved intact.
      old_sess = child(old_mod, "muro_fsm_step")
      new_sess = child(new_mod, "muro_fsm_step")

      assert new_sess.check_trace([{:recv, 2}, {:send, [0, 1]}], complete: true) == :ok

      assert new_sess.check_trace([{:recv, 2}, {:send, [0]}], complete: true) ==
               old_sess.check_trace([{:recv, 2}, {:send, [0]}], complete: true)
    end

    test "a run named down in a marked may-fail book renames the order-check down/3 to down_2/3" do
      src = """
      data Report : Type where
        ok : Report

      def down : run Nat := 11

      session task-work := send Report end
      session server-wait := recv Report end
      conform task : task-work := put ok done
      conform server : server-wait :=
        get (r : Report) done
        fail
          done
      meet free : server with task may fail buffer 1
      """

      {old_mod, new_mod, _} = emit_text_pair!("down_clash.muro", src)
      assert new_mod.down() == 11
      assert function_exported?(new_mod, :down_2, 3)

      assert child(new_mod, "server-wait").check_trace([:down], complete: true) ==
               child(old_mod, "server-wait").check_trace([:down], complete: true)
    end
  end

  describe "deprecated --backend fsm alias and CLI output" do
    test "--backend fsm prints the deprecation notice on stderr and legacy code on stdout" do
      {:ok, legacy} = Muro.emit_fsm("examples/meet.muro", MeetFsm)
      {:ok, stdout, stderr} = Muro.CLI.Emit.run(["examples/meet.muro", "--backend", "fsm"])

      assert String.trim_trailing(stdout) == String.trim_trailing(legacy)
      assert stdout =~ "defmodule MeetFsm do"
      assert stdout =~ "def muro_fsm_init("
      refute stdout =~ "deprecated"
      assert stderr == Muro.CLI.Emit.fsm_deprecation_notice()
      assert stderr =~ "--backend fsm is deprecated"

      stderr_mix =
        capture_io(:stderr, fn ->
          stdout_mix =
            capture_io(fn ->
              assert Mix.Tasks.Muro.Emit.run(["examples/meet.muro", "--backend", "fsm"]) == :ok
            end)

          assert String.trim_trailing(stdout_mix) == String.trim_trailing(legacy)
          refute stdout_mix =~ "deprecated"
        end)

      assert stderr_mix =~ "--backend fsm is deprecated"
    end

    test "default elixir emit prints combined code on stdout and empty stderr" do
      {:ok, stdout, stderr} = Muro.CLI.Emit.run(["examples/meet.muro"])
      assert stderr == ""
      assert stdout =~ "defmodule Meet do"
      assert stdout =~ "def kept do"
      assert stdout =~ "def init(key, args) do"
      assert stdout =~ "defmodule Ping do"
      refute stdout =~ "muro_fsm_"
    end

    test "books without protocols and books with unsupported sessions keep runs without order checks" do
      {:ok, half} = Muro.emit_file("examples/half_ok.muro", OrderParityHalf)
      refute half =~ "Order checks"
      refute half =~ "muro_order_"
      refute half =~ "def init("

      {:ok, talk} = Muro.emit_file("examples/talk.muro", OrderParityTalk)
      assert talk =~ "def kept do"
      refute talk =~ "Order checks"
      refute talk =~ "muro_order_"

      {:ok, bf} = Muro.emit_file("examples/bounded-fields.muro", OrderParityBF)
      assert bf =~ "def slotOf("
      refute bf =~ "Order checks"
    end

    test "emit_file produces identical text from two working directories" do
      {:ok, once} = Muro.emit_file("examples/meet.muro", Meet)
      {:ok, twice} = Muro.emit_file("examples/meet.muro", Meet)
      assert once == twice
      assert once =~ "examples/meet.muro:4 session ping: first recv Nat"
      refute once =~ File.cwd!()

      abs = Path.expand("examples/meet.muro")

      one =
        File.cd!(System.tmp_dir!(), fn ->
          {:ok, src} = Muro.emit_file(abs, Meet)
          src
        end)

      other =
        File.cd!(Path.join(System.tmp_dir!(), ".."), fn ->
          {:ok, src} = Muro.emit_file(abs, Meet)
          src
        end)

      assert one == other
      assert one =~ "meet.muro:4 session ping:"
      refute one =~ File.cwd!()
    end

    test "muro gen writes the combined elixir module and --check accepts it" do
      dir =
        Path.join(System.tmp_dir!(), "muro-gen-order-#{System.unique_integer([:positive])}")

      File.mkdir_p!(Path.join(dir, "priv/muro"))
      File.mkdir_p!(Path.join(dir, "lib/host"))
      on_exit(fn -> File.rm_rf!(dir) end)

      File.cp!("examples/meet.muro", Path.join(dir, "priv/muro/meet.muro"))
      version = Mix.Tasks.Muro.version()

      File.write!(Path.join(dir, "muro.exs"), """
      [
        muro: #{inspect(version)},
        modules: [
          {"priv/muro/meet.muro", OrderParityGen.Meet, "lib/host/meet.ex"}
        ]
      ]
      """)

      assert {:ok, manifest} = Muro.Manifest.load(dir)
      assert {:ok, results} = Muro.Gen.generate(manifest, dir, version)
      assert "written lib/host/meet.ex" in results
      assert :ok = Muro.Gen.check(manifest, dir, version)

      written = File.read!(Path.join(dir, "lib/host/meet.ex"))
      assert written =~ "def kept do"
      assert written =~ "defmodule Ping do"
      assert written =~ "priv/muro/meet.muro:4 session ping:"
      refute written =~ "muro_fsm_"
    end
  end

  defp emit_pair!(path) do
    id = System.unique_integer([:positive])
    old_mod = Module.concat(OrderParityOld, :"M#{id}")
    new_mod = Module.concat(OrderParityNew, :"M#{id}")

    {:ok, old_src} = Muro.emit_fsm(path, old_mod)
    {:ok, new_src} = Muro.emit_file(path, new_mod)

    Code.compile_string(old_src)
    Code.compile_string(new_src)

    {old_mod, new_mod, new_src}
  end

  defp emit_text_pair!(filename, text) do
    dir =
      Path.join(System.tmp_dir!(), "muro-order-parity-#{System.unique_integer([:positive])}")

    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, filename)
    File.write!(path, text)
    emit_pair!(path)
  end

  defp child(parent, name) do
    Module.concat(parent, Emit.elixir_alias(name))
  end

  defp walk_session(mod, trace) do
    Enum.reduce_while(trace, {:ok, mod.init(), []}, fn {dir, val}, {:ok, st, acc} ->
      exp = mod.expected(st)
      done = mod.done?(st)

      res =
        case dir do
          :send -> mod.send(st, val)
          :recv -> mod.recv(st, val)
        end

      case res do
        {:ok, next} ->
          {:cont, {:ok, next, acc ++ [{exp, done, :ok, mod.expected(next), mod.done?(next)}]}}

        {:error, reason} ->
          {:halt, {:error, acc ++ [{exp, done, {:error, reason}}]}}
      end
    end)
    |> case do
      {:ok, _st, log} -> {:ok, log}
      {:error, log} -> {:error, log}
    end
  end
end
