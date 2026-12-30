defmodule Muro.EmitElixirOrderTest do
  use ExUnit.Case, async: false

  alias Muro.Emit

  @moduletag timeout: 120_000

  setup do
    on_exit(fn ->
      for {mod, _} <- :code.all_loaded(),
          name = Atom.to_string(mod),
          String.starts_with?(name, "Elixir.OrderElixir") do
        :code.purge(mod)
        :code.delete(mod)
      end
    end)

    :ok
  end

  describe "default Elixir emit carries order checks beside runs" do
    test "meet, session-calls, computed, and value-protocols emit runs and session steppers together" do
      {meet, src} = emit!("examples/meet.muro")
      assert meet.kept() == 0
      refute src =~ "muro_fsm_"
      assert function_exported?(meet, :init, 2)
      assert function_exported?(meet, :step, 4)
      assert function_exported?(meet, :done?, 2)
      assert function_exported?(meet, :expected, 2)
      assert function_exported?(meet, :trace, 4)
      refute function_exported?(meet, :down, 3)

      ping = child(meet, "ping")
      assert ping.check_trace([{:recv, 0}, {:send, 1}], complete: true) == :ok
      assert {:error, {0, {:unexpected, _, _, -1}}} = ping.check_trace([{:recv, -1}])
      assert {:error, {0, {:unexpected, _, _, 0}}} = ping.check_trace([{:send, 0}])
      assert meet.trace("ping", [], [{:recv, 0}, {:send, 1}], true) == :ok
      assert {:error, {:unexpected, _, :done, 1}} = ping.send(:nope, 1)
      refute ping.done?(:nope)
      assert ping.expected(:nope) == :done

      assert child(meet, "back").check_trace([{:send, 1}, {:recv, 0}], complete: true) == :ok
      assert child(meet, "choice").check_trace([{:send, {:pick, :b0}}], complete: true) == :ok

      assert child(meet, "offered").check_trace([{:recv, {:pick, :b1}}, {:recv, 2}],
               complete: true
             ) == :ok

      assert child(meet, "box").check_trace([{:send, {:b0, %{"x" => 1, "y" => 2}}}],
               complete: true
             ) == :ok

      assert child(meet, "sized").check_trace([{:recv, 2}, {:send, [0, 1]}], complete: true) ==
               :ok

      assert child(meet, "window").check_trace([{:recv, 8}, {:send, 8}], complete: true) == :ok

      assert child(meet, "grant-end").check_trace([{:send, 5}, {:recv, 5}], complete: true) ==
               :ok

      {calls, _} = emit!("examples/session-calls.muro")
      assert calls.bump(4) == 5
      assert calls.kept() == 0
      stream = child(calls, "stream")
      assert stream.check_trace([{:send, 1}], args: [1]) == :ok
      assert {:error, {0, {:unexpected, _, _, 4}}} = stream.check_trace([{:send, 4}], args: [1])
      assert stream.check_trace([{:send, 0}, {:send, 1}, {:send, 2}], args: [0]) == :ok
      assert {:error, {0, {:unexpected, _, _, 1}}} = stream.check_trace([{:send, 1}], args: [0])

      {comp, _} = emit!("examples/computed.muro")
      assert comp.mark(:self) == true
      assert comp.mark(:other) == false
      assert comp.effective(:self) == {:just, true}
      answer = child(comp, "answer")
      assert answer.check_trace([{:send, {:just, true}}], complete: true) == :ok
      assert answer.check_trace([{:send, :nothing}], complete: true) == :ok

      assert {:error, {0, {:unexpected, _, {:send, {:data, "Maybe", _}}, :bogus}}} =
               answer.check_trace([{:send, :bogus}], complete: true)

      {vp, _} = emit!("examples/value-protocols.muro")
      server = child(vp, "server")
      assert server.check_trace([{:recv, :bytes}, {:send, :rst}], complete: true) == :ok
      assert server.check_trace([{:recv, :headers}, {:recv, :chunk}], complete: true) == :ok

      assert {:error, {1, {:unexpected, _, _, :go}}} =
               server.check_trace([{:recv, :bytes}, {:send, :go}], complete: true)
    end

    test "may-fail-free emits down/3 and child down/1,2" do
      {mod, src} = emit!("examples/may-fail-free.muro")
      refute src =~ "muro_fsm_"
      assert function_exported?(mod, :down, 3)

      srv = child(mod, "server-wait")
      assert srv.check_trace([:down], complete: true) == :ok
      assert srv.check_trace([{:recv, :ok}], complete: true) == :ok
      assert {:error, {0, {:unexpected, _, :down, :ok}}} = srv.check_trace([{:down, :ok}])
      assert mod.trace("server-wait", [], [:down], true) == :ok

      assert {:ok, s} = srv.down(srv.init())
      assert srv.done?(s)
      assert srv.expected(s) == :done
    end
  end

  describe "choreography and choreography-family monitors" do
    test "release-plan and two-phase-commit emit g_* functions and monitors" do
      {rp, src} = emit!("examples/release-plan.muro")
      assert rp.kept() == 0
      refute src =~ "muro_fsm_"

      for {fun, arity} <- [
            {:g_init, 1},
            {:g_step, 3},
            {:g_done?, 2},
            {:g_expected, 2},
            {:g_trace, 3}
          ] do
        assert function_exported?(rp, fun, arity)
      end

      plan = child(rp, "plan")

      full = [
        {:release, :front, :deploy},
        {:front, :release, :deployed},
        {:release, :worker, :deploy},
        {:worker, :release, :deployed}
      ]

      assert plan.check_trace(full, complete: true) == :ok
      assert rp.g_trace("plan", full, true) == :ok

      assert {:error, {0, {:unexpected, _, _, _}}} =
               plan.check_trace([{:release, :worker, :deploy}])

      assert {:error, {:trace, :nope}} = rp.g_trace("plan", :nope, true)

      for proj <- ["rf", "rw"] do
        assert child(rp, proj).check_trace([{:send, :tt}, {:recv, :tt}], complete: true) == :ok
      end

      {tpc, _} = emit!("examples/two-phase-commit.muro")
      assert tpc.kept() == 0
      mon = child(tpc, "two-phase-commit")
      s = mon.init()
      assert {:message, :coordinator, :alice, :prepare, :unit} = mon.expected(s)
      assert {:error, {:unexpected, _, _, _}} = mon.step(s, :alice, :bob, :nope)
    end

    test "release-rollout choreography family emits cf_* functions and Rollout child" do
      {rr, src} = emit!("examples/release-rollout.muro")
      assert rr.kept() == 0
      refute src =~ "muro_fsm_"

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
        assert function_exported?(rr, fun, arity)
      end

      roll = child(rr, "rollout")

      preamble = [
        {:shared, {:release, :registry, :publish}},
        {:shared, {:registry, :release, :published}}
      ]

      eu_full = [
        {:key, "eu", {:release, :front, :deploy}},
        {:key, "eu", {:front, :release, :deployed}},
        {:key, "eu", {:release, :worker, :deploy}},
        {:key, "eu", {:worker, :release, :deployed}},
        {:key, "eu", {:release, :keep}},
        {:key, "eu", {:release, :front, :keep}},
        {:key, "eu", {:release, :worker, :keep}}
      ]

      assert roll.check_trace(preamble ++ eu_full, complete: true) == :ok
      assert rr.cf_trace("rollout", preamble ++ eu_full, true) == :ok

      assert {:error, {0, {:key, "eu", {:preamble, _, _, _}}}} =
               roll.check_trace([{:key, "eu", {:release, :front, :deploy}}])
    end
  end

  describe "keyed-family dispatchers" do
    test "keyed-slots, keyed-commands, keyed-rollback, and keyed-publish emit dispatchers" do
      {slots, src} = emit!("examples/keyed-slots.muro")
      refute src =~ "muro_fsm_"

      disp = child(slots, "slots")
      srv = child(slots, "server-wait")

      assert disp.check_trace([
               {:arrive, "a", :init, 0},
               {:arrive, "a", :signal, 1},
               {:arrive, "b", :init, 0},
               {:resolved, 0},
               {:resolved, 1},
               {:resolved, 2}
             ]) == :ok

      assert disp.check_trace([
               {:arrive, "a", :init, 0},
               {:server, 0, :down},
               {:rerun, 0},
               {:server, 0, {:recv, :ok}},
               {:resolved, 0}
             ]) == :ok

      assert {:open, 0, st} = disp.arrive(disp.new(), "a", :init, 0)
      assert {:held, 1, st} = disp.arrive(st, "a", :signal, 1)
      assert disp.waiting_on(st, 1) == {:ok, %{ids: [0], kinds: [:init]}}
      assert {:ok, [{1, "a", :signal}], st2} = srv.finish(srv.init(), :down, st, 0)
      assert [%{id: 1, phase: :open}] = disp.snapshot(st2)
      assert {:ok, [], _} = disp.finish(st, 0, srv.init(), :down, :rerun)

      {cmd, _} = emit!("examples/keyed-commands.muro")
      c = child(cmd, "commands")

      assert c.check_trace([
               {:arrive, "k", :command, 0},
               {:arrive, "k", :command, 1},
               {:resolved, 0},
               {:resolved, 1}
             ]) == :ok

      {rb, _} = emit!("examples/keyed-rollback.muro")
      r = child(rb, "rollout")

      assert r.check_trace([
               {:arrive, "a", :front, 0},
               {:resolved, 0},
               {:revert, 0},
               {:resolved, 0},
               {:arrive, "a", :worker, 1},
               {:resolved, 1}
             ]) == :ok

      {pub, _} = emit!("examples/keyed-publish.muro")
      p = child(pub, "rollout")

      assert p.check_trace([
               {:arrive, "a", :drained, 0},
               {:resolved, 1},
               {:close_keys},
               {:resolved, 0}
             ]) == :ok
    end
  end

  describe "repr and session combined in one module" do
    test "repr_session.muro emits decode/encode, runs, and order checks together" do
      {mod, src} = emit!("test/fixtures/pytest_order/repr_session.muro")
      refute src =~ "muro_fsm_"
      assert mod.book() == 0
      assert {:ok, true, table} = mod.decode_bool(true)
      assert mod.encode_bool(true, table) == true

      ping = child(mod, "ping")
      assert ping.check_trace([{:recv, true}], complete: true) == :ok
      assert ping.check_trace([{:recv, false}], complete: true) == :ok
      assert {:error, {0, {:unexpected, _, _, "nope"}}} = ping.check_trace([{:recv, "nope"}])
      assert {:error, {0, {:unexpected, _, _, true}}} = ping.check_trace([{:send, true}])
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

      {mod, emitted} = emit_text!("clash.muro", src)
      refute emitted =~ "muro_fsm_"

      # User runs keep their exact names.
      assert mod.init() == 10
      assert mod.step(5) == 6
      assert mod.step_2() == 30
      assert mod.expected() == 40
      assert mod.trace() == 50
      assert mod.g_init() == 60
      assert mod.g_step() == 70
      assert mod.g_expected() == 80
      assert mod.g_trace() == 90
      assert mod.cf_init() == 100
      assert mod.cf_shared() == 110
      assert mod.cf_step() == 120
      assert mod.cf_expected_shared() == 130
      assert mod.cf_expected() == 140
      assert mod.cf_keys() == 150
      assert mod.cf_trace() == 160
      assert mod.muro_order_walk_2() == 170

      # Colliding order-check functions take deterministic numeric suffixes.
      assert function_exported?(mod, :init_2, 2)
      assert function_exported?(mod, :step_4, 4)
      assert function_exported?(mod, :done?, 2)
      assert function_exported?(mod, :expected_2, 2)
      assert function_exported?(mod, :trace_2, 4)
      assert function_exported?(mod, :g_init_2, 1)
      assert function_exported?(mod, :g_step_2, 3)
      assert function_exported?(mod, :g_done?, 2)
      assert function_exported?(mod, :g_expected_2, 2)
      assert function_exported?(mod, :g_trace_2, 3)
      assert function_exported?(mod, :cf_init_2, 1)
      assert function_exported?(mod, :cf_shared_2, 3)
      assert function_exported?(mod, :cf_step_2, 4)
      assert function_exported?(mod, :cf_expected_shared_2, 2)
      assert function_exported?(mod, :cf_expected_2, 3)
      assert function_exported?(mod, :cf_done?, 3)
      assert function_exported?(mod, :cf_keys_2, 2)
      assert function_exported?(mod, :cf_trace_2, 3)

      # Direct renamed parent API and child modules work end to end.
      assert mod.g_trace_2(
               "plan",
               [{:release, :registry, :publish}, {:release, :front, :deploy}],
               true
             ) == :ok

      assert child(mod, "ab").check_trace([{:send, :tt}], complete: true) == :ok

      assert child(mod, "plan").check_trace(
               [{:release, :registry, :publish}, {:release, :front, :deploy}],
               complete: true
             ) == :ok

      assert child(mod, "rollout").check_trace(
               [
                 {:shared, {:release, :registry, :publish}},
                 {:key, "eu", {:release, :front, :deploy}}
               ],
               complete: true
             ) == :ok
    end

    test "runs shadowing Kernel functions and sessions named muro_fsm_step compile and work" do
      src = """
      def length : run Π (n : Nat) → Nat := λ (n : Nat) → n
      def elem : run Π (a : Nat) → Π (b : Nat) → Nat := λ (a : Nat) → λ (b : Nat) → a
      def is_list : run Π (n : Nat) → Nat := λ (n : Nat) → suc n
      def down : run Nat := 7

      session muro_fsm_step := recv (n : Nat) (send (Vec Nat n) end)
      """

      {mod, emitted} = emit_text!("kernel_clash.muro", src)
      assert emitted =~ "import Kernel, except:"
      assert mod.length(3) == 3
      assert mod.elem(4, 5) == 4
      assert mod.is_list(2) == 3
      assert mod.down() == 7

      # The literal session name "muro_fsm_step" is preserved intact.
      sess = child(mod, "muro_fsm_step")
      assert sess.check_trace([{:recv, 2}, {:send, [0, 1]}], complete: true) == :ok

      assert {:error, {1, {:unexpected, _, {:send, {:vec, :nat, 2}}, [0]}}} =
               sess.check_trace([{:recv, 2}, {:send, [0]}], complete: true)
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

      {mod, _} = emit_text!("down_clash.muro", src)
      assert mod.down() == 11
      assert function_exported?(mod, :down_2, 3)
      assert child(mod, "server-wait").check_trace([:down], complete: true) == :ok
    end
  end

  describe "removed --backend fsm alias and CLI output" do
    test "--backend fsm is rejected as an unknown backend on CLI and Mix task" do
      assert {:raise, "", "unknown backend: fsm"} =
               Muro.CLI.Emit.run(["examples/meet.muro", "--backend", "fsm"])

      assert_raise Mix.Error, ~r/unknown backend: fsm/, fn ->
        Mix.Tasks.Muro.Emit.run(["examples/meet.muro", "--backend", "fsm"])
      end

      assert {:raise, "", "unknown backend: fsm"} =
               Muro.CLI.Init.run(["--backend", "fsm"])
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
      {:ok, half} = Muro.emit_file("examples/half_ok.muro", OrderElixirHalf)
      refute half =~ "Order checks"
      refute half =~ "muro_order_"
      refute half =~ "def init("

      {:ok, talk} = Muro.emit_file("examples/talk.muro", OrderElixirTalk)
      assert talk =~ "def kept do"
      refute talk =~ "Order checks"
      refute talk =~ "muro_order_"

      {:ok, bf} = Muro.emit_file("examples/bounded-fields.muro", OrderElixirBF)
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
      refute one =~ "/Users/"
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
          {"priv/muro/meet.muro", OrderElixirGen.Meet, "lib/host/meet.ex"}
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

  defp emit!(path) do
    id = System.unique_integer([:positive])
    mod = Module.concat(OrderElixir, :"M#{id}")
    {:ok, src} = Muro.emit_file(path, mod)
    Code.compile_string(src)
    {mod, src}
  end

  defp emit_text!(filename, text) do
    dir =
      Path.join(System.tmp_dir!(), "muro-order-elixir-#{System.unique_integer([:positive])}")

    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, filename)
    File.write!(path, text)
    emit!(path)
  end

  defp child(parent, name) do
    Module.concat(parent, Emit.elixir_alias(name))
  end
end
