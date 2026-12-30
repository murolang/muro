defmodule Muro.BeamUpgradeTest do
  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  alias Muro.Beam
  alias Muro.Beam.{Explorer, Lower, Reader, Spec}

  setup_all do
    tmp =
      Path.join(
        System.tmp_dir!(),
        "muro_beam_upgrade_test_#{System.unique_integer([:positive])}"
      )

    v1_dir = Path.join(tmp, "v1")
    v2_ok_dir = Path.join(tmp, "v2_ok")
    v2_bug_dir = Path.join(tmp, "v2_bug")
    v2_partial_dir = Path.join(tmp, "v2_partial")
    v2_no_cc_dir = Path.join(tmp, "v2_no_cc")
    ex_dir = Path.join(tmp, "ex")

    for d <- [v1_dir, v2_ok_dir, v2_bug_dir, v2_partial_dir, v2_no_cc_dir, ex_dir] do
      File.mkdir_p!(d)
    end

    # v1: stores #{free => N, reserved => R}
    v1_erl = Path.join(v1_dir, "res_server.erl")

    File.write!(v1_erl, ~S"""
    -module(res_server).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2]).

    init(Cap) ->
        {ok, #{free => Cap, reserved => 0}}.

    handle_call(reserve, _From, #{free := F, reserved := R} = S) when F > 0 ->
        {reply, true, S#{free := F - 1, reserved := R + 1}};
    handle_call(reserve, _From, S) ->
        {reply, false, S};
    handle_call(avail, _From, #{free := F} = S) ->
        {reply, F, S}.

    handle_cast(release, #{free := F, reserved := R} = S) when R > 0 ->
        {noreply, S#{free := F + 1, reserved := R - 1}};
    handle_cast(release, S) ->
        {noreply, S}.
    """)

    # v2_ok: changes schema to #{capacity => Cap, reserved => R, vsn => 2}
    v2_ok_erl = Path.join(v2_ok_dir, "res_server.erl")

    File.write!(v2_ok_erl, ~S"""
    -module(res_server).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2, code_change/3]).

    init(Cap) ->
        {ok, #{capacity => Cap, reserved => 0, vsn => 2}}.

    handle_call(reserve, _From, #{capacity := C, reserved := R} = S) when C - R > 0 ->
        {reply, true, S#{reserved := R + 1}};
    handle_call(reserve, _From, S) ->
        {reply, false, S};
    handle_call(avail, _From, #{capacity := C, reserved := R} = S) ->
        {reply, C - R, S}.

    handle_cast(release, #{reserved := R} = S) when R > 0 ->
        {noreply, S#{reserved := R - 1}};
    handle_cast(release, S) ->
        {noreply, S}.

    code_change(1, #{free := F, reserved := R}, migrate) ->
        {ok, migrate_v1(F, R)};
    code_change({down, 2}, #{capacity := C, reserved := R}, revert) ->
        {ok, #{free => C - R, reserved => R}}.

    migrate_v1(F, R) ->
        #{capacity => F + R, reserved => R, vsn => 2}.
    """)

    # v2_bug: forgets to add active `reserved` units into `capacity`
    v2_bug_erl = Path.join(v2_bug_dir, "res_server.erl")

    File.write!(v2_bug_erl, ~S"""
    -module(res_server).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2, code_change/3]).

    init(Cap) ->
        {ok, #{capacity => Cap, reserved => 0, vsn => 2}}.

    handle_call(reserve, _From, #{capacity := C, reserved := R} = S) when C - R > 0 ->
        {reply, true, S#{reserved := R + 1}};
    handle_call(reserve, _From, S) ->
        {reply, false, S};
    handle_call(avail, _From, #{capacity := C, reserved := R} = S) ->
        {reply, C - R, S}.

    handle_cast(release, #{reserved := R} = S) when R > 0 ->
        {noreply, S#{reserved := R - 1}};
    handle_cast(release, S) ->
        {noreply, S}.

    code_change(1, #{free := F, reserved := R}, migrate) ->
        {ok, #{capacity => F, reserved => R, vsn => 2}}.
    """)

    # v2_partial: forgets the R > 0 clause in code_change/3 (raises function_clause mid-flight)
    v2_partial_erl = Path.join(v2_partial_dir, "res_server.erl")

    File.write!(v2_partial_erl, ~S"""
    -module(res_server).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2, code_change/3]).

    init(Cap) ->
        {ok, #{capacity => Cap, reserved => 0, vsn => 2}}.

    handle_call(reserve, _From, #{capacity := C, reserved := R} = S) when C - R > 0 ->
        {reply, true, S#{reserved := R + 1}};
    handle_call(reserve, _From, S) ->
        {reply, false, S}.

    handle_cast(release, #{reserved := R} = S) when R > 0 ->
        {noreply, S#{reserved := R - 1}};
    handle_cast(release, S) ->
        {noreply, S}.

    code_change(1, #{free := F, reserved := 0}, migrate) ->
        {ok, #{capacity => F, reserved => 0, vsn => 2}}.
    """)

    # v2_no_cc: Erlang gen_server without code_change/3
    v2_no_cc_erl = Path.join(v2_no_cc_dir, "res_server.erl")

    File.write!(v2_no_cc_erl, """
    -module(res_server).
    -behaviour(gen_server).
    -export([init/1, handle_call/3]).

    init(Cap) -> {ok, Cap}.
    handle_call(avail, _From, S) -> {reply, S, S}.
    """)

    for {erl, out} <- [
          {v1_erl, v1_dir},
          {v2_ok_erl, v2_ok_dir},
          {v2_bug_erl, v2_bug_dir},
          {v2_partial_erl, v2_partial_dir},
          {v2_no_cc_erl, v2_no_cc_dir}
        ] do
      {:ok, :res_server} =
        :compile.file(String.to_charlist(erl), [
          :debug_info,
          {:outdir, String.to_charlist(out)},
          :return_errors
        ])
    end

    ex_src = Path.join(ex_dir, "quota_servers.ex")

    File.write!(ex_src, """
    defmodule Muro.BeamUpgradeFixtures.QuotaV1 do
      use GenServer

      @impl true
      def init(limit) when is_integer(limit) and limit >= 0 do
        {:ok, %{used: 0, limit: limit}}
      end

      @impl true
      def handle_call({:take, n}, _from, %{used: u, limit: l} = s) when u + n <= l do
        {:reply, :ok, %{s | used: u + n}}
      end

      def handle_call({:take, _n}, _from, s) do
        {:reply, :full, s}
      end

      def handle_call(:remaining, _from, %{used: u, limit: l} = s) do
        {:reply, l - u, s}
      end

      @impl true
      def handle_cast({:give_back, n}, %{used: u} = s) when u >= n do
        {:noreply, %{s | used: u - n}}
      end
    end

    defmodule Muro.BeamUpgradeFixtures.QuotaV2 do
      use GenServer

      @impl true
      def init(limit) when is_integer(limit) and limit >= 0 do
        {:ok, %{used: 0, remaining: limit, tag: :fresh}}
      end

      @impl true
      def handle_call({:take, n}, _from, %{used: u, remaining: rem} = s) when n <= rem do
        {:reply, :ok, %{s | used: u + n, remaining: rem - n}}
      end

      def handle_call({:take, _n}, _from, s) do
        {:reply, :full, s}
      end

      def handle_call(:remaining, _from, %{remaining: rem} = s) do
        {:reply, rem, s}
      end

      @impl true
      def handle_cast({:give_back, n}, %{used: u, remaining: rem} = s) when u >= n do
        {:noreply, %{s | used: u - n, remaining: rem + n}}
      end

      @impl true
      def code_change(1, %{used: u, limit: l}, tag) when is_atom(tag) do
        {:ok, %{used: u, remaining: l - u, tag: tag}}
      end
    end

    defmodule Muro.BeamUpgradeFixtures.DefaultCodeChangeV2 do
      use GenServer

      @impl true
      def init(limit), do: {:ok, %{used: 0, limit: limit}}

      @impl true
      def handle_call(:remaining, _from, %{used: u, limit: l} = s) do
        {:reply, l - u, s}
      end

      def handle_call({:take, n}, _from, %{used: u, limit: l} = s) when u + n <= l do
        {:reply, :ok, %{s | used: u + n}}
      end

      def handle_call({:take, _n}, _from, s), do: {:reply, :full, s}

      @impl true
      def handle_cast({:give_back, n}, %{used: u} = s) when u >= n do
        {:noreply, %{s | used: u - n}}
      end
    end
    """)

    prev_debug_info = Code.get_compiler_option(:debug_info)
    Code.put_compiler_option(:debug_info, true)

    {:ok, ex_mods, _diag} =
      try do
        Kernel.ParallelCompiler.compile_to_path([ex_src], ex_dir, return_diagnostics: true)
      after
        Code.put_compiler_option(:debug_info, prev_debug_info)
      end

    on_exit(fn ->
      :code.purge(:res_server)
      :code.delete(:res_server)

      for mod <- ex_mods do
        :code.purge(mod)
        :code.delete(mod)
      end

      File.rm_rf!(tmp)
    end)

    {:ok,
     tmp: tmp,
     v1_beam: Path.join(v1_dir, "res_server.beam"),
     v2_ok_beam: Path.join(v2_ok_dir, "res_server.beam"),
     v2_bug_beam: Path.join(v2_bug_dir, "res_server.beam"),
     v2_partial_beam: Path.join(v2_partial_dir, "res_server.beam"),
     v2_no_cc_beam: Path.join(v2_no_cc_dir, "res_server.beam"),
     ex_dir: ex_dir}
  end

  test "coherent same-module Erlang gen_server hot upgrade passes across in-flight calls and casts",
       %{v1_beam: v1_beam, v2_ok_beam: v2_ok_beam} do
    {:ok, spec} =
      Spec.parse_string("""
      %{
        module: :res_server,
        init: 1,
        clients: [
          c1: [
            {:call, :reserve},
            {:if_reply, true, [{:cast, :release}], []}
          ],
          c2: [
            {:call, :reserve},
            {:if_reply, true, [{:cast, :release}], []}
          ]
        ],
        invariant: fn s -> s.free >= 0 and s.reserved >= 0 and s.free + s.reserved == 1 end,
        upgrade: %{
          old_vsn: 1,
          extra: :migrate,
          migrates: fn old, new ->
            new.vsn == 2 and new.reserved == old.reserved and new.capacity - new.reserved == old.free
          end,
          invariant: fn s ->
            s.vsn == 2 and s.reserved >= 0 and s.reserved <= s.capacity and s.capacity == 1
          end,
          ensures: fn s -> s.vsn == 2 and s.capacity == 1 and s.reserved == 0 end
        }
      }
      """)

    assert {:ok, report} = Beam.check_spec([v1_beam], spec, to: v2_ok_beam)
    assert report.module == :res_server
    assert report.upgrade_module == :res_server
    assert report.states > 10
    assert report.transitions > 15
    assert Explorer.format_ok(report) =~ "beam res_server (upgrade): holds in "

    # Verify lowered Muro evaluation agrees with live BEAM VM on every v1, code_change, and v2 step.
    v1_bin = File.read!(v1_beam)
    v2_bin = File.read!(v2_ok_beam)

    load_beam_binary!(:res_server, v1_beam, v1_bin)

    for {key, res} <- report.evaluated,
        match?({t, _, _} when t in [:call, :cast], key) or match?({:init, _}, key) do
      assert res.value == run_v1_on_beam(:res_server, key)
    end

    load_beam_binary!(:res_server, v2_ok_beam, v2_bin)

    for {key, res} <- report.evaluated,
        match?({:code_change, _, _, _}, key) or
          match?({t, _, _} when t in [:v2_call, :v2_cast], key) do
      assert res.value == run_v2_on_beam(:res_server, key)
    end
  end

  test "unaligned code_change passes when idle but fails with shortest mid-flight trace under active reservation",
       %{v1_beam: v1_beam, v2_bug_beam: v2_bug_beam} do
    # Idle upgrade (reserved == 0): buggy code_change agrees with coherent code_change.
    {:ok, idle_spec} =
      Spec.parse_string("""
      %{
        module: :res_server,
        init: 1,
        clients: [
          c1: [{:call, :avail, expect: 1}]
        ],
        invariant: fn s -> s.free >= 0 end,
        upgrade: %{
          old_vsn: 1,
          extra: :migrate,
          invariant: fn s -> s.reserved <= s.capacity and s.capacity == 1 end,
          ensures: fn s -> s.capacity - s.reserved == 1 end
        }
      }
      """)

    assert {:ok, _} = Beam.check_spec([v1_beam], idle_spec, to: v2_bug_beam)

    # Active reservation + queued release: BFS finds shortest 3-step counterexample!
    {:ok, active_spec} =
      Spec.parse_string("""
      %{
        module: :res_server,
        init: 1,
        clients: [
          c1: [
            {:call, :reserve, expect: true},
            {:cast, :release},
            {:call, :avail, expect: 1}
          ]
        ],
        invariant: fn s -> s.free >= 0 and s.free + s.reserved == 1 end,
        upgrade: %{
          old_vsn: 1,
          extra: :migrate,
          invariant: fn s -> s.reserved <= s.capacity and s.capacity == 1 end
        }
      }
      """)

    assert {:violation, report} = Beam.check_spec([v1_beam], active_spec, to: v2_bug_beam)
    assert report.reason == "invariant failed: s.reserved <= s.capacity and s.capacity == 1"
    assert report.final_state == %{capacity: 0, reserved: 1, vsn: 2}

    trace = Explorer.format_violation(report)
    assert trace =~ "beam res_server (upgrade): violation"
    assert trace =~ "0. init(1) [res_server.erl:5]"
    assert trace =~ "1. c1 call :reserve -> true [res_server.erl:8]"
    assert trace =~ "2. code_change(1, state, :migrate) [res_server.erl:20]"
    assert trace =~ "capacity: 0"
    assert trace =~ "reserved: 1"
  end

  test "live OTP sys:suspend + code:load_binary + sys:change_code + sys:resume agrees with mid-flight mailbox exploration",
       %{v1_beam: v1_beam, v2_ok_beam: v2_ok_beam} do
    v1_bin = File.read!(v1_beam)
    v2_bin = File.read!(v2_ok_beam)

    load_beam_binary!(:res_server, v1_beam, v1_bin)
    {:ok, pid} = :gen_server.start_link(:res_server, 1, [])

    try do
      # Step 1: c1 reserves under v1 -> state is #{free => 0, reserved => 1}.
      assert :gen_server.call(pid, :reserve) == true
      assert :sys.get_state(pid) == %{free: 0, reserved: 1}

      # Step 2: suspend server so incoming messages stay queued in its real OTP mailbox.
      assert :ok == :sys.suspend(pid)

      # Step 3: enqueue an asynchronous release cast AND a blocking synchronous reserve call!
      :ok = :gen_server.cast(pid, :release)
      caller = Task.async(fn -> :gen_server.call(pid, :reserve) end)
      wait_until_mailbox_len!(pid, 2)

      # Step 4: load v2 code and run OTP sys:change_code + sys:resume with both messages in flight!
      load_beam_binary!(:res_server, v2_ok_beam, v2_bin)
      assert :ok == :sys.change_code(pid, :res_server, 1, :migrate)
      assert :sys.get_state(pid) == %{capacity: 1, reserved: 1, vsn: 2}
      assert :ok == :sys.resume(pid)

      # Step 5: v2 pops queued `release` cast then queued `reserve` call, unblocking `caller` with `true`!
      assert Task.await(caller, 5_000) == true
      live_final_state = :sys.get_state(pid)
      assert live_final_state == %{capacity: 1, reserved: 1, vsn: 2}

      # Verify Muro.Beam explores this exact schedule and agrees on the final v2 state!
      {:ok, spec} =
        Spec.parse_string("""
        %{
          module: :res_server,
          init: 1,
          clients: [
            c1: [{:call, :reserve}, {:if_reply, true, [{:cast, :release}], []}],
            c2: [{:call, :reserve}]
          ],
          invariant: fn s -> s.free >= 0 and s.free + s.reserved == 1 end,
          upgrade: %{
            old_vsn: 1,
            extra: :migrate,
            invariant: fn s -> s.vsn == 2 and s.reserved <= s.capacity and s.capacity == 1 end
          }
        }
        """)

      assert {:ok, report} = Beam.check_spec([v1_beam], spec, to: v2_ok_beam)

      assert report.evaluated[{:code_change, 1, %{free: 0, reserved: 1}, :migrate}].value ==
               {:ok, %{capacity: 1, reserved: 1, vsn: 2}}

      assert report.evaluated[{:v2_cast, :release, %{capacity: 1, reserved: 1, vsn: 2}}].value ==
               {:noreply, %{capacity: 1, reserved: 0, vsn: 2}}

      assert report.evaluated[{:v2_call, :reserve, %{capacity: 1, reserved: 0, vsn: 2}}].value ==
               {:reply, true, live_final_state}
    after
      if Process.alive?(pid), do: :gen_server.stop(pid)
    end
  end

  test "Elixir GenServer upgrade supports multi-beam module selection and default use GenServer code_change/3",
       %{ex_dir: ex_dir} do
    v1_beam = Path.join(ex_dir, "Elixir.Muro.BeamUpgradeFixtures.QuotaV1.beam")
    v2_beam = Path.join(ex_dir, "Elixir.Muro.BeamUpgradeFixtures.QuotaV2.beam")
    def_cc_beam = Path.join(ex_dir, "Elixir.Muro.BeamUpgradeFixtures.DefaultCodeChangeV2.beam")

    # 1. Multi-beam selection via spec.module + spec.upgrade.module (no --to needed when names differ)
    {:ok, spec} =
      Spec.parse_string("""
      %{
        module: Muro.BeamUpgradeFixtures.QuotaV1,
        init: 2,
        clients: [
          c1: [{:call, {:take, 1}, expect: :ok}, {:cast, {:give_back, 1}}],
          c2: [{:call, {:take, 1}, expect: :ok}, {:call, :remaining}]
        ],
        invariant: fn s -> s.used >= 0 and s.used <= s.limit end,
        ensures: fn s -> s.used == 1 and s.limit == 2 end,
        upgrade: %{
          module: Muro.BeamUpgradeFixtures.QuotaV2,
          old_vsn: 1,
          extra: :migrated,
          migrates: fn old, new ->
            new.used == old.used and new.remaining == old.limit - old.used and new.tag == :migrated
          end,
          invariant: fn s -> s.used >= 0 and s.remaining >= 0 and s.used + s.remaining == 2 end,
          ensures: fn s -> s.used == 1 and s.remaining == 1 and s.tag == :migrated end
        }
      }
      """)

    assert {:ok, report} = Beam.check_spec([v1_beam, v2_beam], spec)

    assert Explorer.format_ok(report) =~
             "beam Muro.BeamUpgradeFixtures.QuotaV1 -> Muro.BeamUpgradeFixtures.QuotaV2 (upgrade): holds in "

    # 2. Elixir `use GenServer` without user-defined `def code_change/3` keeps single-module
    #    --print-muro free of boilerplate while working as a `--to` target via default {:ok, state}!
    assert {:ok, single_muro} = Beam.print_muro([def_cc_beam])
    refute single_muro =~ "beam_code_change"

    {:ok, def_cc_spec} =
      Spec.parse_string("""
      %{
        module: Muro.BeamUpgradeFixtures.QuotaV1,
        init: 2,
        clients: [
          c1: [{:call, {:take, 2}, expect: :ok}, {:call, :remaining, expect: 0}]
        ],
        invariant: fn s -> s.used <= s.limit end,
        ensures: fn s -> s.used == 2 and s.limit == 2 end
      }
      """)

    assert {:ok, def_report} = Beam.check_spec([v1_beam], def_cc_spec, to: def_cc_beam)
    assert def_report.upgrade_module == Muro.BeamUpgradeFixtures.DefaultCodeChangeV2

    # Default `use GenServer` code_change/3 uses module_file:1 rather than a stdlib gen_server.ex line.
    assert {:ok, def_ir} = Reader.read_file(def_cc_beam)
    assert def_ir.code_change == nil
    assert def_ir.default_code_change.file =~ "quota_servers.ex"
    assert def_ir.default_code_change.line == 1
    assert [%{file: cc_clause_file, line: cc_clause_line}] = def_ir.default_code_change.clauses
    assert cc_clause_file =~ "quota_servers.ex"
    assert cc_clause_line == 1

    # Shared top-level `ensures` (without `upgrade.ensures`) still checks complete pre-upgrade (:v1)
    # runs, even when v2's `code_change/3` masks the state so every upgraded run satisfies `ensures`.
    mask_v2_src = Path.join(ex_dir, "mask_ensures_v2.ex")

    File.write!(mask_v2_src, """
    defmodule Muro.BeamUpgradeFixtures.MaskEnsuresV2 do
      use GenServer

      @impl true
      def init(limit), do: {:ok, %{used: 0, limit: limit}}

      @impl true
      def handle_call({:take, _n}, _from, s), do: {:reply, :ok, s}

      @impl true
      def handle_cast({:give_back, _n}, s), do: {:noreply, s}

      @impl true
      def code_change(_old_vsn, %{limit: l}, _extra), do: {:ok, %{used: 0, limit: l}}
    end
    """)

    prev_debug_info = Code.get_compiler_option(:debug_info)
    Code.put_compiler_option(:debug_info, true)

    {:ok, [mask_mod], _} =
      try do
        Kernel.ParallelCompiler.compile_to_path([mask_v2_src], ex_dir, return_diagnostics: true)
      after
        Code.put_compiler_option(:debug_info, prev_debug_info)
      end

    try do
      mask_v2_beam = Path.join(ex_dir, "Elixir.Muro.BeamUpgradeFixtures.MaskEnsuresV2.beam")

      {:ok, shared_ensures_spec} =
        Spec.parse_string("""
        %{
          module: Muro.BeamUpgradeFixtures.QuotaV1,
          init: 2,
          clients: [
            c1: [{:call, {:take, 1}, expect: :ok}]
          ],
          ensures: fn s -> s.used == 0 end
        }
        """)

      assert {:violation, pre_v} =
               Beam.check_spec([v1_beam], shared_ensures_spec, to: mask_v2_beam)

      assert pre_v.reason == "ensures failed: s.used == 0"
      assert pre_v.final_state == %{used: 1, limit: 2}
      refute Enum.any?(pre_v.trace, &(&1.kind == :code_change))
    after
      :code.purge(mask_mod)
      :code.delete(mask_mod)
    end
  end

  test "catches unhandled state in code_change/3 (function_clause) and migrates relation failures",
       %{v1_beam: v1_beam, v2_partial_beam: v2_partial_beam, v2_ok_beam: v2_ok_beam} do
    {:ok, spec} =
      Spec.parse_string("""
      %{
        module: :res_server,
        init: 1,
        clients: [
          c1: [{:call, :reserve, expect: true}]
        ],
        upgrade: %{
          old_vsn: 1,
          extra: :migrate
        }
      }
      """)

    assert {:violation, report} = Beam.check_spec([v1_beam], spec, to: v2_partial_beam)
    assert report.reason == "code_change/3 raised function_clause"
    trace = Explorer.format_violation(report)
    assert trace =~ "c1 call :reserve -> true"
    assert trace =~ "code_change(1, state, :migrate) [no matching clause]"

    # Relational `migrates` predicate failure on code_change/3
    {:ok, bad_mig_spec} =
      Spec.parse_string("""
      %{
        module: :res_server,
        init: 1,
        clients: [c1: [{:call, :avail, expect: 1}]],
        upgrade: %{
          old_vsn: 1,
          extra: :migrate,
          migrates: fn old, new -> new.capacity == old.free + 99 end
        }
      }
      """)

    assert {:violation, mig_v} = Beam.check_spec([v1_beam], bad_mig_spec, to: v2_ok_beam)
    assert mig_v.reason == "migrates failed: new.capacity == old.free + 99"
  end

  test "supports downgrade {down, Vsn} tuples in code_change/3 and round-trips beam_code_change in --print-muro",
       %{v2_ok_beam: v2_ok_beam} do
    assert {:ok, muro_src} = Beam.print_muro([v2_ok_beam])
    assert muro_src =~ "-- code_change/3 clause 1:"
    assert muro_src =~ "-- code_change/3 clause 2:"
    assert muro_src =~ "def fn_migrate_v1_2 :"
    assert muro_src =~ "def beam_code_change :"
    assert {:ok, parsed} = Muro.Parser.parse(muro_src)
    assert :ok == Muro.Check.check_sig(parsed, fuel: Beam.default_fuel())

    {:ok, lowered} = Beam.lower_file(v2_ok_beam)

    assert {:ok, %{clause_index: 2, value: {:ok, %{free: 2, reserved: 1}}}} =
             Lower.eval_code_change(
               lowered,
               {:down, 2},
               %{capacity: 3, reserved: 1, vsn: 2},
               :revert
             )
  end

  test "refuses missing code_change/3 on target, bad code_change/3 return shapes, side effects, and invalid CLI/spec flags",
       %{tmp: tmp, v1_beam: v1_beam, v2_ok_beam: v2_ok_beam, v2_no_cc_beam: v2_no_cc_beam} do
    # 1. Target Erlang gen_server without exported code_change/3 is refused
    {:ok, base_spec} =
      Spec.parse_string("""
      %{
        init: 1,
        clients: [c1: [{:call, :avail}]]
      }
      """)

    assert {:error, no_cc_msg} = Beam.check_spec([v1_beam], base_spec, to: v2_no_cc_beam)
    assert no_cc_msg =~ "res_server: upgrade target must export code_change/3"

    # 2. Bad return shape ({error, Reason}) and side effects in code_change/3 (or its helper) are refused
    inline_refusals = [
      {"bad_cc_ret",
       """
       -module(bad_cc_ret).
       -behaviour(gen_server).
       -export([init/1, handle_call/3, code_change/3]).
       init(S) -> {ok, S}.
       handle_call(get, _From, S) -> {reply, S, S}.
       code_change(_Old, _S, _Extra) -> {error, cannot_upgrade}.
       """,
       ["unsupported code_change/3 return shape", "bad_cc_ret:code_change/3", "bad_cc_ret.erl:6"]},
      {"bad_cc_ets",
       """
       -module(bad_cc_ets).
       -behaviour(gen_server).
       -export([init/1, handle_call/3, code_change/3]).
       init(S) -> {ok, S}.
       handle_call(get, _From, S) -> {reply, S, S}.
       code_change(_Old, S, _Extra) -> {ok, load_tab(S)}.
       load_tab(S) -> ets:lookup(tab, S).
       """, ["ets:lookup/2", "bad_cc_ets:load_tab/1", "bad_cc_ets.erl:7"]}
    ]

    for {name, src, needles} <- inline_refusals do
      erl = Path.join(tmp, "#{name}.erl")
      File.write!(erl, src)

      {:ok, _} =
        :compile.file(String.to_charlist(erl), [
          :debug_info,
          {:outdir, String.to_charlist(tmp)},
          :return_errors
        ])

      assert {:error, msg} = Reader.read_file(Path.join(tmp, "#{name}.beam"))

      for needle <- needles do
        assert msg =~ needle, "expected #{inspect(needle)} in #{msg}"
      end
    end

    # 3. Spec validation errors for :upgrade
    assert {:error, u_map_err} =
             Spec.parse_string("%{init: 0, clients: [c1: []], upgrade: :nope}")

    assert u_map_err =~ ":upgrade must be a map literal"

    assert {:error, u_key_err} =
             Spec.parse_string("%{init: 0, clients: [c1: []], upgrade: %{bogus: 1}}")

    assert u_key_err =~ "unknown :upgrade key :bogus"

    assert {:error, u_arity_err} =
             Spec.parse_string(
               "%{init: 0, clients: [c1: []], upgrade: %{migrates: fn s -> s == 0 end}}"
             )

    assert u_arity_err =~ "predicate must take 2 arguments"

    {:ok, orphan_upgrade_spec} =
      Spec.parse_string("%{init: 1, clients: [c1: [{:call, :avail}]], upgrade: %{old_vsn: 1}}")

    assert {:error, orphan_err} = Beam.check_spec([v1_beam], orphan_upgrade_spec)
    assert orphan_err =~ "spec declares :upgrade, but no upgrade target was given"

    # 4. CLI tests with --to
    spec_file = Path.join(tmp, "upgrade_cli_spec.exs")

    File.write!(spec_file, """
    %{
      module: :res_server,
      init: 1,
      clients: [
        c1: [{:call, :reserve, expect: true}, {:cast, :release}, {:call, :avail, expect: 1}]
      ],
      invariant: fn s -> s.free >= 0 and s.free + s.reserved == 1 end,
      upgrade: %{
        old_vsn: 1,
        extra: :migrate,
        invariant: fn s -> s.vsn == 2 and s.reserved <= s.capacity and s.capacity == 1 end,
        ensures: fn s -> s.vsn == 2 and s.reserved == 0 end
      }
    }
    """)

    {out, err, code} =
      cli(["lower", "--from", "beam", v1_beam, "--to", v2_ok_beam, "--spec", spec_file])

    assert code == 0
    assert err == ""
    assert out =~ "beam res_server (upgrade): holds in "

    v2_bug_beam = Path.join(tmp, "v2_bug/res_server.beam")

    {_out, err, code} =
      cli(["lower", "--from", "beam", v1_beam, "--to", v2_bug_beam, "--spec", spec_file])

    assert code == 1
    assert err =~ "beam res_server (upgrade): violation"
    assert err =~ "code_change(1, state, :migrate)"

    {_, err, code} =
      cli(["lower", "--from", "beam", v1_beam, "--to", v2_ok_beam, "--print-muro"])

    assert code == 1
    assert err =~ "--print-muro and --to do not combine"

    {_, err, code} = cli(["lower", "--from", "rust", "foo.rs", "--to", v2_ok_beam])
    assert code == 1
    assert err =~ "--to is only valid with --from beam"
  end

  test "refuses hot upgrade when v2 introduces effects, handle_info, timers, or extended returns",
       %{tmp: tmp, v1_beam: v1_beam} do
    spec_src = """
    %{
      module: :res_server,
      init: 1,
      clients: [
        c1: [{:call, :avail, expect: 1}, {:cast, :release}]
      ],
      upgrade: %{
        old_vsn: 1,
        extra: :migrate
      }
    }
    """

    {:ok, spec} = Spec.parse_string(spec_src, "up_v2_world.exs")

    v2_variants = [
      {"v2_fx_info",
       ~S"""
       -module(res_server).
       -behaviour(gen_server).
       -export([init/1, handle_call/3, handle_cast/2, handle_info/2, code_change/3]).
       init(Cap) -> {ok, #{free => Cap, reserved => 0}}.
       handle_call(avail, _From, #{free := F} = S) -> {reply, F, S}.
       handle_cast(release, S) ->
           erlang:send_after(-1, nonexistent_server, boom),
           gen_server:cast(nonexistent_server, boom),
           {noreply, S}.
       handle_info(_Msg, S) -> {noreply, S}.
       code_change(1, S, migrate) ->
           gen_server:cast(nonexistent_server, boom),
           {ok, S}.
       """},
      {"v2_cc_fx_only",
       ~S"""
       -module(res_server).
       -behaviour(gen_server).
       -export([init/1, handle_call/3, handle_cast/2, code_change/3]).
       init(Cap) -> {ok, #{free => Cap, reserved => 0}}.
       handle_call(avail, _From, #{free := F} = S) -> {reply, F, S}.
       handle_cast(release, S) -> {noreply, S}.
       code_change(1, S, migrate) ->
           gen_server:cast(nonexistent_server, upgraded),
           {ok, S}.
       """},
      {"v2_stop_return",
       ~S"""
       -module(res_server).
       -behaviour(gen_server).
       -export([init/1, handle_call/3, handle_cast/2, code_change/3]).
       init(Cap) -> {ok, #{free => Cap, reserved => 0}}.
       handle_call(avail, _From, #{free := F} = S) -> {reply, F, S}.
       handle_cast(release, S) -> {stop, normal, S}.
       code_change(1, S, migrate) -> {ok, S}.
       """},
      {"v2_timeout_via_helper",
       ~S"""
       -module(res_server).
       -behaviour(gen_server).
       -export([init/1, handle_call/3, handle_cast/2, code_change/3]).
       init(Cap) -> {ok, #{free => Cap, reserved => 0}}.
       handle_call(avail, _From, #{free := F} = S) -> reply_later(F, S).
       handle_cast(release, S) -> {noreply, S}.
       code_change(1, S, migrate) -> {ok, S}.
       reply_later(F, S) ->
           Res = {reply, F, S, 0},
           Res.
       """}
    ]

    for {dir_name, src} <- v2_variants do
      dir = Path.join(tmp, dir_name)
      File.mkdir_p!(dir)
      erl = Path.join(dir, "res_server.erl")
      File.write!(erl, src)

      {:ok, :res_server} =
        :compile.file(String.to_charlist(erl), [
          :debug_info,
          {:outdir, String.to_charlist(dir)},
          :return_errors
        ])

      v2_beam = Path.join(dir, "res_server.beam")
      {:ok, lowered_v2} = Beam.lower_file(v2_beam, upgrade_target: true)
      assert Lower.needs_world?(lowered_v2), "expected #{dir_name} to require World"

      assert {:error, msg} = Beam.check_spec([v1_beam], spec, to: v2_beam)

      assert msg =~
               "hot upgrade with handle_info, terminate, timers, timeouts, monitors, links, exits, From, or effects is not supported"
    end
  end

  test "pure hot upgrade accepts data tuples tagged :stop, :noreply, or :reply inside classic returns",
       %{tmp: tmp} do
    dir = Path.join(tmp, "pure_data_stop")
    File.mkdir_p!(dir)
    erl = Path.join(dir, "data_stop_srv.erl")

    File.write!(erl, ~S"""
    -module(data_stop_srv).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2, code_change/3]).

    init(S) -> {ok, S}.

    handle_call(status, _From, S) when S =/= {stop, 99} ->
        Tag = make_tag(S),
        {reply, Tag, S};
    handle_call(extra, _From, S) ->
        {reply, {reply, a, b, c}, S}.

    handle_cast(mark, S) ->
        {noreply, {noreply, S, 0}}.

    code_change(1, S, _Extra) ->
        {ok, S}.

    make_tag(S) -> {stop, S}.
    """)

    {:ok, :data_stop_srv} =
      :compile.file(String.to_charlist(erl), [
        :debug_info,
        {:outdir, String.to_charlist(dir)},
        :return_errors
      ])

    beam = Path.join(dir, "data_stop_srv.beam")
    {:ok, lowered} = Beam.lower_file(beam, upgrade_target: true)
    refute lowered.may_extended?
    refute Lower.needs_world?(lowered)

    {:ok, spec} =
      Spec.parse_string(
        """
        %{
          module: :data_stop_srv,
          init: 1,
          clients: [
            c1: [
              {:call, :status, expect: {:stop, 1}},
              {:call, :extra, expect: {:reply, :a, :b, :c}},
              {:cast, :mark},
              {:call, :status, expect: {:stop, {:noreply, 1, 0}}}
            ]
          ],
          upgrade: %{old_vsn: 1, extra: []}
        }
        """,
        "data_stop.exs"
      )

    assert {:ok, report} = Beam.check_spec([beam], spec, to: beam)
    assert report.states > 0
  end

  # -- Helpers ----------------------------------------------------------------

  defp load_beam_binary!(mod, path, bin) do
    :code.purge(mod)
    {:module, ^mod} = :code.load_binary(mod, String.to_charlist(path), bin)
    :ok
  end

  defp wait_until_mailbox_len!(pid, expected, attempts \\ 100) do
    case Process.info(pid, :message_queue_len) do
      {:message_queue_len, n} when n >= expected ->
        :ok

      _ when attempts > 0 ->
        Process.sleep(5)
        wait_until_mailbox_len!(pid, expected, attempts - 1)

      other ->
        flunk("expected mailbox length >= #{expected}, got #{inspect(other)}")
    end
  end

  defp run_v1_on_beam(mod, {:init, arg}), do: mod.init(arg)
  defp run_v1_on_beam(mod, {:call, msg, state}), do: mod.handle_call(msg, {self(), :tag}, state)
  defp run_v1_on_beam(mod, {:cast, msg, state}), do: mod.handle_cast(msg, state)

  defp run_v2_on_beam(mod, {:code_change, old_vsn, state, extra}),
    do: mod.code_change(old_vsn, state, extra)

  defp run_v2_on_beam(mod, {:v2_call, msg, state}),
    do: mod.handle_call(msg, {self(), :tag}, state)

  defp run_v2_on_beam(mod, {:v2_cast, msg, state}), do: mod.handle_cast(msg, state)

  defp cli(argv) do
    parent = self()

    stdout =
      capture_io(fn ->
        stderr =
          capture_io(:stderr, fn ->
            send(parent, {:code, Muro.CLI.main(argv)})
          end)

        send(parent, {:stderr, stderr})
      end)

    assert_received {:stderr, stderr}
    assert_received {:code, code}
    {stdout, stderr, code}
  end
end
