defmodule Muro.BeamTest do
  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  alias Muro.Beam
  alias Muro.Beam.{Explorer, Reader, Spec}

  @fixture_dir "test/fixtures/beam"

  setup_all do
    tmp = Path.join(System.tmp_dir!(), "muro_beam_test_#{System.unique_integer([:positive])}")
    File.mkdir_p!(tmp)

    erlc = System.find_executable("erlc") || raise "erlc not found on PATH"

    erl_files =
      Path.wildcard(Path.join(@fixture_dir, "**/*.erl"))
      |> Enum.sort()

    for erl <- erl_files do
      {out, 0} = System.cmd(erlc, ["+debug_info", "-o", tmp, erl], stderr_to_stdout: true)
      assert out == "" or not String.contains?(out, "error"), "erlc failed for #{erl}:\n#{out}"
    end

    ex_files =
      Path.wildcard(Path.join(@fixture_dir, "**/*.ex"))
      |> Enum.sort()

    prev_debug_info = Code.get_compiler_option(:debug_info)
    Code.put_compiler_option(:debug_info, true)

    {:ok, ex_mods, _diag} =
      try do
        Kernel.ParallelCompiler.compile_to_path(ex_files, tmp, return_diagnostics: true)
      after
        Code.put_compiler_option(:debug_info, prev_debug_info)
      end

    # Load Erlang fixture modules into the BEAM VM for agreement tests.
    erl_mods =
      for erl <- erl_files do
        mod = erl |> Path.basename(".erl") |> String.to_atom()
        beam_path = Path.join(tmp, "#{mod}.beam")
        bin = File.read!(beam_path)
        {:module, ^mod} = :code.load_binary(mod, String.to_charlist(beam_path), bin)
        mod
      end

    on_exit(fn ->
      for mod <- erl_mods ++ ex_mods do
        :code.purge(mod)
        :code.delete(mod)
      end

      File.rm_rf!(tmp)
    end)

    {:ok, tmp: tmp}
  end

  # -- Erlang gen_server fixtures --------------------------------------------

  test "buggy Erlang check-then-act stock_server fails with shortest BFS trace and source lines",
       %{tmp: tmp} do
    beam = Path.join(tmp, "stock_bug.beam")
    spec = Path.join(@fixture_dir, "stock_bug.exs")

    assert {:violation, report} = Beam.check([beam], spec)
    assert report.module == :stock_bug
    assert report.reason == "invariant failed: state.stock >= 0"
    assert report.final_state == %{stock: -1}
    assert report.states > 0
    assert report.transitions > 0

    trace = Explorer.format_violation(report)
    assert trace =~ "beam stock_bug: violation (invariant failed: state.stock >= 0)"

    assert trace =~
             "explored #{report.states} reachable states, #{report.transitions} transitions"

    assert trace =~ "0. init(1) [test/fixtures/beam/stock_bug.erl:5]"
    assert trace =~ "state: %{stock: 1}"
    assert trace =~ "c1 call :available -> true [test/fixtures/beam/stock_bug.erl:8]"
    assert trace =~ "c2 call :available -> true [test/fixtures/beam/stock_bug.erl:8]"
    assert trace =~ "c1 call :reserve -> :ok [test/fixtures/beam/stock_bug.erl:10]"
    assert trace =~ "c2 call :reserve -> :ok [test/fixtures/beam/stock_bug.erl:10]"
    assert trace =~ "state: %{stock: -1}"
    assert trace =~ "violation: invariant failed: state.stock >= 0"

    # Shortest violation has exactly 5 visible callback steps: init + 2 available + 2 reserve.
    callback_steps = Enum.filter(report.trace, &(&1.kind in [:init, :call, :cast]))
    assert length(callback_steps) == 5
  end

  test "correct Erlang atomic stock_server passes with exact state and transition counts", %{
    tmp: tmp
  } do
    beam = Path.join(tmp, "stock_ok.beam")
    spec = Path.join(@fixture_dir, "stock_ok.exs")

    assert {:ok, report} = Beam.check([beam], spec)
    assert report.module == :stock_ok
    assert report.states == 10
    assert report.transitions == 12

    line = Explorer.format_ok(report)
    assert line == "beam stock_ok: holds in 10 reachable states, 12 transitions"
  end

  # -- Elixir GenServer fixtures ---------------------------------------------

  test "buggy Elixir lost-update CounterBug fails ensures with trace lines into .ex file", %{
    tmp: tmp
  } do
    beam = Path.join(tmp, "Elixir.Muro.BeamFixtures.CounterBug.beam")
    spec = Path.join(@fixture_dir, "counter_bug.exs")

    assert {:violation, report} = Beam.check([beam], spec)
    assert report.module == Muro.BeamFixtures.CounterBug
    assert report.reason == "ensures failed: state.value == 2"

    assert report.final_state == %{
             __struct__: Muro.BeamFixtures.CounterBug,
             value: 1,
             writes: 2
           }

    trace = Explorer.format_violation(report)

    assert trace =~
             "beam Muro.BeamFixtures.CounterBug: violation (ensures failed: state.value == 2)"

    assert trace =~ "0. init(0) [test/fixtures/beam/counter_bug.ex:7]"
    assert trace =~ "c1 call :get -> 0 [test/fixtures/beam/counter_bug.ex:12]"
    assert trace =~ "c2 call :get -> 0 [test/fixtures/beam/counter_bug.ex:12]"
    assert trace =~ "c1 call {:put, 1} -> :ok [test/fixtures/beam/counter_bug.ex:16]"
    assert trace =~ "c2 call {:put, 1} -> :ok [test/fixtures/beam/counter_bug.ex:16]"
    assert trace =~ "violation: ensures failed: state.value == 2"
  end

  test "correct Elixir atomic CounterOk passes with structs, local helper, calls, and casts", %{
    tmp: tmp
  } do
    beam = Path.join(tmp, "Elixir.Muro.BeamFixtures.CounterOk.beam")
    spec = Path.join(@fixture_dir, "counter_ok.exs")

    assert {:ok, report} = Beam.check([beam], spec)
    assert report.module == Muro.BeamFixtures.CounterOk
    assert report.states == 17
    assert report.transitions == 22

    line = Explorer.format_ok(report)

    assert line ==
             "beam Muro.BeamFixtures.CounterOk: holds in 17 reachable states, 22 transitions"
  end

  # -- OTP mailbox order, branching, expect, bounds --------------------------

  test "per-sender FIFO holds for casts while cross-sender interleavings are explored", %{
    tmp: tmp
  } do
    beam = Path.join(tmp, "pure_ops.beam")

    # c1 sends two casts: push 1 then push 2.
    # Because c1's casts are FIFO, 2 is ALWAYS pushed after 1 (so final list starts with 2,
    # never [1, 2]). c2 pushes 9 concurrently, which can interleave at any position.
    {:ok, spec_fifo} =
      Spec.parse_string("""
      %{
        module: :pure_ops,
        init: [],
        clients: [
          c1: [{:cast, {:push, 1}}, {:cast, {:push, 2}}],
          c2: [{:cast, {:push, 9}}]
        ],
        invariant: fn s ->
          case s.items do
            [1, 2] -> false
            [1, 2, 9] -> false
            [1, 9, 2] -> false
            [9, 1, 2] -> false
            _ -> true
          end
        end,
        ensures: fn s -> length(s.items) == 3 end
      }
      """)

    assert {:ok, report} = Beam.check_spec([beam], spec_fifo)
    assert report.states > 0

    # Cross-sender interleaving: c2's 9 CAN land between c1's 1 and 2, producing [2, 9, 1].
    {:ok, spec_interleave} =
      Spec.parse_string("""
      %{
        module: :pure_ops,
        init: [],
        clients: [
          c1: [{:cast, {:push, 1}}, {:cast, {:push, 2}}],
          c2: [{:cast, {:push, 9}}]
        ],
        ensures: fn s -> s.items != [2, 9, 1] end
      }
      """)

    assert {:violation, v} = Beam.check_spec([beam], spec_interleave)
    assert v.final_state.items == [2, 9, 1]
    trace = Explorer.format_violation(v)
    assert trace =~ "c1 cast {:push, 1} -> :noreply [test/fixtures/beam/pure_ops.erl:34]"
    assert trace =~ "c2 cast {:push, 9} -> :noreply [test/fixtures/beam/pure_ops.erl:34]"
    assert trace =~ "c1 cast {:push, 2} -> :noreply [test/fixtures/beam/pure_ops.erl:34]"
  end

  test "nondeterministic :branch explores both branches and reports branch choice on failure", %{
    tmp: tmp
  } do
    beam = Path.join(tmp, "stock_bug.beam")

    {:ok, spec} =
      Spec.parse_string("""
      %{
        module: :stock_bug,
        init: 1,
        clients: [
          c1: [
            {:branch,
              [{:call, :available}],
              [{:call, :reserve}, {:call, :reserve}]}
          ]
        ],
        invariant: fn s -> s.stock >= 0 end
      }
      """)

    assert {:violation, v} = Beam.check_spec([beam], spec)
    assert v.final_state == %{stock: -1}
    trace = Explorer.format_violation(v)
    assert trace =~ "c1 branch 2"
    assert trace =~ "invariant failed: s.stock >= 0"
  end

  test "call expect pattern catches unexpected replies", %{tmp: tmp} do
    beam = Path.join(tmp, "stock_ok.beam")

    {:ok, spec} =
      Spec.parse_string("""
      %{
        module: :stock_ok,
        init: 1,
        clients: [
          c1: [{:call, :reserve, expect: :ok}],
          c2: [{:call, :reserve, expect: :ok}]
        ]
      }
      """)

    assert {:violation, v} = Beam.check_spec([beam], spec)
    assert v.reason =~ "reply mismatch"
    assert v.reason =~ "expected :ok"
    assert v.reason =~ "{:error, :out_of_stock}"
  end

  test "exceeding --max-states or running out of --fuel is refused, never accepted", %{tmp: tmp} do
    beam = Path.join(tmp, "stock_ok.beam")
    spec = Path.join(@fixture_dir, "stock_ok.exs")

    assert {:error, msg} = Beam.check([beam], spec, max_states: 3)
    assert msg =~ "more than 3 reachable states"
    assert msg =~ "not acceptance"

    assert {:error, fuel_msg} = Beam.check([beam], spec, fuel: 5)
    assert fuel_msg =~ "out of fuel"
  end

  # -- Refusal tests ---------------------------------------------------------

  test "refuses out-of-subset BEAM constructs with construct, module, fn/arity, and file:line",
       %{tmp: tmp} do
    cases = [
      {"refuse_handle_info.beam",
       ["handle_info/2", "refuse_handle_info:handle_info/2", "refuse_handle_info.erl:14"]},
      {"Elixir.Muro.BeamFixtures.RefuseHandleInfoEx.beam",
       [
         "handle_info/2",
         "Muro.BeamFixtures.RefuseHandleInfoEx:handle_info/2",
         "refuse_handle_info_ex.ex:11"
       ]},
      {"refuse_send.beam",
       ["send operator (!)", "refuse_send:handle_call/3", "refuse_send.erl:9"]},
      {"refuse_receive.beam",
       ["receive expression", "refuse_receive:handle_call/3", "refuse_receive.erl:9"]},
      {"refuse_spawn.beam", ["spawn", "refuse_spawn:handle_call/3", "refuse_spawn.erl:9"]},
      {"refuse_ets.beam", ["ets:lookup/2", "refuse_ets:handle_call/3", "refuse_ets.erl:9"]},
      {"refuse_from.beam", ["From argument", "refuse_from:handle_call/3", "refuse_from.erl:9"]},
      {"refuse_return_shape.beam",
       [
         "unsupported handle_call/3 return shape",
         "refuse_return_shape:handle_call/3",
         "refuse_return_shape.erl:9"
       ]},
      {"refuse_init_ignore.beam",
       [
         "unsupported init/1 return shape",
         "refuse_init_ignore:init/1",
         "refuse_init_ignore.erl:6"
       ]},
      {"Elixir.Muro.BeamFixtures.RefuseIoEx.beam",
       ["IO:puts/1", "Muro.BeamFixtures.RefuseIoEx:handle_call/3", "refuse_io_ex.ex:9"]}
    ]

    for {beam_name, needles} <- cases do
      assert {:error, msg} = Reader.read_file(Path.join(tmp, beam_name)),
             "expected refusal for #{beam_name}"

      for needle <- needles do
        assert msg =~ needle, "expected #{inspect(needle)} in refusal for #{beam_name}: #{msg}"
      end
    end
  end

  test "refuses returning From directly, handle_call noreply, and process dictionary calls", %{
    tmp: tmp
  } do
    inline_refusals = [
      {"refuse_from_ret",
       """
       -module(refuse_from_ret).
       -behaviour(gen_server).
       -export([init/1, handle_call/3, handle_cast/2]).
       init(S) -> {ok, S}.
       handle_call(who, From, S) -> {reply, From, S}.
       handle_cast(noop, S) -> {noreply, S}.
       """, ["From argument", "refuse_from_ret:handle_call/3", "refuse_from_ret.erl:5"]},
      {"refuse_call_noreply",
       """
       -module(refuse_call_noreply).
       -behaviour(gen_server).
       -export([init/1, handle_call/3, handle_cast/2]).
       init(S) -> {ok, S}.
       handle_call(defer, _From, S) -> {noreply, S}.
       handle_cast(noop, S) -> {noreply, S}.
       """,
       [
         "unsupported handle_call/3 return shape",
         "refuse_call_noreply:handle_call/3",
         "refuse_call_noreply.erl:5"
       ]},
      {"refuse_pdict",
       """
       -module(refuse_pdict).
       -behaviour(gen_server).
       -export([init/1, handle_call/3, handle_cast/2]).
       init(S) -> {ok, S}.
       handle_call(save, _From, S) -> put(k, S), {reply, ok, S}.
       handle_cast(noop, S) -> {noreply, S}.
       """, ["process dictionary", "refuse_pdict:handle_call/3", "refuse_pdict.erl:5"]},
      {"refuse_float",
       """
       -module(refuse_float).
       -behaviour(gen_server).
       -export([init/1, handle_call/3, handle_cast/2]).
       init(S) -> {ok, S}.
       handle_call(f, _From, S) -> {reply, 1.5, S}.
       handle_cast(noop, S) -> {noreply, S}.
       """, ["float literal", "refuse_float:handle_call/3", "refuse_float.erl:5"]},
      {"refuse_binary",
       """
       -module(refuse_binary).
       -behaviour(gen_server).
       -export([init/1, handle_call/3, handle_cast/2]).
       init(S) -> {ok, S}.
       handle_call(b, _From, S) -> {reply, <<"hi">>, S}.
       handle_cast(noop, S) -> {noreply, S}.
       """, ["binary/bitstring", "refuse_binary:handle_call/3", "refuse_binary.erl:5"]},
      {"refuse_nonlit_key",
       ~S"""
       -module(refuse_nonlit_key).
       -behaviour(gen_server).
       -export([init/1, handle_call/3, handle_cast/2]).
       init(S) -> {ok, S}.
       handle_call({set, K, V}, _From, _S) -> {reply, ok, #{K => V}}.
       handle_cast(noop, S) -> {noreply, S}.
       """, ["non-literal map key", "refuse_nonlit_key:handle_call/3", "refuse_nonlit_key.erl:5"]}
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
  end

  # -- Agreement tests (lowered Muro normalization vs live BEAM execution) ---

  test "lowered Muro evaluation agrees with live BEAM callbacks on every explored transition", %{
    tmp: tmp
  } do
    fixtures = [
      {"stock_bug.beam", Path.join(@fixture_dir, "stock_bug.exs")},
      {"stock_ok.beam", Path.join(@fixture_dir, "stock_ok.exs")},
      {"Elixir.Muro.BeamFixtures.CounterBug.beam", Path.join(@fixture_dir, "counter_bug.exs")},
      {"Elixir.Muro.BeamFixtures.CounterOk.beam", Path.join(@fixture_dir, "counter_ok.exs")}
    ]

    for {beam_name, spec_path} <- fixtures do
      beam = Path.join(tmp, beam_name)
      result = Beam.check([beam], spec_path)

      report =
        case result do
          {:ok, r} -> r
          {:violation, r} -> r
        end

      mod = report.module
      assert map_size(report.evaluated) > 0

      for {key, res} <- report.evaluated do
        beam_val = run_on_beam(mod, key)

        assert res.value == beam_val,
               "disagreement for #{inspect(mod)} on #{inspect(key)}:\n" <>
                 "  lowered Muro: #{inspect(res.value)}\n" <>
                 "  BEAM VM:      #{inspect(beam_val)}"
      end

      # Also replay any violation schedule end-to-end directly on the BEAM module.
      if match?({:violation, _}, result) do
        replay_on_beam!(mod, report.trace)
      end
    end
  end

  test "pure_ops fixture agrees with live BEAM across lists, tuples, maps, recursion, guards, and BIFs",
       %{tmp: tmp} do
    beam = Path.join(tmp, "pure_ops.beam")

    {:ok, spec} =
      Spec.parse_string("""
      %{
        module: :pure_ops,
        init: [10, 20],
        clients: [
          c1: [
            {:call, :sum},
            {:cast, {:push, 5}},
            {:call, :head_len},
            {:call, {:set_tag, :ready}},
            {:call, {:pair_eq, {3, 3}}, expect: :same},
            {:call, {:pair_eq, {3, 4}}, expect: :diff}
          ],
          c2: [
            {:call, {:has, :items}, expect: true},
            {:call, {:has, :missing}, expect: false},
            {:call, {:classify, 4}, expect: :accepted},
            {:call, {:classify, 1}, expect: :accepted},
            {:call, {:classify, 3}, expect: :rejected},
            {:call, {:classify, -2}, expect: :rejected}
          ]
        ],
        invariant: fn s -> is_map(s) and is_list(s.items) and is_tuple(s.meta) end,
        ensures: fn s -> length(s.items) == 3 and elem(s.meta, 0) == 1 and elem(s.meta, 1) == :ready end
      }
      """)

    assert {:ok, report} = Beam.check_spec([beam], spec)
    assert map_size(report.evaluated) >= 10

    for {key, res} <- report.evaluated do
      assert res.value == run_on_beam(:pure_ops, key),
             "disagreement on #{inspect(key)}"
    end
  end

  # -- --print-muro round-trip & CLI tests -----------------------------------

  test "--print-muro outputs valid Muro that parses and type-checks cleanly", %{tmp: tmp} do
    for beam_name <- [
          "stock_bug.beam",
          "stock_ok.beam",
          "Elixir.Muro.BeamFixtures.CounterBug.beam",
          "Elixir.Muro.BeamFixtures.CounterOk.beam",
          "pure_ops.beam"
        ] do
      beam = Path.join(tmp, beam_name)
      assert {:ok, muro_src} = Beam.print_muro([beam])
      assert muro_src =~ "data BVal : Type where"
      assert muro_src =~ "def beam_init :"
      assert muro_src =~ "def beam_handle_call :"
      assert muro_src =~ "def beam_handle_cast :"
      assert {:ok, parsed} = Muro.Parser.parse(muro_src)
      assert :ok == Muro.Check.check_sig(parsed, fuel: Beam.default_fuel())
    end
  end

  test "muro lower CLI supports check pass, check violation, --print-muro, multi-beam selection, and refusals",
       %{tmp: tmp} do
    ok_beam = Path.join(tmp, "stock_ok.beam")
    bug_beam = Path.join(tmp, "stock_bug.beam")
    ok_spec = Path.join(@fixture_dir, "stock_ok.exs")
    bug_spec = Path.join(@fixture_dir, "stock_bug.exs")

    # Passing check
    {out, err, code} = cli(["lower", "--from", "beam", ok_beam, "--spec", ok_spec])
    assert code == 0
    assert err == ""
    assert out =~ "Muro v#{Mix.Tasks.Muro.version()}"
    assert out =~ "beam stock_ok: holds in 10 reachable states, 12 transitions"

    # Explicit --check flag with multiple .beam files (spec selects stock_ok)
    {out, err, code} =
      cli(["lower", "--from", "beam", bug_beam, ok_beam, "--spec", ok_spec, "--check"])

    assert code == 0
    assert err == ""
    assert out =~ "beam stock_ok: holds in 10 reachable states, 12 transitions"

    # Failing check (violation trace on stderr, exit 1)
    {out, err, code} = cli(["lower", "--from", "beam", bug_beam, "--spec", bug_spec])
    assert code == 1
    assert out =~ "Muro v#{Mix.Tasks.Muro.version()}"
    assert err =~ "beam stock_bug: violation (invariant failed: state.stock >= 0)"
    assert err =~ "test/fixtures/beam/stock_bug.erl:10"

    # --print-muro writes valid Muro source to stdout
    {out, err, code} = cli(["lower", "--from", "beam", ok_beam, "--print-muro"])
    assert code == 0
    assert err == ""
    assert out =~ "def beam_handle_call :"
    assert {:ok, parsed} = Muro.Parser.parse(out)
    assert :ok == Muro.Check.check_sig(parsed, fuel: Beam.default_fuel())

    # Refusal exits 1 with message on stderr
    bad_beam = Path.join(tmp, "refuse_ets.beam")
    {out, err, code} = cli(["lower", "--from", "beam", bad_beam, "--print-muro"])
    assert code == 1
    assert out == ""
    assert err =~ "ets:lookup/2"
    assert err =~ "refuse_ets.erl:9"

    # Bad flags
    {_, err, code} = cli(["lower", ok_beam, "--print-muro"])
    assert code == 1
    assert err =~ "--from is required"

    {_, err, code} = cli(["lower", "--from", "unknown", ok_beam, "--print-muro"])
    assert code == 1
    assert err =~ "unknown --from unknown"

    {_, err, code} =
      cli(["lower", "--from", "beam", ok_beam, "--spec", ok_spec, "--check", "--print-muro"])

    assert code == 1
    assert err =~ "--print-muro and --check do not combine"

    # Mix task matches CLI output
    mix_out =
      capture_io(fn ->
        assert :ok ==
                 Mix.Tasks.Muro.Lower.run([
                   "--from",
                   "beam",
                   ok_beam,
                   "--spec",
                   ok_spec
                 ])
      end)

    assert mix_out =~ "beam stock_ok: holds in 10 reachable states, 12 transitions"
  end

  defp replay_on_beam!(mod, trace) do
    Enum.reduce(trace, nil, fn
      %{kind: :init, arg: arg, state: expected_state}, _ ->
        assert {:ok, ^expected_state} = apply(mod, :init, [arg])
        expected_state

      %{kind: :call, message: msg, reply: expected_reply, state: expected_state}, state ->
        assert {:reply, ^expected_reply, ^expected_state} =
                 apply(mod, :handle_call, [msg, {self(), make_ref()}, state])

        expected_state

      %{kind: :cast, message: msg, state: expected_state}, state ->
        assert {:noreply, ^expected_state} = apply(mod, :handle_cast, [msg, state])
        expected_state

      _other, state ->
        state
    end)
  end

  defp run_on_beam(mod, {:init, arg}), do: apply(mod, :init, [arg])

  defp run_on_beam(mod, {:call, msg, state}),
    do: apply(mod, :handle_call, [msg, {self(), make_ref()}, state])

  defp run_on_beam(mod, {:cast, msg, state}), do: apply(mod, :handle_cast, [msg, state])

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
