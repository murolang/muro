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
    assert report.states == 5
    assert report.transitions == 4
    assert report.reduction == :symmetry_por

    line = Explorer.format_ok(report)

    assert line ==
             "beam stock_ok: holds in 5 reachable states, 4 transitions (symmetry and partial-order reduced)"

    assert {:ok, full_report} = Beam.check([beam], spec, reduction: :none)
    assert full_report.states == 10
    assert full_report.transitions == 12
    assert full_report.reduction == :none

    assert Explorer.format_ok(full_report) ==
             "beam stock_ok: holds in 10 reachable states, 12 transitions"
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
    assert report.states == 13
    assert report.transitions == 14
    assert report.reduction == :por

    line = Explorer.format_ok(report)

    assert line ==
             "beam Muro.BeamFixtures.CounterOk: holds in 13 reachable states, 14 transitions (partial-order-reduced)"

    assert {:ok, full_report} = Beam.check([beam], spec, reduction: :none)
    assert full_report.states == 17
    assert full_report.transitions == 22
    assert full_report.reduction == :none

    assert Explorer.format_ok(full_report) ==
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

    assert {:error, fuel_msg} = Beam.check([beam], spec, fuel: 20)
    assert fuel_msg =~ "out of fuel"
  end

  # -- Refusal tests ---------------------------------------------------------

  test "refuses out-of-subset BEAM constructs with construct, module, fn/arity, and file:line",
       %{tmp: tmp} do
    cases = [
      {"refuse_send.beam",
       [
         "erlang:send/3 options are not supported",
         "refuse_send:handle_call/3",
         "refuse_send.erl:9"
       ]},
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

    # 6. Synthetic malformed Core Erlang try-in-guard (handler returns true instead of false)
    #    and non-compiler-generated primop match_fail are refused.
    v0 = :cerl.c_var(0)
    v1 = :cerl.c_var(1)
    v2 = :cerl.c_var(2)
    v_try = :cerl.c_var(:Try)
    v_t = :cerl.c_var(:T)
    v_r = :cerl.c_var(:R)

    bad_guard =
      :cerl.c_try(
        :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:is_integer), [v0]),
        [v_try],
        v_try,
        [v_t, v_r],
        :cerl.c_atom(true)
      )

    bad_try_case =
      :cerl.ann_c_case(
        [{:function, {:handle_call, 3}}, 5, {:file, ~c"bad_guard.erl"}],
        :cerl.c_values([v0, v1, v2]),
        [
          :cerl.ann_c_clause(
            [5, {:file, ~c"bad_guard.erl"}],
            [v0, v1, v2],
            bad_guard,
            :cerl.c_tuple([:cerl.c_atom(:reply), v0, v2])
          )
        ]
      )

    bad_try_mod =
      :cerl.c_module(
        :cerl.c_atom(:bad_guard_try),
        [:cerl.c_fname(:init, 1), :cerl.c_fname(:handle_call, 3)],
        [],
        [
          {:cerl.c_fname(:init, 1),
           :cerl.ann_c_fun(
             [{:function, {:init, 1}}, 3, {:file, ~c"bad_guard.erl"}],
             [v0],
             :cerl.c_tuple([:cerl.c_atom(:ok), v0])
           )},
          {:cerl.c_fname(:handle_call, 3),
           :cerl.ann_c_fun(
             [{:function, {:handle_call, 3}}, 5, {:file, ~c"bad_guard.erl"}],
             [v0, v1, v2],
             bad_try_case
           )}
        ]
      )

    assert {:error, bad_try_msg} = Reader.read_core(:bad_guard_try, bad_try_mod)
    assert bad_try_msg =~ "try expression is not supported"
    assert bad_try_msg =~ "bad_guard.erl:5"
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

    # Passing check (default reduced + explicit unreduced --reduction none)
    {out, err, code} = cli(["lower", "--from", "beam", ok_beam, "--spec", ok_spec])
    assert code == 0
    assert err == ""
    assert out =~ "Muro v#{Mix.Tasks.Muro.version()}"

    assert out =~
             "beam stock_ok: holds in 5 reachable states, 4 transitions (symmetry and partial-order reduced)"

    {out_full, err_full, code_full} =
      cli(["lower", "--from", "beam", ok_beam, "--spec", ok_spec, "--reduction", "none"])

    assert code_full == 0
    assert err_full == ""
    assert out_full =~ "beam stock_ok: holds in 10 reachable states, 12 transitions"

    # Explicit --check flag with multiple .beam files (spec selects stock_ok)
    {out, err, code} =
      cli(["lower", "--from", "beam", bug_beam, ok_beam, "--spec", ok_spec, "--check"])

    assert code == 0
    assert err == ""

    assert out =~
             "beam stock_ok: holds in 5 reachable states, 4 transitions (symmetry and partial-order reduced)"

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

    # Shared -o / --out writes the checked lowered book to a file (with or without --print-muro)
    out_direct = Path.join(tmp, "stock_ok_direct.muro")
    {out, err, code} = cli(["lower", "--from", "beam", ok_beam, "-o", out_direct])
    assert code == 0
    assert out == ""
    assert err == ""
    assert File.exists?(out_direct)
    assert :ok == Muro.check_file(out_direct, fuel: Beam.default_fuel())

    out_multi = Path.join(tmp, "stock_ok_multi.muro")

    {out, err, code} =
      cli([
        "lower",
        "--from",
        "beam",
        bug_beam,
        ok_beam,
        "--spec",
        ok_spec,
        "--print-muro",
        "-o",
        out_multi
      ])

    assert code == 0
    assert out == ""
    assert err == ""
    assert File.read!(out_multi) == File.read!(out_direct)

    # Refusal with -o writes nothing to the output file
    bad_out = Path.join(tmp, "refuse_ets.muro")
    {out, err, code} = cli(["lower", "--from", "beam", bad_beam, "-o", bad_out])
    assert code == 1
    assert out == ""
    assert err =~ "ets:lookup/2"
    refute File.exists?(bad_out)

    # Unified --from and flag refusals
    {out, err, code} = cli(["lower", ok_beam, "--print-muro"])
    assert code == 1
    assert out == ""
    assert err =~ "missing --from (supported: beam, rust)"

    {out, err, code} = cli(["lower", "--from", "", ok_beam, "--print-muro"])
    assert code == 1
    assert out == ""
    assert err =~ "missing --from (supported: beam, rust)"

    {out, err, code} = cli(["lower", "--from", "unknown", ok_beam, "--print-muro"])
    assert code == 1
    assert out == ""
    assert err =~ ~s|unsupported --from "unknown" (supported: beam, rust)|

    {out, err, code} = cli(["lower", "--from", "beam", ok_beam, "--laws", ok_spec])
    assert code == 1
    assert out == ""
    assert err =~ "--laws is only valid with --from rust"

    {out, err, code} =
      cli(["lower", "--from", "beam", ok_beam, "--spec", ok_spec, "--check", "--print-muro"])

    assert code == 1
    assert out == ""
    assert err =~ "--print-muro and --check do not combine"

    {out, err, code} =
      cli(["lower", "--from", "beam", ok_beam, "--spec", ok_spec, "--check", "-o", bad_out])

    assert code == 1
    assert out == ""
    assert err =~ "--out and --check do not combine"
    refute File.exists?(bad_out)

    {out, err, code} =
      cli(["lower", "--from", "beam", ok_beam, "--spec", ok_spec, "-o", bad_out])

    assert code == 1
    assert out == ""
    assert err =~ "--out and --check do not combine"
    refute File.exists?(bad_out)

    {out, err, code} = cli(["lower", "--from", "beam", ok_beam, "-o", ""])
    assert code == 1
    assert out == ""
    assert err =~ "--out requires a file path"

    # Unified Muro.Lower API supports --from beam
    assert {:ok, via_lower} = Muro.Lower.lower_file(ok_beam, from: "beam")
    assert via_lower <> "\n" == File.read!(out_direct) or via_lower == File.read!(out_direct)

    assert {:ok, via_multi} =
             Muro.Lower.lower_files([bug_beam, ok_beam], from: "beam", spec: ok_spec)

    assert via_multi == via_lower

    assert {:error, msg} = Muro.Lower.lower_source("ignored", from: "beam")
    assert msg =~ "compiled .beam files"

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

    assert mix_out =~
             "beam stock_ok: holds in 5 reachable states, 4 transitions (symmetry and partial-order reduced)"
  end

  # -- Core Erlang input, annotation recovery, and generated-shape tests -----

  test "reader decodes Core Erlang c_module via core_v1 for both Erlang and Elixir and refuses missing core_v1",
       %{tmp: tmp} do
    erl_beam = Path.join(tmp, "stock_ok.beam")
    ex_beam = Path.join(tmp, "Elixir.Muro.BeamFixtures.CounterOk.beam")

    assert {:ok, erl_ir} = Reader.read_file(erl_beam)
    assert erl_ir.input_format == :core_v1
    assert erl_ir.input_ast == :c_module
    assert erl_ir.input_backend == :erl_abstract_code

    assert {:ok, ex_ir} = Reader.read_file(ex_beam)
    assert ex_ir.input_format == :core_v1
    assert ex_ir.input_ast == :c_module
    assert ex_ir.input_backend == :elixir_erl

    # Non-c_module rejected by read_core/2.
    assert {:error, non_core_msg} = Reader.read_core(:fake_mod, {:not_a_c_module, []})
    assert non_core_msg =~ "not a Core Erlang c_module"

    # Stripped .beam without debug_info is refused clearly.
    stripped_src = Path.join(tmp, "no_dbg.erl")

    File.write!(stripped_src, """
    -module(no_dbg).
    -behaviour(gen_server).
    -export([init/1, handle_call/3]).
    init(S) -> {ok, S}.
    handle_call(get, _From, S) -> {reply, S, S}.
    """)

    {:ok, _} =
      :compile.file(String.to_charlist(stripped_src), [
        {:outdir, String.to_charlist(tmp)},
        :return_errors
      ])

    assert {:error, no_dbg_msg} = Reader.read_file(Path.join(tmp, "no_dbg.beam"))
    assert no_dbg_msg =~ "no core_v1 debug_info"

    # Module whose debug_info backend refuses :core_v1 is refused clearly.
    defmodule NoCoreBackend do
      def debug_info(:core_v1, _mod, _data, _opts), do: {:error, :unknown_format}
    end

    {:ok, stripped_bin} = File.read(Path.join(tmp, "no_dbg.beam"))
    {:ok, _, chunks} = :beam_lib.all_chunks(stripped_bin)

    custom_chunks =
      Enum.reject(chunks, fn {id, _} -> id == ~c"Dbgi" end) ++
        [{~c"Dbgi", :erlang.term_to_binary({:debug_info_v1, NoCoreBackend, :fake})}]

    {:ok, custom_beam} = :beam_lib.build_module(custom_chunks)
    assert {:error, no_core_msg} = Reader.read_binary(custom_beam, "no_core.beam")
    assert no_core_msg =~ "no core_v1 debug_info"
  end

  test "clause tables and counterexample traces point at exact Erlang and Elixir source lines", %{
    tmp: tmp
  } do
    assert {:ok, erl_lowered} = Beam.lower_file(Path.join(tmp, "stock_ok.beam"))
    assert erl_lowered.input_format == :core_v1
    assert erl_lowered.input_ast == :c_module
    assert erl_lowered.clauses[{:init, 1}].file == "test/fixtures/beam/stock_ok.erl"
    assert erl_lowered.clauses[{:init, 1}].line == 5
    assert erl_lowered.clauses[{:handle_call, 1}].line == 8
    assert erl_lowered.clauses[{:handle_call, 2}].line == 10
    assert erl_lowered.clauses[{:handle_cast, 1}].line == 13

    assert {:ok, ex_lowered} =
             Beam.lower_file(Path.join(tmp, "Elixir.Muro.BeamFixtures.CounterOk.beam"))

    assert ex_lowered.input_format == :core_v1
    assert ex_lowered.input_ast == :c_module
    assert ex_lowered.clauses[{:init, 1}].file == "test/fixtures/beam/counter_ok.ex"
    assert ex_lowered.clauses[{:init, 1}].line == 7
    assert ex_lowered.clauses[{:handle_call, 1}].line == 12
    assert ex_lowered.clauses[{:handle_call, 2}].line == 17
    assert ex_lowered.clauses[{:handle_cast, 1}].line == 22

    # Trace against CounterOk (forced violation on ensures) points at exact .ex clause lines.
    {:ok, bad_spec} =
      Spec.parse_string("""
      %{
        module: Muro.BeamFixtures.CounterOk,
        init: 0,
        clients: [
          c1: [{:call, {:inc, 2}}, {:cast, {:inc, 3}}, {:call, :get}]
        ],
        ensures: fn s -> s.value == 999 end
      }
      """)

    assert {:violation, report} =
             Beam.check_spec(
               [Path.join(tmp, "Elixir.Muro.BeamFixtures.CounterOk.beam")],
               bad_spec
             )

    trace = Explorer.format_violation(report)
    assert trace =~ "0. init(0) [test/fixtures/beam/counter_ok.ex:7]"
    assert trace =~ "c1 call {:inc, 2} -> {:ok, 2} [test/fixtures/beam/counter_ok.ex:12]"
    assert trace =~ "c1 cast {:inc, 3} -> :noreply [test/fixtures/beam/counter_ok.ex:22]"
    assert trace =~ "c1 call :get -> 5 [test/fixtures/beam/counter_ok.ex:17]"

    # Synthetic Core Erlang module with "%% Line N" comment annotations and nested {:file, _}.
    v0 = :cerl.c_var(0)
    v1 = :cerl.c_var(1)
    v2 = :cerl.c_var(2)

    init_fun =
      :cerl.ann_c_fun(
        [{:function, {:init, 1}}, "%% Line 12", {:file, ~c"synth_core.ex"}],
        [v0],
        :cerl.c_tuple([:cerl.c_atom(:ok), v0])
      )

    call_fun =
      :cerl.ann_c_fun(
        [{:function, {:handle_call, 3}}, "%% Line 27", {:file, ~c"synth_core.ex"}],
        [v0, v1, v2],
        :cerl.c_tuple([:cerl.c_atom(:reply), v2, v2])
      )

    core_mod =
      :cerl.c_module(
        :cerl.c_atom(:synth_core_mod),
        [:cerl.c_fname(:init, 1), :cerl.c_fname(:handle_call, 3)],
        [],
        [
          {:cerl.c_fname(:init, 1), init_fun},
          {:cerl.c_fname(:handle_call, 3), call_fun}
        ]
      )

    assert {:ok, synth_ir} = Reader.read_core(:synth_core_mod, core_mod)
    assert synth_ir.file == "synth_core.ex"
    assert hd(synth_ir.init.clauses).line == 12
    assert hd(synth_ir.handle_call.clauses).line == 27
  end

  test "Core Erlang handles Erlang if, multi-value let, guard try/or, match =, and Elixir cond/if/bools/default init with BEAM agreement",
       %{tmp: tmp} do
    erl_path = Path.join(tmp, "core_erl_ops.erl")

    File.write!(erl_path, ~S"""
    -module(core_erl_ops).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2]).

    init(N) -> {ok, N}.

    handle_call({if_op, X}, _From, S) ->
        R = if
            X > 10 -> big;
            X > 0; X == -1 -> med;
            true -> small
        end,
        {reply, R, S};
    handle_call({export_case, X}, _From, S) ->
        case X of
            {a, V} -> Y = V + 1;
            {b, V} -> Y = V + 2
        end,
        {reply, Y, S};
    handle_call({guard_div_or, X, Y}, _From, S) when X div Y > 1, is_integer(X); Y == 0 ->
        {reply, passed, S};
    handle_call({guard_div_or, _, _}, _From, S) ->
        {reply, missed, S};
    handle_call({match_ok, Pair}, _From, S) ->
        {ok, Val} = Pair,
        {reply, Val, S};
    handle_call({shadow, X}, _From, S) ->
        R = case {X, 99} of
            {X, Y} -> Y
        end,
        {reply, R, S}.

    handle_cast(noop, S) -> {noreply, S}.
    """)

    {:ok, _} =
      :compile.file(String.to_charlist(erl_path), [
        :debug_info,
        {:outdir, String.to_charlist(tmp)},
        :return_errors
      ])

    erl_beam = Path.join(tmp, "core_erl_ops.beam")

    {:module, :core_erl_ops} =
      :code.load_binary(:core_erl_ops, String.to_charlist(erl_beam), File.read!(erl_beam))

    on_exit(fn ->
      :code.purge(:core_erl_ops)
      :code.delete(:core_erl_ops)
    end)

    {:ok, erl_spec} =
      Spec.parse_string("""
      %{
        module: :core_erl_ops,
        init: 0,
        clients: [
          c1: [
            {:call, {:if_op, 15}, expect: :big},
            {:call, {:if_op, -1}, expect: :med},
            {:call, {:if_op, -5}, expect: :small},
            {:call, {:export_case, {:a, 4}}, expect: 5},
            {:call, {:export_case, {:b, 4}}, expect: 6},
            {:call, {:guard_div_or, 10, 2}, expect: :passed},
            {:call, {:guard_div_or, 10, 0}, expect: :passed},
            {:call, {:guard_div_or, 1, 5}, expect: :missed},
            {:call, {:match_ok, {:ok, 42}}, expect: 42},
            {:call, {:shadow, 7}, expect: 99}
          ]
        ]
      }
      """)

    assert {:ok, erl_report} = Beam.check_spec([erl_beam], erl_spec)

    for {key, res} <- erl_report.evaluated do
      assert res.value == run_on_beam(:core_erl_ops, key), "disagreement on #{inspect(key)}"
    end

    # Elixir module exercising default injected init/1 (no user def init/1),
    # cond, if, and/or/&&/||/!, and Map functions.
    ex_path = Path.join(tmp, "core_ex_ops.ex")

    File.write!(ex_path, ~S"""
    defmodule Muro.BeamFixtures.CoreExOps do
      use GenServer

      @impl true
      def init(n), do: {:ok, %{v: n}}

      @impl true
      def handle_call({:classify, x}, _from, s) when (is_integer(x) and x > 0) or x == :zero do
        label =
          cond do
            x == :zero -> :zero
            x > 10 -> :big
            true -> :pos
          end

        {:reply, label, s}
      end

      def handle_call({:classify, _}, _from, s), do: {:reply, :other, s}

      def handle_call({:logic, a, b}, _from, s) do
        r1 = a and b
        r2 = a or b
        r3 = if a && b, do: :both, else: :not_both
        r4 = !a || b
        {:reply, {r1, r2, r3, r4}, s}
      end

      def handle_call(:read_field, _from, s) do
        {:reply, s.v, Map.put(s, :seen, true)}
      end

      def handle_call({:shadow_ex, x, y}, _from, s) do
        res =
          case y do
            x -> x + 1
          end

        {:reply, {x, res}, s}
      end
    end
    """)

    prev_debug_info = Code.get_compiler_option(:debug_info)
    Code.put_compiler_option(:debug_info, true)

    {:ok, [ex_mod], _} =
      try do
        Kernel.ParallelCompiler.compile_to_path([ex_path], tmp, return_diagnostics: true)
      after
        Code.put_compiler_option(:debug_info, prev_debug_info)
      end

    on_exit(fn ->
      :code.purge(ex_mod)
      :code.delete(ex_mod)
    end)

    ex_beam = Path.join(tmp, "Elixir.Muro.BeamFixtures.CoreExOps.beam")

    {:ok, ex_spec} =
      Spec.parse_string("""
      %{
        module: Muro.BeamFixtures.CoreExOps,
        init: 5,
        clients: [
          c1: [
            {:call, {:classify, 20}, expect: :big},
            {:call, {:classify, 3}, expect: :pos},
            {:call, {:classify, :zero}, expect: :zero},
            {:call, {:classify, -1}, expect: :other},
            {:call, {:logic, true, false}, expect: {false, true, :not_both, false}},
            {:call, {:logic, false, true}, expect: {false, true, :not_both, true}},
            {:call, :read_field, expect: 5},
            {:call, {:shadow_ex, 10, 41}, expect: {10, 42}}
          ]
        ],
        ensures: fn s -> s.v == 5 and s.seen == true end
      }
      """)

    assert {:ok, ex_report} = Beam.check_spec([ex_beam], ex_spec)

    for {key, res} <- ex_report.evaluated do
      assert res.value == run_on_beam(ex_mod, key), "disagreement on #{inspect(key)}"
    end

    # Elixir module using `use GenServer`'s default injected `init/1` (no user `def init/1`).
    default_init_ex = Path.join(tmp, "default_init_ex.ex")

    File.write!(default_init_ex, ~S"""
    defmodule Muro.BeamFixtures.DefaultInitEx do
      use GenServer

      @impl true
      def handle_call(:get, _from, s), do: {:reply, s, s}

      @impl true
      def handle_cast({:add, n}, s), do: {:noreply, s + n}
    end
    """)

    Code.put_compiler_option(:debug_info, true)

    {:ok, [def_init_mod], _} =
      try do
        ExUnit.CaptureIO.capture_io(:stderr, fn ->
          send(
            self(),
            {:compiled,
             Kernel.ParallelCompiler.compile_to_path([default_init_ex], tmp,
               return_diagnostics: true
             )}
          )
        end)

        assert_received {:compiled, res}
        res
      after
        Code.put_compiler_option(:debug_info, prev_debug_info)
      end

    on_exit(fn ->
      :code.purge(def_init_mod)
      :code.delete(def_init_mod)
    end)

    def_init_beam = Path.join(tmp, "Elixir.Muro.BeamFixtures.DefaultInitEx.beam")

    {:ok, def_init_spec} =
      Spec.parse_string("""
      %{
        module: Muro.BeamFixtures.DefaultInitEx,
        init: 10,
        clients: [
          c1: [{:cast, {:add, 5}}, {:call, :get, expect: 15}]
        ],
        ensures: fn s -> s == 15 end
      }
      """)

    assert {:ok, def_init_report} = Beam.check_spec([def_init_beam], def_init_spec)

    for {key, res} <- def_init_report.evaluated do
      assert res.value == run_on_beam(def_init_mod, key), "disagreement on #{inspect(key)}"
    end
  end

  test "accepts user handle_info/2 and terminate/2, refuses handle_continue/2 and unsupported Core try/catch/fun/lc/From shapes",
       %{tmp: tmp} do
    # 1. User-defined handle_info in both .erl and .ex is lowered and checked.
    erl_hi = Path.join(tmp, "refuse_handle_info.beam")
    ex_hi = Path.join(tmp, "Elixir.Muro.BeamFixtures.RefuseHandleInfoEx.beam")
    assert {:ok, _} = Reader.read_file(erl_hi)
    assert {:ok, _} = Reader.read_file(ex_hi)

    {:ok, hi_spec} =
      Spec.parse_string("""
      %{
        module: :refuse_handle_info,
        init: 1,
        clients: [c1: [{:call, :get, expect: 1}, {:info, :tick}, {:call, :get, expect: 1}]],
        ensures: fn s -> s == 1 end
      }
      """)

    assert {:ok, hi_report} = Beam.check_spec([erl_hi], hi_spec)
    assert_beam_agrees(:refuse_handle_info, hi_report)

    {:ok, ex_spec} =
      Spec.parse_string("""
      %{
        module: Muro.BeamFixtures.RefuseHandleInfoEx,
        init: 1,
        clients: [c1: [{:info, :tick}, {:call, :get, expect: 1}]],
        ensures: fn s -> s == 1 end
      }
      """)

    assert {:ok, ex_report} = Beam.check_spec([ex_hi], ex_spec)
    assert_beam_agrees(Muro.BeamFixtures.RefuseHandleInfoEx, ex_report)

    # 2. User-defined terminate/2 in Elixir with `use GenServer` is accepted (while CounterOk's
    #    injected terminate/2 is still skipped), and user-defined handle_continue/2 is refused.
    term_ex = Path.join(tmp, "accept_term_ex.ex")

    File.write!(term_ex, ~S"""
    defmodule Muro.BeamFixtures.AcceptTermEx do
      use GenServer

      @impl true
      def init(s), do: {:ok, s}

      @impl true
      def handle_call(:get, _from, s), do: {:reply, s, s}

      @impl true
      def terminate(_reason, _state), do: :ok
    end
    """)

    cont_ex = Path.join(tmp, "refuse_continue_ex.ex")

    File.write!(cont_ex, ~S"""
    defmodule Muro.BeamFixtures.RefuseContinueEx do
      use GenServer

      @impl true
      def init(s), do: {:ok, s}

      @impl true
      def handle_call(:get, _from, s), do: {:reply, s, s}

      @impl true
      def handle_continue(_cont, s), do: {:noreply, s}
    end
    """)

    # 3. Non-generated call to elixir_erl_pass:no_parens_remote/2 is refused.
    bad_dot_ex = Path.join(tmp, "refuse_raw_no_parens.ex")

    File.write!(bad_dot_ex, ~S"""
    defmodule Muro.BeamFixtures.RefuseRawNoParens do
      use GenServer

      @impl true
      def init(s), do: {:ok, s}

      @impl true
      def handle_call(:boom, _from, s) do
        {:reply, :elixir_erl_pass.no_parens_remote(s, :value), s}
      end
    end
    """)

    # 4. User-written From use in single-clause Elixir handle_call/3 (no outer case).
    single_from_ex = Path.join(tmp, "refuse_single_from_ex.ex")

    File.write!(single_from_ex, ~S"""
    defmodule Muro.BeamFixtures.RefuseSingleFromEx do
      use GenServer

      @impl true
      def init(s), do: {:ok, s}

      @impl true
      def handle_call(req, from, s), do: {:reply, {req, from}, s}
    end
    """)

    prev_debug_info = Code.get_compiler_option(:debug_info)
    Code.put_compiler_option(:debug_info, true)

    {:ok, extra_ex_mods, _} =
      try do
        Kernel.ParallelCompiler.compile_to_path(
          [term_ex, cont_ex, bad_dot_ex, single_from_ex],
          tmp,
          return_diagnostics: true
        )
      after
        Code.put_compiler_option(:debug_info, prev_debug_info)
      end

    on_exit(fn ->
      for m <- extra_ex_mods do
        :code.purge(m)
        :code.delete(m)
      end
    end)

    assert {:ok, term_ir} =
             Reader.read_file(Path.join(tmp, "Elixir.Muro.BeamFixtures.AcceptTermEx.beam"))

    assert term_ir.terminate != nil

    assert {:error, cont_msg} =
             Reader.read_file(Path.join(tmp, "Elixir.Muro.BeamFixtures.RefuseContinueEx.beam"))

    assert cont_msg =~ "callback handle_continue/2 is not supported"
    assert cont_msg =~ "refuse_continue_ex.ex:11"

    assert {:error, dot_msg} =
             Reader.read_file(Path.join(tmp, "Elixir.Muro.BeamFixtures.RefuseRawNoParens.beam"))

    assert dot_msg =~ "elixir_erl_pass:no_parens_remote/2"
    assert dot_msg =~ "refuse_raw_no_parens.ex:9"

    assert {:error, sfrom_msg} =
             Reader.read_file(Path.join(tmp, "Elixir.Muro.BeamFixtures.RefuseSingleFromEx.beam"))

    assert sfrom_msg =~ "From argument"
    assert sfrom_msg =~ "refuse_single_from_ex.ex:8"

    # 5. Erlang Core refusal cases: try, catch, fun, list comprehension, From destructure,
    #    From in guard, compound literal float/binary, and out-of-range integer.
    erl_refusals = [
      {"refuse_core_try",
       """
       -module(refuse_core_try).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       handle_call(X, _From, S) -> R = try 1 div X of Y -> Y catch _:_ -> 0 end, {reply, R, S}.
       """, ["try expression", "refuse_core_try.erl:5"]},
      {"refuse_core_catch",
       """
       -module(refuse_core_catch).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       handle_call(X, _From, S) -> R = (catch (1 div X)), {reply, R, S}.
       """, ["catch expression", "refuse_core_catch.erl:5"]},
      {"refuse_core_fun",
       """
       -module(refuse_core_fun).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       handle_call(f, _From, S) -> {reply, fun(X) -> X end, S}.
       """, ["anonymous function (fun)", "refuse_core_fun.erl:5"]},
      {"refuse_core_lc",
       """
       -module(refuse_core_lc).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       handle_call(Xs, _From, S) -> {reply, [X + 1 || X <- Xs], S}.
       """, ["list comprehension", "refuse_core_lc.erl:5"]},
      {"refuse_core_from_tag",
       """
       -module(refuse_core_from_tag).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       handle_call(x, {_Pid, Tag}, S) -> {reply, Tag, S}.
       """, ["use of From argument (Tag)", "refuse_core_from_tag.erl:5"]},
      {"refuse_core_from_arity",
       """
       -module(refuse_core_from_arity).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       handle_call(x, {A, B, C}, S) -> {reply, {A, B, C}, S}.
       """, ["destructuring From argument", "refuse_core_from_arity.erl:5"]},
      {"refuse_core_from_elem2",
       """
       -module(refuse_core_from_elem2).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       handle_call(x, From, S) -> {reply, element(2, From), S}.
       """, ["use of From argument", "refuse_core_from_elem2.erl:5"]},
      {"refuse_core_from_guard",
       """
       -module(refuse_core_from_guard).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       handle_call(x, From, S) when is_tuple(From) -> {reply, ok, S}.
       """, ["use of From argument (From)", "refuse_core_from_guard.erl:5"]},
      {"refuse_core_const_float",
       """
       -module(refuse_core_const_float).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       handle_call(x, _From, _S) -> {reply, 1.5, 0}.
       """, ["float literal", "refuse_core_const_float.erl:5"]},
      {"refuse_core_const_bin",
       """
       -module(refuse_core_const_bin).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       handle_call(x, _From, _S) -> {reply, <<"hi">>, 0}.
       """, ["binary/bitstring", "refuse_core_const_bin.erl:5"]}
    ]

    for {name, src, needles} <- erl_refusals do
      erl = Path.join(tmp, "#{name}.erl")
      File.write!(erl, src)

      {:ok, _} =
        :compile.file(String.to_charlist(erl), [
          :debug_info,
          {:outdir, String.to_charlist(tmp)},
          :return_errors
        ])

      assert {:error, msg} = Reader.read_file(Path.join(tmp, "#{name}.beam")),
             "expected refusal for #{name}"

      for needle <- needles do
        assert msg =~ needle, "expected #{inspect(needle)} in #{msg}"
      end
    end

    # 6. Synthetic malformed Core Erlang try-in-guard (handler returns true instead of false)
    #    and non-compiler-generated primop match_fail are refused.
    v0 = :cerl.c_var(0)
    v1 = :cerl.c_var(1)
    v2 = :cerl.c_var(2)
    v_try = :cerl.c_var(:Try)
    v_t = :cerl.c_var(:T)
    v_r = :cerl.c_var(:R)

    bad_guard =
      :cerl.c_try(
        :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:is_integer), [v0]),
        [v_try],
        v_try,
        [v_t, v_r],
        :cerl.c_atom(true)
      )

    bad_try_case =
      :cerl.ann_c_case(
        [{:function, {:handle_call, 3}}, 5, {:file, ~c"bad_guard.erl"}],
        :cerl.c_values([v0, v1, v2]),
        [
          :cerl.ann_c_clause(
            [5, {:file, ~c"bad_guard.erl"}],
            [v0, v1, v2],
            bad_guard,
            :cerl.c_tuple([:cerl.c_atom(:reply), v0, v2])
          )
        ]
      )

    bad_try_mod =
      :cerl.c_module(
        :cerl.c_atom(:bad_guard_try),
        [:cerl.c_fname(:init, 1), :cerl.c_fname(:handle_call, 3)],
        [],
        [
          {:cerl.c_fname(:init, 1),
           :cerl.ann_c_fun(
             [{:function, {:init, 1}}, 3, {:file, ~c"bad_guard.erl"}],
             [v0],
             :cerl.c_tuple([:cerl.c_atom(:ok), v0])
           )},
          {:cerl.c_fname(:handle_call, 3),
           :cerl.ann_c_fun(
             [{:function, {:handle_call, 3}}, 5, {:file, ~c"bad_guard.erl"}],
             [v0, v1, v2],
             bad_try_case
           )}
        ]
      )

    assert {:error, bad_try_msg} = Reader.read_core(:bad_guard_try, bad_try_mod)
    assert bad_try_msg =~ "try expression is not supported"
    assert bad_try_msg =~ "bad_guard.erl:5"
  end

  test "tuple records agree with BEAM on construction, reads, updates, patterns, and is_record",
       %{tmp: tmp} do
    ctor_beam = Path.join(tmp, "record_ctor.beam")

    {:ok, ctor_spec} =
      Spec.parse_string("""
      %{
        module: :record_ctor,
        init: 4,
        clients: [c1: [{:call, :get, expect: {:st, 4}}, {:cast, :reset}]]
      }
      """)

    assert {:ok, ctor_report} = Beam.check_spec([ctor_beam], ctor_spec)
    assert ctor_report.evaluated[{:init, 4}].value == {:ok, {:st, 4}}
    assert ctor_report.evaluated[{:cast, :reset, {:st, 4}}].value == {:noreply, {:st, 0}}
    assert_beam_agrees(:record_ctor, ctor_report)

    match_beam = Path.join(tmp, "record_match.beam")

    {:ok, match_spec} =
      Spec.parse_string("""
      %{
        module: :record_match,
        init: 4,
        clients: [c1: [{:call, :get, expect: 4}, {:cast, :reset}]]
      }
      """)

    assert {:ok, match_report} = Beam.check_spec([match_beam], match_spec)
    assert match_report.evaluated[{:call, :get, {:st, 4}}].value == {:reply, 4, {:st, 4}}
    assert match_report.evaluated[{:cast, :reset, {:st, 4}}].value == {:noreply, {:st, 0}}
    assert_beam_agrees(:record_match, match_report)

    {:ok, match_lowered} = Beam.lower_file(match_beam)

    assert {:ok, %{value: {:beam_error, "function_clause"}}} =
             Muro.Beam.Lower.eval_call(match_lowered, :get, :not_a_record)

    assert agree_beam(:record_match, {:call, :get, :not_a_record}) ==
             {:beam_error, "function_clause"}

    ops_beam = Path.join(tmp, "record_ops.beam")
    full = {:st, 3, 0, :none}
    short = {:st, 1}

    steps = [
      {:call, :read, expect: 3},
      {:call, :name, expect: :none},
      {:call, :fresh, expect: {:st, 0, 0, :none}},
      {:call, {:build, 7}, expect: {:st, 7, 0, :widget}},
      {:call, {:set, 4}, expect: 4},
      {:call, {:set_both, 8, 2}, expect: {8, 2, :none}},
      {:call, {:match, {:st, 1, 0, :widget}}, expect: {1, :widget}},
      {:call, {:match, :nope}, expect: :missed},
      {:call, {:case_match, {:st, 5, 0, :none}}, expect: 5},
      {:call, {:case_match, :nope}, expect: :missed},
      {:call, {:is2, full}, expect: true},
      {:call, {:is2, short}, expect: false},
      {:call, {:is2, :atom}, expect: false},
      {:call, {:is2, 1}, expect: false},
      {:call, {:is2, []}, expect: false},
      {:call, {:is3, full}, expect: true},
      {:call, {:is3, short}, expect: false},
      {:call, {:is2_var, short, :st}, expect: true},
      {:call, {:is2_var, {:other, 1}, :st}, expect: false},
      {:call, {:is2_var, :st, :st}, expect: false},
      {:call, {:is3_size, {:st, 1, 0, :none}, 4}, expect: true},
      {:call, {:is3_size, {:st, 1, 0, :none}, 2}, expect: false},
      {:call, {:is3_size, {:st, 1, 0, :none}, 0}, expect: false},
      {:call, {:is3_size, {:st, 1, 0, :none}, -1}, expect: false},
      {:call, {:is3_size, {:st, 1, 0, :none}, :st}, expect: false},
      {:call, {:is3_var, {:st, 9}, :st, 2}, expect: true},
      {:call, {:is3_var, {:st, 9}, :no, 2}, expect: false},
      {:call, {:guard, full}, expect: :yes},
      {:call, {:guard, {:st, 0, 0, :none}}, expect: :no},
      {:call, {:guard, short}, expect: :no},
      {:call, {:guard, 5}, expect: :no},
      {:call, {:orelse_g, {:st, 1, 0, :none}}, expect: :yes},
      {:call, {:orelse_g, 5}, expect: :yes},
      {:call, {:orelse_g, :atom}, expect: :no},
      {:call, {:sized, {:st, 1, 0, :none}}, expect: :yes},
      {:call, {:sized, short}, expect: :no},
      {:call, {:index, {:st, 9, 0, :none}}, expect: 9},
      {:call, {:index, {:st, 9}}, expect: 9},
      {:call, {:nested, {:outer, {:st, 8, 0, :none}, :ok}}, expect: 8},
      {:cast, {:rename, :widget}}
    ]

    {:ok, ops_spec} =
      Spec.parse_string("""
      %{
        module: :record_ops,
        init: 3,
        clients: [c1: #{inspect(steps, limit: :infinity)}],
        invariant: fn state -> elem(state, 0) == :st and tuple_size(state) == 4 and elem(state, 1) >= 0 end
      }
      """)

    assert {:ok, ops_report} = Beam.check_spec([ops_beam], ops_spec)

    assert ops_report.evaluated[{:cast, {:rename, :widget}, {:st, 8, 2, :none}}].value ==
             {:noreply, {:st, 8, 2, :widget}}

    assert_beam_agrees(:record_ops, ops_report)

    {:ok, native_spec} =
      Spec.parse_string("""
      %{
        module: :record_native_query,
        init: 0,
        clients: [
          c1: [
            {:call, {:isn, 1}, expect: false},
            {:call, {:isn, :st}, expect: false},
            {:call, {:isn, {:st, 0}}, expect: false},
            {:call, {:isn, []}, expect: false},
            {:call, {:isn, %{}}, expect: false},
            {:call, {:guard, 1}, expect: :no},
            {:call, {:guard, {:st, 0}}, expect: :no},
            {:call, {:guard, :st}, expect: :no}
          ]
        ]
      }
      """)

    assert {:ok, native_report} =
             Beam.check_spec([Path.join(tmp, "record_native_query.beam")], native_spec)

    assert_beam_agrees(:record_native_query, native_report)
  end

  test "failed tuple-record matches agree with BEAM", %{tmp: tmp} do
    beam = Path.join(tmp, "record_ops.beam")
    state = {:st, 0, 0, :none}

    faults = [
      {{:read_of, :not_a_record}, "badrecord"},
      {{:update_of, :not_a_record, 1}, "badrecord"},
      {{:update_of, {:st, 1}, 9}, "badrecord"},
      {{:nested, :not_outer}, "badrecord"},
      {{:nested, {:outer, :not_inner, :ok}}, "badrecord"},
      {{:head_only, :not_a_record}, "function_clause"},
      {{:bare_case, :not_a_record}, "case_clause"},
      {{:is2_var, {:st, 1}, 1}, "badarg"},
      {{:is3_size, {:st, 1, 0, :none}, {1, 2}}, "badarg"},
      {{:is3_var, 1, 2, 3}, "badarg"},
      {{:index, {:only}}, "badarg"},
      {{:index, :not_a_tuple}, "badarg"}
    ]

    for {msg, err} <- faults do
      {:ok, spec} =
        Spec.parse_string("""
        %{
          module: :record_ops,
          init: 0,
          clients: [c1: [{:call, #{inspect(msg)}}]]
        }
        """)

      assert {:violation, report} = Beam.check_spec([beam], spec)
      assert report.reason =~ err
      assert report.reason =~ "handle_call/3"
      assert report.evaluated[{:call, msg, state}].value == {:beam_error, err}
      assert agree_beam(:record_ops, {:call, msg, state}) == {:beam_error, err}
    end

    {:ok, lowered} = Beam.lower_file(beam)

    for {msg, err} <- [
          {:read, "badrecord"},
          {{:set, 1}, "badrecord"},
          {{:set_both, 1, 2}, "badrecord"}
        ] do
      assert {:ok, %{value: {:beam_error, ^err}}} =
               Muro.Beam.Lower.eval_call(lowered, msg, :not_a_record)

      assert agree_beam(:record_ops, {:call, msg, :not_a_record}) == {:beam_error, err}
    end
  end

  test "a record-backed gen_server holds under client interleaving", %{tmp: tmp} do
    beam = Path.join(tmp, "record_stock.beam")
    spec = Path.join(@fixture_dir, "record_stock.exs")

    assert {:ok, report} = Beam.check([beam], spec)
    assert report.module == :record_stock
    assert report.states == 24
    assert report.transitions == 26
    assert report.reduction == :por

    assert Explorer.format_ok(report) ==
             "beam record_stock: holds in 24 reachable states, 26 transitions (partial-order-reduced)"

    assert {:ok, full_report} = Beam.check([beam], spec, reduction: :none)
    assert full_report.states == 32
    assert full_report.transitions == 42
    assert full_report.reduction == :none

    assert Explorer.format_ok(full_report) ==
             "beam record_stock: holds in 32 reachable states, 42 transitions"

    assert_beam_agrees(:record_stock, report)
  end

  test "native records are refused with a message that names records", %{tmp: tmp} do
    native = [
      {"refuse_native_record.beam", "refuse_native_record.erl", "refuse_native_record:init/1",
       "Erlang native record is not supported"},
      {"refuse_native_field.beam", "refuse_native_field.erl", "refuse_native_field:handle_call/3",
       "Erlang native record field access is not supported"},
      {"refuse_native_pat.beam", "refuse_native_pat.erl", "refuse_native_pat:handle_call/3",
       "Erlang native record pattern is not supported"},
      {"refuse_native_update.beam", "refuse_native_update.erl",
       "refuse_native_update:handle_call/3", "Erlang native record is not supported"}
    ]

    for {beam, file, fun_name, reason} <- native do
      assert {:error, msg} = Reader.read_file(Path.join(tmp, beam))
      assert msg =~ file
      assert msg =~ fun_name
      assert msg =~ reason
      refute msg =~ "primitive operation match_fail/1 is not supported"
      refute msg =~ "primitive operation record_field"
      refute msg =~ "primitive operation is_native_record"
    end

    v0 = :cerl.c_var(0)
    v1 = :cerl.c_var(1)
    v2 = :cerl.c_var(2)

    bare =
      :cerl.c_primop(:cerl.c_atom(:match_fail), [
        :cerl.c_tuple([:cerl.c_atom(:badrecord), v2])
      ])

    bare_mod =
      :cerl.c_module(
        :cerl.c_atom(:bare_badrecord),
        [:cerl.c_fname(:init, 1), :cerl.c_fname(:handle_call, 3)],
        [],
        [
          {:cerl.c_fname(:init, 1),
           :cerl.ann_c_fun(
             [{:function, {:init, 1}}, 3, {:file, ~c"bare_badrecord.erl"}],
             [v0],
             :cerl.c_tuple([:cerl.c_atom(:ok), v0])
           )},
          {:cerl.c_fname(:handle_call, 3),
           :cerl.ann_c_fun(
             [{:function, {:handle_call, 3}}, 5, {:file, ~c"bare_badrecord.erl"}],
             [v0, v1, v2],
             :cerl.c_tuple([:cerl.c_atom(:reply), bare, v2])
           )}
        ]
      )

    assert {:error, bare_msg} = Reader.read_core(:bare_badrecord, bare_mod)
    assert bare_msg =~ "Erlang record field access or update (badrecord) is not supported"
    refute bare_msg =~ "primitive operation match_fail/1 is not supported"

    accessible =
      :cerl.c_primop(:cerl.c_atom(:is_record_accessible), [v2, :cerl.c_atom(:auto_local)])

    accessible_mod =
      :cerl.c_module(
        :cerl.c_atom(:bare_accessible),
        [:cerl.c_fname(:init, 1), :cerl.c_fname(:handle_call, 3)],
        [],
        [
          {:cerl.c_fname(:init, 1),
           :cerl.ann_c_fun(
             [{:function, {:init, 1}}, 3, {:file, ~c"bare_accessible.erl"}],
             [v0],
             :cerl.c_tuple([:cerl.c_atom(:ok), v0])
           )},
          {:cerl.c_fname(:handle_call, 3),
           :cerl.ann_c_fun(
             [{:function, {:handle_call, 3}}, 5, {:file, ~c"bare_accessible.erl"}],
             [v0, v1, v2],
             :cerl.c_tuple([:cerl.c_atom(:reply), accessible, v2])
           )}
        ]
      )

    assert {:error, acc_msg} = Reader.read_core(:bare_accessible, accessible_mod)
    assert acc_msg =~ "Erlang native record is not supported"
    refute acc_msg =~ "primitive operation is_record_accessible"

    inline_native = [
      {"refuse_native_guard_field",
       """
       -module(refuse_native_guard_field).
       -export([init/1, handle_call/3, handle_cast/2]).
       -record #st{stock = 0}.
       init(S) -> {ok, S}.
       handle_call(g, _From, S) when S#st.stock > 0 -> {reply, ok, S};
       handle_call(g, _From, S) -> {reply, no, S}.
       handle_cast(noop, S) -> {noreply, S}.
       """, "Erlang native record field access is not supported"},
      {"refuse_native_is_record_1_guard",
       """
       -module(refuse_native_is_record_1_guard).
       -export([init/1, handle_call/3, handle_cast/2]).
       init(S) -> {ok, S}.
       handle_call(g, _From, S) when is_record(S) -> {reply, ok, S};
       handle_call(g, _From, S) -> {reply, no, S}.
       handle_cast(noop, S) -> {noreply, S}.
       """, "Erlang native record is not supported"},
      {"refuse_native_is_record_1_body",
       """
       -module(refuse_native_is_record_1_body).
       -export([init/1, handle_call/3, handle_cast/2]).
       init(S) -> {ok, S}.
       handle_call(b, _From, S) -> {reply, is_record(S), S}.
       handle_cast(noop, S) -> {noreply, S}.
       """, "Erlang native record is not supported"},
      {"refuse_native_wild_pat",
       """
       -module(refuse_native_wild_pat).
       -export([init/1, handle_call/3, handle_cast/2]).
       init(S) -> {ok, S}.
       handle_call(p, _From, #_{stock = N} = S) -> {reply, N, S}.
       handle_cast(noop, S) -> {noreply, S}.
       """, "Erlang native record pattern is not supported"},
      {"refuse_native_wild_field",
       """
       -module(refuse_native_wild_field).
       -export([init/1, handle_call/3, handle_cast/2]).
       init(S) -> {ok, S}.
       handle_call(f, _From, S) -> {reply, S#_.stock, S}.
       handle_cast(noop, S) -> {noreply, S}.
       """, "Erlang native record field access is not supported"},
      {"refuse_native_wild_upd",
       """
       -module(refuse_native_wild_upd).
       -export([init/1, handle_call/3, handle_cast/2]).
       init(S) -> {ok, S}.
       handle_call(u, _From, S) -> {reply, ok, S#_{stock = 1}}.
       handle_cast(noop, S) -> {noreply, S}.
       """, "Erlang native record is not supported"}
    ]

    for {name, src, reason} <- inline_native do
      erl = Path.join(tmp, "#{name}.erl")
      File.write!(erl, src)

      {:ok, _} =
        :compile.file(String.to_charlist(erl), [
          :debug_info,
          {:outdir, String.to_charlist(tmp)},
          :return_errors
        ])

      assert {:error, msg} = Reader.read_file(Path.join(tmp, "#{name}.beam"))
      assert msg =~ "#{name}.erl:"
      assert msg =~ reason
    end
  end

  test "tuple-record guards, zero-field records, nested updates, and is_record error order agree with BEAM",
       %{tmp: tmp} do
    erl_path = Path.join(tmp, "record_edges.erl")

    File.write!(erl_path, """
    -module(record_edges).
    -export([init/1, handle_call/3, handle_cast/2]).
    -record(empty, {}).
    -record(st, {stock = 0, reserved = 0, name = none}).
    -record(outer, {inner = #st{}, tag = ok}).
    init(N) -> {ok, #st{stock = N}}.
    make_st(0) -> bad;
    make_st(N) -> #st{stock = N}.
    handle_call({empty_upd, E}, _From, S) -> {reply, E#empty{}, S};
    handle_call({noop_upd, R}, _From, S) -> {reply, R#st{}, S};
    handle_call({upd_err, R}, _From, S) -> {reply, R#st{stock = 1 div 0}, S};
    handle_call({wild_ctor, V}, _From, S) -> {reply, #st{stock = V, _ = 0}, S};
    handle_call({nonlin, #st{stock = A, reserved = A}}, _From, S) -> {reply, A, S};
    handle_call({nonlin, _}, _From, S) -> {reply, diff, S};
    handle_call({call_read, N}, _From, S) -> {reply, (make_st(N))#st.stock, S};
    handle_call({call_upd, N}, _From, S) -> {reply, (make_st(N))#st{stock = 9}, S};
    handle_call({nested_upd, O, V}, _From, S) ->
      {reply, O#outer{inner = (O#outer.inner)#st{stock = V}}, S};
    handle_call({g_no_isrec, X}, _From, S) when X#st.stock > 0 -> {reply, pos, S};
    handle_call({g_no_isrec, _}, _From, S) -> {reply, nonpos, S};
    handle_call({g_not, X}, _From, S) when not is_record(X, st) -> {reply, not_st, S};
    handle_call({g_not, _}, _From, S) -> {reply, is_st, S};
    handle_call({g_or, X}, _From, S) when X#st.stock =:= 1; X =:= ok -> {reply, yes, S};
    handle_call({g_or, _}, _From, S) -> {reply, no, S};
    handle_call({g_orelse, X}, _From, S) when (X#st.stock =:= 1) orelse (X =:= ok) ->
      {reply, yes, S};
    handle_call({g_orelse, _}, _From, S) -> {reply, no, S};
    handle_call({is2_dyn, X, T}, _From, S) -> {reply, erlang:is_record(X, T), S};
    handle_call({is3_dyn, X, T, N}, _From, S) -> {reply, erlang:is_record(X, T, N), S};
    handle_call(err_order_is3, _From, S) -> {reply, erlang:is_record(1, 2, 1 div 0), S}.
    handle_cast(noop, S) -> {noreply, S}.
    """)

    {:ok, :record_edges} =
      :compile.file(String.to_charlist(erl_path), [
        :debug_info,
        {:outdir, String.to_charlist(tmp)},
        :return_errors
      ])

    beam = Path.join(tmp, "record_edges.beam")

    {:module, :record_edges} =
      :code.load_binary(:record_edges, String.to_charlist(beam), File.read!(beam))

    on_exit(fn ->
      :code.purge(:record_edges)
      :code.delete(:record_edges)
    end)

    {:ok, lowered} = Beam.lower_file(beam)

    # Verify --print-muro output parses and checks cleanly for record operations.
    muro_src = Muro.Beam.Lower.format_muro(lowered)
    assert {:ok, parsed_book} = Muro.Parser.parse(muro_src)
    assert :ok = Muro.Check.check_sig(parsed_book, fuel: 200_000)

    state = {:st, 5, 0, :none}

    msgs = [
      {:empty_upd, {:empty}},
      {:empty_upd, :bad},
      {:noop_upd, state},
      {:noop_upd, :bad},
      {:upd_err, :bad},
      {:wild_ctor, 7},
      {:nonlin, {:st, 3, 3, :x}},
      {:nonlin, {:st, 3, 4, :x}},
      {:call_read, 5},
      {:call_read, 0},
      {:call_upd, 5},
      {:call_upd, 0},
      {:nested_upd, {:outer, {:st, 9, 0, :none}, :ok}, 42},
      {:nested_upd, {:outer, :bad, :ok}, 42},
      {:g_no_isrec, {:st, 1, 0, :none}},
      {:g_no_isrec, {:st, 0, 0, :none}},
      {:g_no_isrec, :bad},
      {:g_not, :bad},
      {:g_not, state},
      {:g_or, {:st, 1, 0, :none}},
      {:g_or, :ok},
      {:g_or, {:other, 1, 2, 3}},
      {:g_orelse, {:st, 1, 0, :none}},
      {:g_orelse, :ok},
      {:g_orelse, {:other, 1, 2, 3}},
      {:is2_dyn, {}, :st},
      {:is2_dyn, {:st}, :st},
      {:is2_dyn, {1, 2}, :st},
      {:is3_dyn, {}, :st, 0},
      {:is3_dyn, {:st}, :st, 1},
      {:is3_dyn, {1, 2}, :st, 2},
      {:is3_dyn, {:st, 1}, 123, :atom_size},
      :err_order_is3
    ]

    for msg <- msgs do
      {:ok, %{value: muro_val}} = Muro.Beam.Lower.eval_call(lowered, msg, state)
      beam_val = agree_beam(:record_edges, {:call, msg, state})

      assert muro_val == beam_val,
             "disagreement on #{inspect(msg)}:\n  lowered: #{inspect(muro_val)}\n  BEAM: #{inspect(beam_val)}"
    end
  end

  test "integer literals outside the signed 64-bit range lower and match BEAM", %{tmp: tmp} do
    beam = Path.join(tmp, "refuse_big_int.beam")
    assert {:ok, lowered} = Beam.lower_file(beam)

    for {msg, expected} <- [
          {:big, 9_223_372_036_854_775_808},
          {:small, -9_223_372_036_854_775_809}
        ] do
      assert {:ok, %{value: {:reply, ^expected, :ok}}} =
               Muro.Beam.Lower.eval_call(lowered, msg, :ok)

      assert agree_beam(:refuse_big_int, {:call, msg, :ok}) == {:reply, expected, :ok}
    end
  end

  test "is_list on improper lists agrees with live BEAM in guards and bodies", %{tmp: tmp} do
    erl_path = Path.join(tmp, "list_kind.erl")

    File.write!(erl_path, """
    -module(list_kind).
    -export([init/1, handle_call/3, handle_cast/2]).
    init(S) -> {ok, S}.
    handle_call({guard, X}, _From, S) when is_list(X) -> {reply, yes, S};
    handle_call({guard, _X}, _From, S) -> {reply, no, S};
    handle_call({body, X}, _From, S) -> {reply, is_list(X), S}.
    handle_cast(noop, S) -> {noreply, S}.
    """)

    {:ok, _} =
      :compile.file(String.to_charlist(erl_path), [
        :debug_info,
        {:outdir, String.to_charlist(tmp)},
        :return_errors
      ])

    beam = Path.join(tmp, "list_kind.beam")

    {:module, :list_kind} =
      :code.load_binary(:list_kind, String.to_charlist(beam), File.read!(beam))

    on_exit(fn ->
      :code.purge(:list_kind)
      :code.delete(:list_kind)
    end)

    {:ok, spec} =
      Spec.parse_string("""
      %{
        module: :list_kind,
        init: 0,
        clients: [
          c1: [
            {:call, {:guard, [1, 2]}, expect: :yes},
            {:call, {:guard, []}, expect: :yes},
            {:call, {:guard, [1 | 2]}, expect: :yes},
            {:call, {:guard, [1 | [2 | 3]]}, expect: :yes},
            {:call, {:guard, 1}, expect: :no},
            {:call, {:guard, :atom}, expect: :no},
            {:call, {:body, [1, 2, 3]}, expect: true},
            {:call, {:body, []}, expect: true},
            {:call, {:body, [1 | 2]}, expect: true},
            {:call, {:body, [1, 2 | 3]}, expect: true},
            {:call, {:body, 0}, expect: false},
            {:call, {:body, {1, 2}}, expect: false}
          ]
        ]
      }
      """)

    assert {:ok, report} = Beam.check_spec([beam], spec)

    for {key, res} <- report.evaluated do
      assert res.value == run_on_beam(:list_kind, key),
             "disagreement on #{inspect(key)}:\n  lowered: #{inspect(res.value)}\n  BEAM: #{inspect(run_on_beam(:list_kind, key))}"
    end
  end

  test "a user file ending in lib/gen_server.ex keeps handle_call, handle_cast, and handle_info",
       %{tmp: tmp} do
    kept_path = Path.expand(Path.join(tmp, "lib/gen_server.ex"))
    info_path = Path.expand(Path.join(tmp, "mylib/gen_server.ex"))
    File.mkdir_p!(Path.dirname(kept_path))
    File.mkdir_p!(Path.dirname(info_path))

    File.write!(kept_path, ~S"""
    defmodule Muro.BeamFixtures.UserLibGenServer do
      use GenServer

      @impl true
      def init(s), do: {:ok, s}

      @impl true
      def handle_call(:ping, _from, s), do: {:reply, :user_call, s}

      @impl true
      def handle_cast(:inc, n), do: {:noreply, n + 1}
    end
    """)

    File.write!(info_path, ~S"""
    defmodule Muro.BeamFixtures.UserMyLibGenServer do
      use GenServer

      @impl true
      def init(s), do: {:ok, s}

      @impl true
      def handle_call(:ping, _from, s), do: {:reply, :user_call, s}

      @impl true
      def handle_cast(:inc, n), do: {:noreply, n + 1}

      @impl true
      def handle_info(:tick, s), do: {:noreply, s}
    end
    """)

    prev_debug_info = Code.get_compiler_option(:debug_info)
    Code.put_compiler_option(:debug_info, true)

    {:ok, mods, _} =
      try do
        Kernel.ParallelCompiler.compile_to_path([kept_path, info_path], tmp,
          return_diagnostics: true
        )
      after
        Code.put_compiler_option(:debug_info, prev_debug_info)
      end

    on_exit(fn ->
      for mod <- mods do
        :code.purge(mod)
        :code.delete(mod)
      end
    end)

    kept_mod = Muro.BeamFixtures.UserLibGenServer
    info_mod = Muro.BeamFixtures.UserMyLibGenServer
    kept_beam = Path.join(tmp, "Elixir.Muro.BeamFixtures.UserLibGenServer.beam")
    info_beam = Path.join(tmp, "Elixir.Muro.BeamFixtures.UserMyLibGenServer.beam")

    assert core_file_annotation(kept_beam, kept_mod) =~ "lib/gen_server.ex"
    assert core_file_annotation(info_beam, info_mod) =~ "mylib/gen_server.ex"

    {:ok, kept_spec} =
      Spec.parse_string("""
      %{
        module: Muro.BeamFixtures.UserLibGenServer,
        init: 0,
        clients: [
          c1: [
            {:call, :ping, expect: :user_call},
            {:cast, :inc},
            {:call, :ping, expect: :user_call}
          ]
        ],
        ensures: fn s -> s == 1 end
      }
      """)

    assert {:ok, kept_report} = Beam.check_spec([kept_beam], kept_spec)

    for {key, res} <- kept_report.evaluated do
      assert res.value == run_on_beam(kept_mod, key),
             "user lib/gen_server.ex callback was dropped: #{inspect(key)}"
    end

    {:ok, info_spec} =
      Spec.parse_string("""
      %{
        module: Muro.BeamFixtures.UserMyLibGenServer,
        init: 0,
        clients: [c1: [{:info, :tick}, {:cast, :inc}]],
        ensures: fn s -> s == 1 end
      }
      """)

    assert {:ok, info_report} = Beam.check_spec([info_beam], info_spec)
    assert_beam_agrees(info_mod, info_report)
    assert info_report.evaluated |> Map.keys() |> Enum.any?(&match?({:info, _, _}, &1))
  end

  test "arithmetic past signed 64-bit boundaries in guards and bodies agrees with BEAM", %{
    tmp: tmp
  } do
    max_i64 = 9_223_372_036_854_775_807
    erl_path = Path.join(tmp, "overflow_ops.erl")

    File.write!(erl_path, """
    -module(overflow_ops).
    -export([init/1, handle_call/3, handle_cast/2]).
    init(S) -> {ok, S}.
    handle_call({cmp, N}, _From, S) when N + 1 > N -> {reply, grew, S};
    handle_call({cmp, _N}, _From, S) -> {reply, no, S};
    handle_call({lim, N}, _From, S) when N + 1 > 100 -> {reply, big, S};
    handle_call({lim, _N}, _From, S) -> {reply, small, S};
    handle_call({add, N}, _From, S) -> {reply, N + 1, S}.
    handle_cast(noop, S) -> {noreply, S}.
    """)

    {:ok, _} =
      :compile.file(String.to_charlist(erl_path), [
        :debug_info,
        {:outdir, String.to_charlist(tmp)},
        :return_errors
      ])

    erl_beam = Path.join(tmp, "overflow_ops.beam")

    {:module, :overflow_ops} =
      :code.load_binary(:overflow_ops, String.to_charlist(erl_beam), File.read!(erl_beam))

    ex_path = Path.join(tmp, "overflow_ops_ex.ex")

    File.write!(ex_path, ~S"""
    defmodule Muro.BeamFixtures.OverflowOps do
      use GenServer

      @impl true
      def init(s), do: {:ok, s}

      @impl true
      def handle_call({:cmp, n}, _from, s) when n + 1 > n, do: {:reply, :grew, s}
      def handle_call({:cmp, _n}, _from, s), do: {:reply, :no, s}

      def handle_call({:lim, n}, _from, s) when n + 1 > 100, do: {:reply, :big, s}
      def handle_call({:lim, _n}, _from, s), do: {:reply, :small, s}

      def handle_call({:add, n}, _from, s), do: {:reply, n + 1, s}

      @impl true
      def handle_cast(_msg, s), do: {:noreply, s}
    end
    """)

    prev_debug_info = Code.get_compiler_option(:debug_info)
    Code.put_compiler_option(:debug_info, true)

    {:ok, [ex_mod], _} =
      try do
        Kernel.ParallelCompiler.compile_to_path([ex_path], tmp, return_diagnostics: true)
      after
        Code.put_compiler_option(:debug_info, prev_debug_info)
      end

    ex_beam = Path.join(tmp, "Elixir.Muro.BeamFixtures.OverflowOps.beam")

    on_exit(fn ->
      for mod <- [:overflow_ops, ex_mod] do
        :code.purge(mod)
        :code.delete(mod)
      end
    end)

    spec_for = fn mod ->
      """
      %{
        module: #{inspect(mod)},
        init: 0,
        clients: [
          c1: [
            {:call, {:cmp, 5}, expect: :grew},
            {:call, {:lim, 1}, expect: :small},
            {:call, {:lim, 100}, expect: :big},
            {:call, {:add, 5}, expect: 6},
            {:call, {:cmp, #{max_i64}}, expect: :grew},
            {:call, {:lim, #{max_i64}}, expect: :big},
            {:call, {:add, #{max_i64}}, expect: #{max_i64 + 1}}
          ]
        ]
      }
      """
    end

    for {mod, beam} <- [{:overflow_ops, erl_beam}, {ex_mod, ex_beam}] do
      {:ok, spec} = Spec.parse_string(spec_for.(mod))
      assert {:ok, report} = Beam.check_spec([beam], spec)

      for {key, res} <- report.evaluated do
        assert res.value == run_on_beam(mod, key),
               "arbitrary-precision disagreement for #{inspect(mod)} on #{inspect(key)}"
      end
    end
  end

  test "map update in a spec is a line-numbered refusal" do
    predicate = """
    %{
      init: 0,
      clients: [c1: [{:call, :get}]],
      invariant: fn state -> %{state | stock: 1} == state end
    }
    """

    assert {:error, pred_msg} = Spec.parse_string(predicate, "upd.exs")
    assert pred_msg =~ "upd.exs:4:"
    assert pred_msg =~ "map update is not supported"

    literal = """
    %{
      init: %{state | stock: 1},
      clients: [c1: [{:call, :get}]]
    }
    """

    assert {:error, lit_msg} = Spec.parse_string(literal, "lit.exs")
    assert lit_msg =~ "lit.exs:2:"
    assert lit_msg =~ "map update is not supported"

    pattern = """
    %{
      init: 0,
      clients: [c1: [{:call, :get, expect: %{state | stock: 1}}]]
    }
    """

    assert {:error, pat_msg} = Spec.parse_string(pattern, "pat.exs")
    assert pat_msg =~ "pat.exs:3:"
    assert pat_msg =~ "map update is not supported"
  end

  test "handle_info, timeouts, and hibernate", %{tmp: tmp} do
    beam = Path.join(tmp, "info_ok.beam")

    bump = """
    %{
      module: :info_ok,
      init: 1,
      clients: [c1: [{:info, {:bump, 2}}, {:call, :get, expect: 3}]],
      ensures: fn n -> n == 3 end
    }
    """

    assert {:ok, bump_report} = check_src([beam], bump, "bump.exs")
    assert_beam_agrees(:info_ok, bump_report)

    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 module: :info_ok,
                 init: 1,
                 clients: [c1: [{:cast, :arm}]],
                 ensures: fn n -> n == 2 end
               }
               """,
               "arm.exs"
             )

    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 module: :info_ok,
                 init: 1,
                 clients: [c1: [{:cast, :sleep}]],
                 ensures: fn n -> n == 1 end
               }
               """,
               "sleep.exs"
             )

    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 module: :info_ok,
                 init: 1,
                 clients: [c1: [{:cast, :arm_send}]],
                 ensures: fn n -> n == 2 end
               }
               """,
               "arm_send.exs"
             )

    assert {:violation, neg} =
             check_src(
               [beam],
               """
               %{
                 module: :info_ok,
                 init: 1,
                 clients: [c1: [{:cast, :neg}]]
               }
               """,
               "neg.exs"
             )

    assert neg.reason == "negative timeout"

    assert {:violation, down} =
             check_src(
               [beam],
               """
               %{
                 module: :info_ok,
                 init: 4,
                 clients: [c1: [{:cast, :halt}], c2: [{:info, {:bump, 1}}]]
               }
               """,
               "halt.exs"
             )

    assert down.reason == "server info_ok is down"

    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 module: :info_ok,
                 init: 4,
                 clients: [c1: [{:cast, :halt}]],
                 ensures: fn n -> n == 4 end
               }
               """,
               "halt_ok.exs"
             )
  end

  test "residual cast and info after stop are discarded, and a leftover call is refused",
       %{tmp: tmp} do
    beam = Path.join(tmp, "residual_mail.beam")

    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 servers: [stopper: %{module: :residual_mail, init: 0}],
                 clients: [c1: [{:cast, :stopper, :stop_send}]],
                 ensures: fn st -> st.stopper == 0 end
               }
               """,
               "stop_send.exs"
             )

    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 servers: [stopper: %{module: :residual_mail, init: 0}],
                 clients: [c1: [{:cast, :stopper, :stop_cast}]],
                 ensures: fn st -> st.stopper == 0 end
               }
               """,
               "stop_cast.exs"
             )

    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 servers: [stopper: %{module: :residual_mail, init: 0}],
                 clients: [c1: [{:call, :stopper, :stop_send, expect: :stopped}]],
                 ensures: fn st -> st.stopper == 0 end
               }
               """,
               "stop_call.exs"
             )

    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 servers: [stopper: %{module: :residual_mail, init: 0}],
                 clients: [c1: [{:cast, :stopper, :ping}, {:cast, :stopper, :halt}]],
                 ensures: fn st -> st.stopper == 0 or st.stopper == {:got, :note, 0} end
               }
               """,
               "note_behind_halt.exs"
             )

    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 servers: [
                   stopper: %{module: :residual_mail, init: 0},
                   echo: %{module: :residual_mail, init: []}
                 ],
                 clients: [c1: [{:cast, :stopper, :stop_other}]],
                 ensures: fn st -> st.stopper == 0 and st.echo == {:got, :bye, []} end
               }
               """,
               "stop_other.exs"
             )

    assert {:violation, stuck} =
             check_src(
               [beam],
               """
               %{
                 servers: [
                   coord: %{module: :residual_mail, init: 0},
                   stopper: %{module: :residual_mail, init: 0}
                 ],
                 clients: [c1: [{:cast, :coord, :go}]]
               }
               """,
               "stuck_call.exs"
             )

    assert stuck.reason == "server stopper is down"
    stuck_text = Explorer.format_violation(stuck)
    assert stuck_text =~ ~r/^\s+\d+\. stopper is down$/m
    refute stuck_text =~ "client step error"

    assert {:violation, later} =
             check_src(
               [beam],
               """
               %{
                 servers: [stopper: %{module: :residual_mail, init: 0}],
                 clients: [c1: [{:cast, :stopper, :halt}, {:cast, :stopper, :later}]]
               }
               """,
               "later_cast.exs"
             )

    assert later.reason == "server stopper is down"
    assert Explorer.format_violation(later) =~ "c1 client step error"

    assert {:violation, timed} =
             check_src(
               [beam],
               """
               %{
                 servers: [stopper: %{module: :residual_mail, init: 0}],
                 clients: [c1: [{:cast, :stopper, :stop_timer}]]
               }
               """,
               "stop_timer.exs"
             )

    assert timed.reason == "server stopper is down"
  end

  test "a rescheduled release timer goes negative, and the one-shot variant holds", %{tmp: tmp} do
    bug = Path.join(tmp, "Elixir.Muro.BeamFixtures.ReleaseBug.beam")
    ok = Path.join(tmp, "Elixir.Muro.BeamFixtures.ReleaseOk.beam")

    bug_src = """
    %{
      module: Muro.BeamFixtures.ReleaseBug,
      init: 1,
      clients: [c1: [{:cast, :start}]],
      invariant: fn n -> n >= 0 end
    }
    """

    assert {:violation, report} = check_src([bug], bug_src, "release_bug.exs")
    assert report.reason == "invariant failed: n >= 0"
    assert report.final_state == -1
    text = Explorer.format_violation(report)
    assert text =~ "timer info :release"
    assert text =~ "send_after Muro.BeamFixtures.ReleaseBug :release"
    assert text =~ "release_bug.ex"

    assert {:ok, held} =
             check_src(
               [ok],
               """
               %{
                 module: Muro.BeamFixtures.ReleaseOk,
                 init: 1,
                 clients: [c1: [{:cast, :start}]],
                 invariant: fn n -> n >= 0 end,
                 ensures: fn n -> n == 0 end
               }
               """,
               "release_ok.exs"
             )

    assert held.states > 0
  end

  test "two servers that call each other deadlock, and a reply without a call holds", %{tmp: tmp} do
    cycle = Path.join(tmp, "ping_cycle.beam")
    ok = Path.join(tmp, "ping_ok.beam")

    assert {:violation, dead} =
             check_src(
               [cycle],
               """
               %{
                 servers: [
                   a: %{module: :ping_cycle, init: :b},
                   b: %{module: :ping_cycle, init: :a}
                 ],
                 clients: [c1: [{:call, :a, :ping}]]
               }
               """,
               "deadlock.exs"
             )

    assert dead.reason == "deadlock (a waits for b; b waits for a)"
    assert dead.states == 4
    assert dead.transitions == 3
    text = Explorer.format_violation(dead)
    assert text =~ "beam a, b:"
    assert text =~ "a call :ping calls b :ping"
    assert text =~ "b call :ping calls a :ping"
    assert text =~ "ping_cycle.erl"

    assert {:violation, missing} =
             check_src(
               [cycle],
               """
               %{
                 servers: [
                   a: %{module: :ping_cycle, init: :b},
                   b: %{module: :ping_cycle, init: :a}
                 ],
                 clients: [c1: [{:call, :a, :missing}]]
               }
               """,
               "missing.exs"
             )

    assert missing.reason == "no server registered as :missing"

    assert {:ok, _} =
             check_src(
               [ok],
               """
               %{
                 servers: [
                   a: %{module: :ping_ok, init: :b},
                   b: %{module: :ping_ok, init: :a}
                 ],
                 clients: [c1: [{:call, :a, :ping, expect: :pong}]],
                 ensures: fn st -> st.a == :b and st.b == :a end
               }
               """,
               "ping_ok.exs"
             )
  end

  test "two pickers lose stock under interleaving, and one atomic reserve holds", %{tmp: tmp} do
    beams = [
      Path.join(tmp, "Elixir.Muro.BeamFixtures.Inventory.beam"),
      Path.join(tmp, "Elixir.Muro.BeamFixtures.Picker.beam")
    ]

    assert {:violation, race} =
             check_src(
               beams,
               """
               %{
                 servers: [
                   inventory: %{module: Muro.BeamFixtures.Inventory, init: 1},
                   o1: %{module: Muro.BeamFixtures.Picker, init: :inventory},
                   o2: %{module: Muro.BeamFixtures.Picker, init: :inventory}
                 ],
                 clients: [
                   c1: [{:cast, :o1, {:buy, 1}}],
                   c2: [{:cast, :o2, {:buy, 1}}]
                 ],
                 invariant: fn st -> st.inventory >= 0 end
               }
               """,
               "race.exs"
             )

    assert race.reason == "invariant failed: st.inventory >= 0"
    assert race.final_state.inventory == -1
    text = Explorer.format_violation(race)
    assert text =~ "o1 cast {:buy, 1} calls inventory {:available, 1}"
    assert text =~ "inventory call {:available, 1} from o1 -> true"
    assert text =~ "cast inventory {:reserve, 1}"
    assert text =~ "inventory.ex"

    assert {:ok, held} =
             check_src(
               beams,
               """
               %{
                 servers: [
                   inventory: %{module: Muro.BeamFixtures.Inventory, init: 1},
                   o1: %{module: Muro.BeamFixtures.Picker, init: :inventory},
                   o2: %{module: Muro.BeamFixtures.Picker, init: :inventory}
                 ],
                 clients: [
                   c1: [{:cast, :o1, {:buy_ok, 1}}],
                   c2: [{:cast, :o2, {:buy_ok, 1}}]
                 ],
                 invariant: fn st -> st.inventory >= 0 end,
                 ensures: fn st -> st.inventory == 0 end
               }
               """,
               "atomic.exs"
             )

    assert held.states > 0
  end

  test "multi-server specs refuse unaddressed steps, mixed keys, and hot upgrade", %{tmp: tmp} do
    assert {:error, both} =
             Spec.parse_string(
               """
               %{
                 module: :ping_ok,
                 servers: [a: %{module: :ping_ok, init: :b}],
                 clients: [c1: [{:call, :a, :ping}]]
               }
               """,
               "both.exs"
             )

    assert both =~ "cannot set both :servers and :module"

    assert {:error, bare} =
             Spec.parse_string(
               """
               %{
                 servers: [a: %{module: :ping_ok, init: :a}],
                 clients: [c1: [{:call, :ping}]]
               }
               """,
               "bare.exs"
             )

    assert bare =~ "name the server"

    assert {:error, named} =
             Spec.parse_string(
               """
               %{
                 servers: [a: %{module: :ping_ok, init: :a}],
                 clients: [c1: [{:cast, :missing, :ping}]]
               }
               """,
               "named.exs"
             )

    assert named =~ "no server named :missing"

    beam = Path.join(tmp, "info_ok.beam")
    {:ok, lowered} = Beam.lower_file(beam)

    {:ok, up_spec} =
      Spec.parse_string(
        """
        %{
          module: :info_ok,
          init: 1,
          clients: [c1: [{:info, :tick}]]
        }
        """,
        "up.exs"
      )

    assert {:error, upgrade} =
             Explorer.check(lowered, up_spec, upgrade_to: %{module: :info_ok})

    assert upgrade =~ "hot upgrade with handle_info"

    assert {:error, multi_up} =
             check_src(
               [Path.join(tmp, "ping_ok.beam")],
               """
               %{
                 servers: [
                   a: %{module: :ping_ok, init: :b},
                   b: %{module: :ping_ok, init: :a}
                 ],
                 clients: [c1: [{:call, :a, :ping}]],
                 upgrade: %{module: :ping_ok}
               }
               """,
               "multi_up.exs"
             )

    assert multi_up =~ "hot upgrade with several servers"
  end

  test "two calls in one callback lower for Erlang and Elixir", %{tmp: tmp} do
    assert {:ok, erl} =
             check_pair(
               tmp,
               "two_calls.beam",
               :two_calls,
               ":idle",
               ":echo",
               "{:call, :worker, :go, expect: :two}",
               "st.worker == :echo and st.echo == :idle"
             )

    assert erl.states > 0

    assert {:ok, ex} =
             check_pair(
               tmp,
               "Elixir.Muro.BeamFixtures.TwoCallsEx.beam",
               Muro.BeamFixtures.TwoCallsEx,
               ":idle",
               ":echo",
               "{:call, :worker, :go, expect: :two}",
               "st.worker == :echo and st.echo == :idle"
             )

    assert ex.states > 0
  end

  test "a send before a call is delivered before the call, and a send after the reply follows it",
       %{tmp: tmp} do
    assert {:ok, report} =
             check_pair(
               tmp,
               "send_then_call.beam",
               :send_then_call,
               "[]",
               ":echo",
               "{:call, :worker, :go, expect: :pong}",
               "st.echo == [:bye, :ping, :hi] and st.worker == :echo"
             )

    assert report.states > 0
  end

  test "a call in one case arm lowers, and the other arm does not call", %{tmp: tmp} do
    beam = "case_call.beam"

    assert {:ok, _} =
             check_pair(
               tmp,
               beam,
               :case_call,
               ":up",
               ":echo",
               "{:call, :worker, {:go, true}, expect: :pong}",
               "st.echo == :up and st.worker == :echo"
             )

    assert {:ok, _} =
             check_pair(
               tmp,
               beam,
               :case_call,
               ":up",
               ":echo",
               "{:call, :worker, {:go, false}, expect: :skip}",
               "st.echo == :up and st.worker == :echo"
             )
  end

  test "call continuations keep effect order across nested, repeated, and branched calls",
       %{tmp: tmp} do
    beam = "call_shapes.beam"
    mod = :call_shapes

    assert {:ok, _} =
             check_pair(
               tmp,
               beam,
               mod,
               "[]",
               ":echo",
               "{:call, :worker, {:add_call, :echo}, expect: 2}",
               "st.echo == [{:echo, 2}]"
             )

    assert {:ok, _} =
             check_pair(
               tmp,
               beam,
               mod,
               "[]",
               ":echo",
               "{:call, :worker, {:keep_n, :echo}, expect: {2, :ping}}",
               "st.echo == [{:echo, :ping}] and st.worker == :echo"
             )

    assert {:ok, _} =
             check_pair(
               tmp,
               beam,
               mod,
               "[]",
               ":echo",
               "{:call, :worker, {:echo_call, :echo}, expect: :yes}",
               "st.echo == [{:echo, :yes}]"
             )

    assert {:ok, _} =
             check_pair(
               tmp,
               beam,
               mod,
               "[]",
               ":echo",
               "{:call, :worker, {:case_scrut, :echo}, expect: :got}",
               "st.echo == [{:echo, :ping}]"
             )

    assert {:ok, _} =
             check_pair(
               tmp,
               beam,
               mod,
               "[]",
               ":echo",
               "{:call, :worker, {:use_result, :echo}, expect: {:got, :ping}}",
               "st.echo == [{:echo, :ping}]"
             )

    assert {:ok, _} =
             check_pair(
               tmp,
               beam,
               mod,
               "[]",
               ":echo",
               "{:call, :worker, {:three, :echo}, expect: :three}",
               "st.echo == [{:echo, :three}, {:echo, :two}, {:echo, :one}]"
             )

    assert {:ok, _} =
             check_pair(
               tmp,
               beam,
               mod,
               "[]",
               ":echo",
               "{:call, :worker, {:pair, :echo}, expect: {:one, :two}}",
               "st.echo == [{:echo, :two}, {:echo, :one}]"
             )

    assert {:ok, _} =
             check_pair(
               tmp,
               beam,
               mod,
               "[]",
               ":echo",
               "{:call, :worker, {:nested, true, true, :echo}, expect: :ping}",
               "st.echo == [{:echo, :ping}]"
             )

    assert {:ok, _} =
             check_pair(
               tmp,
               beam,
               mod,
               "[]",
               ":echo",
               "{:call, :worker, {:nested, true, false, :echo}, expect: :inner}",
               "st.echo == []"
             )

    assert {:ok, _} =
             check_pair(
               tmp,
               beam,
               mod,
               "[]",
               ":echo",
               "{:call, :worker, {:nested, false, true, :echo}, expect: :outer}",
               "st.echo == []"
             )

    assert {:ok, _} =
             check_pair(
               tmp,
               beam,
               mod,
               "[]",
               ":echo",
               "{:call, :worker, {:after_cast, :echo}, expect: :ping}",
               "st.echo == [{:echo, :ping}, {:cast, :noticed}]"
             )

    assert {:ok, _} =
             check_pair(
               tmp,
               beam,
               mod,
               "[]",
               ":echo",
               "{:call, :worker, {:arm, true, :echo}, expect: :ping}",
               "st.echo == [{:echo, :ping}]"
             )

    assert {:ok, _} =
             check_pair(
               tmp,
               beam,
               mod,
               "[]",
               ":echo",
               "{:call, :worker, {:arm, false, :echo}, expect: :sent}",
               "st.echo == [{:info, :side}]"
             )

    assert {:ok, _} =
             check_pair(
               tmp,
               beam,
               mod,
               "[]",
               ":echo",
               "{:call, :worker, {:nest_msg, :echo}, expect: :inner}",
               "st.echo == [{:call, :inner}, {:echo, :inner}]"
             )

    assert {:ok, _} =
             check_pair(
               tmp,
               beam,
               mod,
               "[]",
               ":echo",
               "{:cast, :worker, {:ask, :echo}}",
               "st.worker == {:asked, :ping} and st.echo == [{:echo, :ping}]"
             )

    assert {:ok, _} =
             check_pair(
               tmp,
               beam,
               mod,
               "[]",
               ":echo",
               "{:info, :worker, {:ask, :echo}}",
               "st.worker == {:asked, :ping} and st.echo == [{:echo, :ping}]"
             )

    assert {:violation, dead} =
             check_src(
               [Path.join(tmp, beam)],
               """
               %{
                 servers: [
                   self_call: %{module: :call_shapes, init: :self_call}
                 ],
                 clients: [c1: [{:call, :self_call, :self_ping}]]
               }
               """,
               "self_call.exs"
             )

    assert dead.reason == "deadlock (self_call waits for self_call)"
    assert dead.states == 3
    assert dead.transitions == 2
  end

  test "Elixir call continuations cover send, nested case, cast, and info", %{tmp: tmp} do
    beam = "Elixir.Muro.BeamFixtures.CallShapesEx.beam"
    mod = Muro.BeamFixtures.CallShapesEx

    assert {:ok, _} =
             check_pair(
               tmp,
               beam,
               mod,
               "[]",
               ":echo",
               "{:call, :worker, {:send_then, :echo}, expect: :ping}",
               "st.echo == [{:info, :bye}, {:echo, :ping}, {:info, :hi}]"
             )

    assert {:ok, _} =
             check_pair(
               tmp,
               beam,
               mod,
               "[]",
               ":echo",
               "{:call, :worker, {:nested, true, true, :echo}, expect: :ping}",
               "st.echo == [{:echo, :ping}]"
             )

    assert {:ok, _} =
             check_pair(
               tmp,
               beam,
               mod,
               "[]",
               ":echo",
               "{:call, :worker, {:nested, false, true, :echo}, expect: :outer}",
               "st.echo == []"
             )

    assert {:ok, _} =
             check_pair(
               tmp,
               beam,
               mod,
               "[]",
               ":echo",
               "{:call, :worker, {:pair, :echo}, expect: {:one, :two}}",
               "st.echo == [{:echo, :two}, {:echo, :one}]"
             )

    assert {:ok, _} =
             check_pair(
               tmp,
               beam,
               mod,
               "[]",
               ":echo",
               "{:cast, :worker, {:ask, :echo}}",
               "st.worker == {:asked, :ping} and st.echo == [{:echo, :ping}]"
             )

    assert {:ok, _} =
             check_pair(
               tmp,
               beam,
               mod,
               "[]",
               ":echo",
               "{:info, :worker, {:ask, :echo}}",
               "st.worker == {:asked, :ping} and st.echo == [{:echo, :ping}]"
             )
  end

  test "World preserves last_reply across cast and info before if_reply and case_reply", %{
    tmp: tmp
  } do
    info_beam = Path.join(tmp, "info_ok.beam")

    # Single-server World: call -> cast -> if_reply and call -> info -> case_reply.
    # Also verify a later call overwrites last_reply.
    assert {:ok, _} =
             check_src(
               [info_beam],
               """
               %{
                 module: :info_ok,
                 init: 1,
                 clients: [
                   c1: [
                     {:call, :get},
                     {:cast, :noop},
                     {:if_reply, 1, [{:info, {:bump, 5}}], [{:info, {:bump, 99}}]},
                     {:call, :get},
                     {:info, {:bump, 4}},
                     {:case_reply, [
                       {6, [{:call, :get, expect: 10}]},
                       {_, [{:call, :get, expect: -1}]}
                     ]}
                   ]
                 ],
                 ensures: fn s -> s == 10 end
               }
               """,
               "reply_across_cast_info.exs"
             )

    # Multi-server World: addressed call -> cast -> if_reply and info -> case_reply.
    assert {:ok, _} =
             check_src(
               [info_beam],
               """
               %{
                 servers: [
                   a: %{module: :info_ok, init: 1},
                   b: %{module: :info_ok, init: 10}
                 ],
                 clients: [
                   c1: [
                     {:call, :a, :get},
                     {:cast, :b, :noop},
                     {:if_reply, 1, [{:info, :a, {:bump, 2}}], []},
                     {:info, :b, {:bump, 5}},
                     {:case_reply, [
                       {1, [{:call, :a, :get, expect: 3}]},
                       {_, [{:call, :a, :get, expect: -1}]}
                     ]}
                   ]
                 ],
                 ensures: fn st -> st.a == 3 and st.b == 15 end
               }
               """,
               "multi_reply_across.exs"
             )

    # Without a prior call, cast/info before if_reply is still a violation.
    assert {:violation, before_call} =
             check_src(
               [info_beam],
               """
               %{
                 module: :info_ok,
                 init: 1,
                 clients: [
                   c1: [
                     {:cast, :noop},
                     {:if_reply, 1, [], []}
                   ]
                 ]
               }
               """,
               "cast_before_call.exs"
             )

    assert before_call.reason == "client c1 used if_reply before any call"
  end

  test "structurally recursive effectful local helpers type-check and preserve effect order", %{
    tmp: tmp
  } do
    erl = Path.join(tmp, "rec_fx.erl")

    File.write!(erl, ~S"""
    -module(rec_fx).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2]).

    init(S) -> {ok, S}.

    handle_call(get, _From, S) -> {reply, S, S}.

    handle_cast({fanout, Items, Target}, S) ->
        notify_all(Items, Target),
        {noreply, S};
    handle_cast({ordered, Items, Target}, S) ->
        notify_ordered(Items, Target),
        {noreply, S};
    handle_cast({item, X}, S) ->
        {noreply, [X | S]}.

    notify_all([], _Target) -> ok;
    notify_all([H | T], Target) ->
        gen_server:cast(Target, {item, H}),
        notify_all(T, Target).

    notify_ordered([], _Target) -> ok;
    notify_ordered([H | T], Target) ->
        notify_ordered(T, begin gen_server:cast(Target, {item, {step, H}}), Target end).
    """)

    {:ok, :rec_fx} =
      :compile.file(String.to_charlist(erl), [
        :debug_info,
        {:outdir, String.to_charlist(tmp)},
        :return_errors
      ])

    beam = Path.join(tmp, "rec_fx.beam")

    assert {:ok, muro_src} = Beam.print_muro([beam])
    assert {:ok, parsed} = Muro.Parser.parse(muro_src)
    assert :ok == Muro.Check.check_sig(parsed, fuel: Beam.default_fuel())

    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 servers: [
                   sender: %{module: :rec_fx, init: :ok},
                   sink: %{module: :rec_fx, init: []}
                 ],
                 clients: [
                   c1: [{:cast, :sender, {:fanout, [1, 2, 3], :sink}}]
                 ],
                 ensures: fn st -> st.sink == [3, 2, 1] end
               }
               """,
               "rec_fx_fanout.exs"
             )

    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 servers: [
                   sender: %{module: :rec_fx, init: :ok},
                   sink: %{module: :rec_fx, init: []}
                 ],
                 clients: [
                   c1: [{:cast, :sender, {:ordered, [:a, :b], :sink}}]
                 ],
                 ensures: fn st -> st.sink == [{:step, :b}, {:step, :a}] end
               }
               """,
               "rec_fx_ordered.exs"
             )
  end

  test "multi-server public_state keeps stopped servers with nil state visible and hides unbooted servers",
       %{tmp: tmp} do
    erl = Path.join(tmp, "nil_stop.erl")

    File.write!(erl, ~S"""
    -module(nil_stop).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2]).

    init(fail_fx) ->
        gen_server:cast(missing_srv, boom),
        {ok, nil};
    init(S) ->
        {ok, S}.

    handle_call(get, _From, S) -> {reply, S, S}.

    handle_cast(halt, _S) -> {stop, normal, nil};
    handle_cast(noop, S) -> {noreply, S}.
    """)

    {:ok, :nil_stop} =
      :compile.file(String.to_charlist(erl), [
        :debug_info,
        {:outdir, String.to_charlist(tmp)},
        :return_errors
      ])

    beam = Path.join(tmp, "nil_stop.beam")

    assert {:ok, _} =
             check_src(
               [beam],
               """
               %{
                 servers: [
                   a: %{module: :nil_stop, init: nil},
                   b: %{module: :nil_stop, init: :alive}
                 ],
                 clients: [c1: [{:cast, :a, :halt}]],
                 invariant: fn st -> Map.has_key?(st, :a) and st.a == nil and st.b == :alive end,
                 ensures: fn st -> Map.has_key?(st, :a) and st.a == nil and st.b == :alive end
               }
               """,
               "nil_stop_ok.exs"
             )

    # Server `b` has not booted when server `a`'s init effect fails, so `b` stays hidden while `a` is visible.
    assert {:violation, boot_fail} =
             check_src(
               [beam],
               """
               %{
                 servers: [
                   a: %{module: :nil_stop, init: :fail_fx},
                   b: %{module: :nil_stop, init: :never_booted}
                 ],
                 clients: [c1: []]
               }
               """,
               "nil_stop_unbooted.exs"
             )

    assert boot_fail.reason == "no server registered as :missing_srv"
    assert boot_fail.final_state == %{a: nil}
  end

  test "unmatched function_clause in an effectful callback reports no matching clause", %{
    tmp: tmp
  } do
    erl = Path.join(tmp, "stale_clause_fx.erl")

    File.write!(erl, ~S"""
    -module(stale_clause_fx).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2, handle_info/2]).

    init(S) ->
        erlang:send(self(), hi),
        {ok, S}.

    handle_call(get, _From, S) -> {reply, S, S}.

    handle_cast(known, S) ->
        erlang:send(self(), note),
        {noreply, S}.

    handle_info(_Msg, S) -> {noreply, S}.
    """)

    {:ok, :stale_clause_fx} =
      :compile.file(String.to_charlist(erl), [
        :debug_info,
        {:outdir, String.to_charlist(tmp)},
        :return_errors
      ])

    beam = Path.join(tmp, "stale_clause_fx.beam")
    {:ok, lowered} = Beam.lower_file(beam)

    assert {:ok, %{value: {:beam_error, "function_clause"}, clause_index: 0, clause: nil}} =
             Muro.Beam.Lower.eval_cast(lowered, :unknown, 0)

    assert {:violation, report} =
             check_src(
               [beam],
               """
               %{
                 module: :stale_clause_fx,
                 init: 0,
                 clients: [c1: [{:cast, :unknown}]]
               }
               """,
               "stale_clause_fx.exs"
             )

    assert report.reason == "handle_cast/2 raised function_clause on :unknown"
    text = Explorer.format_violation(report)
    assert text =~ "c1 cast :unknown -> error(function_clause) [no matching clause]"
  end

  test "unmatched clauses in inlined GenServer.call/2 helpers report function_clause while real case keeps case_clause",
       %{tmp: tmp} do
    erl = Path.join(tmp, "sync_helper_clause.erl")

    File.write!(erl, ~S"""
    -module(sync_helper_clause).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2]).

    init(S) -> {ok, S}.

    handle_call({pure, X}, _From, T) -> {reply, h_pure(X), T};
    handle_call({fx, X}, _From, T) -> {reply, h_fx(X, T), T};
    handle_call({sync, X}, _From, T) -> {reply, h_sync(X, T), T};
    handle_call({sync_guard, X}, _From, T) -> {reply, h_sync_guard(X, T), T};
    handle_call({sync_case, A, B}, _From, T) -> {reply, h_sync_case(A, B, T), T};
    handle_call({sync_then_call, X}, _From, T) ->
        A = h_sync(X, T),
        B = gen_server:call(T, ping),
        {reply, {A, B}, T};
    handle_call({real_case, X}, _From, T) ->
        R = case X of
            ok -> gen_server:call(T, ping)
        end,
        {reply, R, T};
    handle_call({real_if, X}, _From, T) ->
        R = if
            X == ok -> gen_server:call(T, ping)
        end,
        {reply, R, T};
    handle_call(ping, _From, S) -> {reply, pong, S}.

    handle_cast(_Msg, S) -> {noreply, S}.

    h_pure(ok) -> done.

    h_fx(ok, Target) ->
        gen_server:cast(Target, hi),
        done.

    h_sync(ok, Target) ->
        gen_server:call(Target, ping).

    h_sync_guard(X, Target) when is_integer(X), X > 0 ->
        gen_server:call(Target, ping).

    h_sync_case(ok, X, Target) ->
        case X of
            good -> gen_server:call(Target, ping)
        end.
    """)

    {:ok, :sync_helper_clause} =
      :compile.file(String.to_charlist(erl), [
        :debug_info,
        {:outdir, String.to_charlist(tmp)},
        :return_errors
      ])

    beam = Path.join(tmp, "sync_helper_clause.beam")

    assert {:ok, muro_src} = Beam.print_muro([beam])
    assert {:ok, parsed} = Muro.Parser.parse(muro_src)
    assert :ok == Muro.Check.check_sig(parsed, fuel: Beam.default_fuel())

    {:ok, lowered} = Beam.lower_file(beam)

    for msg <- [
          {:pure, :bad},
          {:fx, :bad},
          {:sync, :bad},
          {:sync_guard, 0},
          {:sync_case, :bad, :good}
        ] do
      assert {:ok, %{value: {:beam_error, "function_clause"}}} =
               Muro.Beam.Lower.eval_call(lowered, msg, :echo),
             "expected function_clause for #{inspect(msg)}"
    end

    for msg <- [{:sync_case, :ok, :bad}, {:real_case, :bad}] do
      assert {:ok, %{value: {:beam_error, "case_clause"}}} =
               Muro.Beam.Lower.eval_call(lowered, msg, :echo),
             "expected case_clause for #{inspect(msg)}"
    end

    assert {:ok, %{value: {:beam_error, "if_clause"}}} =
             Muro.Beam.Lower.eval_call(lowered, {:real_if, :bad}, :echo)

    assert {:violation, v} =
             check_pair(
               tmp,
               "sync_helper_clause.beam",
               :sync_helper_clause,
               ":idle",
               ":echo",
               "{:call, :worker, {:sync, :bad}}",
               "true"
             )

    assert v.reason == "handle_call/3 raised function_clause on {:sync, :bad}"

    assert {:ok, _} =
             check_pair(
               tmp,
               "sync_helper_clause.beam",
               :sync_helper_clause,
               ":idle",
               ":echo",
               "{:call, :worker, {:sync_then_call, :ok}, expect: {:pong, :pong}}",
               "st.echo == :idle and st.worker == :echo"
             )
  end

  test "multi-server traces report unstarted servers, failed suspend targets, and Elixir module names cleanly",
       %{tmp: tmp} do
    # 1. Sending a cast, info, or timer during init/1 to a server listed later reports "has not started".
    init_later_erl = Path.join(tmp, "init_send_later.erl")

    File.write!(init_later_erl, ~S"""
    -module(init_send_later).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2, handle_info/2]).

    init({cast, Target}) ->
        gen_server:cast(Target, hi),
        {ok, ready};
    init({send, Target}) ->
        erlang:send(Target, hi),
        {ok, ready};
    init({timer, Target}) ->
        erlang:send_after(1, Target, hi),
        {ok, ready};
    init(S) ->
        {ok, S}.

    handle_call(get, _From, S) -> {reply, S, S}.
    handle_cast(_Msg, S) -> {noreply, S}.
    handle_info(_Msg, S) -> {noreply, S}.
    """)

    {:ok, :init_send_later} =
      :compile.file(String.to_charlist(init_later_erl), [
        :debug_info,
        {:outdir, String.to_charlist(tmp)},
        :return_errors
      ])

    init_later_beam = Path.join(tmp, "init_send_later.beam")

    for kind <- [:cast, :send, :timer] do
      assert {:violation, v} =
               check_src(
                 [init_later_beam],
                 """
                 %{
                   servers: [
                     a: %{module: :init_send_later, init: {#{inspect(kind)}, :b}},
                     b: %{module: :init_send_later, init: :ok}
                   ],
                   clients: [c1: []]
                 }
                 """,
                 "init_later_#{kind}.exs"
               )

      assert v.reason == "server b has not started"
      assert v.final_state == %{a: :ready}
    end

    # 2. Failed effect before GenServer.call/2 preserves the call target in the trace (no blank target).
    fail_sus_erl = Path.join(tmp, "fail_before_call.erl")

    File.write!(fail_sus_erl, ~S"""
    -module(fail_before_call).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2]).

    init(S) -> {ok, S}.

    handle_call(go, _From, Target) ->
        gen_server:cast(missing_srv, hi),
        R = gen_server:call(Target, ping),
        {reply, R, Target};
    handle_call(ping, _From, S) ->
        {reply, pong, S}.

    handle_cast(_Msg, S) -> {noreply, S}.
    """)

    {:ok, :fail_before_call} =
      :compile.file(String.to_charlist(fail_sus_erl), [
        :debug_info,
        {:outdir, String.to_charlist(tmp)},
        :return_errors
      ])

    fail_sus_beam = Path.join(tmp, "fail_before_call.beam")

    assert {:violation, sus_v} =
             check_src(
               [fail_sus_beam],
               """
               %{
                 servers: [
                   a: %{module: :fail_before_call, init: :b},
                   b: %{module: :fail_before_call, init: :idle}
                 ],
                 clients: [c1: [{:call, :a, :go}]]
               }
               """,
               "fail_before_call.exs"
             )

    assert sus_v.reason == "no server registered as :missing_srv"
    sus_text = Explorer.format_violation(sus_v)
    assert sus_text =~ "a call :go calls b :ping"
    refute sus_text =~ "calls  :ping"

    # 3. Elixir module atoms in format_step/2 omit the Elixir. prefix (init, call, call_out, resume).
    two_calls_ex_beam = Path.join(tmp, "Elixir.Muro.BeamFixtures.TwoCallsEx.beam")

    assert {:violation, ex_v} =
             check_src(
               [two_calls_ex_beam],
               """
               %{
                 servers: [
                   {:"Elixir.Muro.BeamFixtures.EchoSrv",
                    %{module: Muro.BeamFixtures.TwoCallsEx, init: :idle}},
                   {:"Elixir.Muro.BeamFixtures.WorkSrv",
                    %{module: Muro.BeamFixtures.TwoCallsEx, init: Muro.BeamFixtures.EchoSrv}}
                 ],
                 clients: [c1: [{:call, Muro.BeamFixtures.WorkSrv, :go}]],
                 ensures: fn _ -> false end
               }
               """,
               "ex_mod_names.exs"
             )

    ex_text = Explorer.format_violation(ex_v)
    assert ex_text =~ "Muro.BeamFixtures.EchoSrv init(:idle)"
    assert ex_text =~ "Muro.BeamFixtures.WorkSrv call :go calls Muro.BeamFixtures.EchoSrv :one"
    assert ex_text =~ "Muro.BeamFixtures.EchoSrv call :one from Muro.BeamFixtures.WorkSrv -> :one"
    assert ex_text =~ "Muro.BeamFixtures.WorkSrv resumes :go -> :two"
    refute ex_text =~ "Elixir."

    # Single-server Elixir module self-call also omits Elixir. in call_out and deadlock steps.
    assert {:violation, self_v} =
             check_src(
               [two_calls_ex_beam],
               """
               %{
                 module: Muro.BeamFixtures.TwoCallsEx,
                 init: Muro.BeamFixtures.TwoCallsEx,
                 clients: [c1: [{:call, :go}]]
               }
               """,
               "ex_self_deadlock.exs"
             )

    self_text = Explorer.format_violation(self_v)

    assert self_text =~
             "Muro.BeamFixtures.TwoCallsEx call :go calls Muro.BeamFixtures.TwoCallsEx :one"

    assert self_text =~
             "deadlock (Muro.BeamFixtures.TwoCallsEx waits for Muro.BeamFixtures.TwoCallsEx)"

    refute self_text =~ "Elixir."
  end

  test "GenServer.call/2 inside init/1, recursive sync helpers, and GenServer.call/3 timeouts", %{
    tmp: tmp
  } do
    # 1. GenServer.call/2 in an untaken init/1 clause (direct and via helper) is refused statically.
    init_call_direct = Path.join(tmp, "refuse_init_call_direct.erl")

    File.write!(init_call_direct, ~S"""
    -module(refuse_init_call_direct).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2]).

    init(ok) -> {ok, 0};
    init(ask) ->
        R = gen_server:call(other, ping),
        {ok, R}.

    handle_call(get, _From, S) -> {reply, S, S}.
    handle_cast(_Msg, S) -> {noreply, S}.
    """)

    init_call_helper = Path.join(tmp, "refuse_init_call_helper.erl")

    File.write!(init_call_helper, ~S"""
    -module(refuse_init_call_helper).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2]).

    init(ok) -> {ok, 0};
    init(ask) -> {ok, ask_other(other)}.

    handle_call(get, _From, S) -> {reply, S, S}.
    handle_cast(_Msg, S) -> {noreply, S}.

    ask_other(Target) -> gen_server:call(Target, ping).
    """)

    # 2. GenServer.call/2 inside a recursive local helper is refused statically.
    rec_sync = Path.join(tmp, "refuse_rec_sync.erl")

    File.write!(rec_sync, ~S"""
    -module(refuse_rec_sync).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2]).

    init(S) -> {ok, S}.

    handle_call({each, Xs}, _From, Target) ->
        {reply, call_all(Xs, Target), Target}.

    handle_cast(_Msg, S) -> {noreply, S}.

    call_all([], _Target) -> ok;
    call_all([H | T], Target) ->
        gen_server:call(Target, H),
        call_all(T, Target).
    """)

    # 3. GenServer.call/3 with infinity is accepted; finite timeout is refused.
    call3_ok = Path.join(tmp, "call3_inf_ok.erl")

    File.write!(call3_ok, ~S"""
    -module(call3_inf_ok).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2]).

    init(S) -> {ok, S}.

    handle_call(go, _From, Target) ->
        R = gen_server:call(Target, ping, infinity),
        {reply, R, Target};
    handle_call(ping, _From, S) ->
        {reply, pong, S}.

    handle_cast(_Msg, S) -> {noreply, S}.
    """)

    call3_bad = Path.join(tmp, "refuse_call3_finite.erl")

    File.write!(call3_bad, ~S"""
    -module(refuse_call3_finite).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2]).

    init(S) -> {ok, S}.

    handle_call(go, _From, Target) ->
        R = gen_server:call(Target, ping, 5000),
        {reply, R, Target}.

    handle_cast(_Msg, S) -> {noreply, S}.
    """)

    for erl <- [init_call_direct, init_call_helper, rec_sync, call3_ok, call3_bad] do
      {:ok, _} =
        :compile.file(String.to_charlist(erl), [
          :debug_info,
          {:outdir, String.to_charlist(tmp)},
          :return_errors
        ])
    end

    assert {:error, init_direct_msg} =
             Beam.lower_file(Path.join(tmp, "refuse_init_call_direct.beam"))

    assert init_direct_msg =~ "GenServer.call/2 inside init/1 is not supported"
    assert init_direct_msg =~ "refuse_init_call_direct.erl:7"

    # Untaken init clause is still refused when running a spec whose init takes the first clause.
    assert {:error, init_spec_msg} =
             check_src(
               [Path.join(tmp, "refuse_init_call_direct.beam")],
               """
               %{
                 module: :refuse_init_call_direct,
                 init: :ok,
                 clients: [c1: [{:call, :get, expect: 0}]]
               }
               """,
               "init_untaken.exs"
             )

    assert init_spec_msg =~ "GenServer.call/2 inside init/1 is not supported"

    assert {:error, init_helper_msg} =
             Beam.lower_file(Path.join(tmp, "refuse_init_call_helper.beam"))

    assert init_helper_msg =~ "GenServer.call/2 inside init/1 is not supported"
    assert init_helper_msg =~ "refuse_init_call_helper.erl:6"

    assert {:error, rec_sync_msg} = Beam.lower_file(Path.join(tmp, "refuse_rec_sync.beam"))
    assert rec_sync_msg =~ "GenServer.call/2 inside recursive local helper call_all/2"

    assert {:ok, _} =
             check_pair(
               tmp,
               "call3_inf_ok.beam",
               :call3_inf_ok,
               ":idle",
               ":echo",
               "{:call, :worker, :go, expect: :pong}",
               "st.echo == :idle and st.worker == :echo"
             )

    assert {:error, call3_bad_msg} =
             Reader.read_file(Path.join(tmp, "refuse_call3_finite.beam"))

    assert call3_bad_msg =~ "GenServer.call/3 timeout is not supported"
    assert call3_bad_msg =~ "refuse_call3_finite.erl:8"
  end

  test "handle_call stop without reply, missing handle_info/2, and send/send_after refusals", %{
    tmp: tmp
  } do
    # 1. handle_call/3 returning {:stop, reason, state} without a reply applies prior effects first.
    stop_noreply_erl = Path.join(tmp, "call_stop_noreply.erl")

    File.write!(stop_noreply_erl, ~S"""
    -module(call_stop_noreply).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2]).

    init(S) -> {ok, S}.

    handle_call({halt_ok, Sink}, _From, _S) ->
        gen_server:cast(Sink, before_stop),
        {stop, normal, stopped};
    handle_call(halt_bad_fx, _From, _S) ->
        gen_server:cast(missing_srv, boom),
        {stop, normal, stopped}.

    handle_cast(Msg, S) when is_list(S) -> {noreply, [Msg | S]};
    handle_cast(_Msg, S) -> {noreply, S}.
    """)

    # 2. Server without handle_info/2 + timer/info delivery and non-integer send_after time.
    no_info_erl = Path.join(tmp, "no_handle_info_srv.erl")

    File.write!(no_info_erl, ~S"""
    -module(no_handle_info_srv).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2]).

    init(S) -> {ok, S}.
    handle_call(arm_self, _From, S) ->
        erlang:send_after(1, self(), tick),
        {reply, ok, S};
    handle_call(bad_time, _From, S) ->
        erlang:send_after(later, self(), tick),
        {reply, ok, S}.
    handle_cast(_Msg, S) -> {noreply, S}.
    """)

    # 3. erlang:send_after/4 and Process.send/3 refusals.
    bad_send_after4_erl = Path.join(tmp, "refuse_erl_send_after4.erl")

    File.write!(bad_send_after4_erl, ~S"""
    -module(refuse_erl_send_after4).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2]).

    init(S) -> {ok, S}.
    handle_call(go, _From, S) ->
        erlang:send_after(1, self(), tick, [{abs, true}]),
        {reply, ok, S}.
    handle_cast(_Msg, S) -> {noreply, S}.
    """)

    bad_proc_send3_erl = Path.join(tmp, "refuse_proc_send3_erl.erl")

    File.write!(bad_proc_send3_erl, ~S"""
    -module(refuse_proc_send3_erl).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2]).

    init(S) -> {ok, S}.
    handle_call(go, _From, S) ->
        'Elixir.Process':send(self(), hi, [noconnect]),
        {reply, ok, S}.
    handle_cast(_Msg, S) -> {noreply, S}.
    """)

    for erl <- [stop_noreply_erl, no_info_erl, bad_send_after4_erl, bad_proc_send3_erl] do
      {:ok, _} =
        :compile.file(String.to_charlist(erl), [
          :debug_info,
          {:outdir, String.to_charlist(tmp)},
          :return_errors
        ])
    end

    stop_beam = Path.join(tmp, "call_stop_noreply.beam")

    assert {:violation, stop_v} =
             check_src(
               [stop_beam],
               """
               %{
                 servers: [
                   a: %{module: :call_stop_noreply, init: :up},
                   sink: %{module: :call_stop_noreply, init: []}
                 ],
                 clients: [c1: [{:call, :a, {:halt_ok, :sink}}]]
               }
               """,
               "call_stop_noreply_ok_fx.exs"
             )

    assert stop_v.reason == "server a stopped (:normal) without a reply"
    assert Explorer.format_violation(stop_v) =~ "effects: cast sink :before_stop"

    assert {:violation, stop_bad_fx} =
             check_src(
               [stop_beam],
               """
               %{
                 servers: [
                   a: %{module: :call_stop_noreply, init: :up}
                 ],
                 clients: [c1: [{:call, :a, :halt_bad_fx}]]
               }
               """,
               "call_stop_noreply_bad_fx.exs"
             )

    assert stop_bad_fx.reason == "no server registered as :missing_srv"

    no_info_beam = Path.join(tmp, "no_handle_info_srv.beam")

    assert {:violation, info_v} =
             check_src(
               [no_info_beam],
               """
               %{
                 module: :no_handle_info_srv,
                 init: 0,
                 clients: [c1: [{:info, :ping}]]
               }
               """,
               "no_info_direct.exs"
             )

    assert info_v.reason == "no handle_info/2"

    assert {:violation, timer_v} =
             check_src(
               [no_info_beam],
               """
               %{
                 module: :no_handle_info_srv,
                 init: 0,
                 clients: [c1: [{:call, :arm_self, expect: :ok}]]
               }
               """,
               "no_info_timer.exs"
             )

    assert timer_v.reason == "no handle_info/2"

    # Elixir `use GenServer` skips default handle_info/2, so delivering info is a violation.
    assert {:violation, ex_info_v} =
             check_src(
               [Path.join(tmp, "Elixir.Muro.BeamFixtures.CounterOk.beam")],
               """
               %{
                 module: Muro.BeamFixtures.CounterOk,
                 init: 0,
                 clients: [c1: [{:info, :unexpected}]]
               }
               """,
               "ex_no_info.exs"
             )

    assert ex_info_v.reason == "no handle_info/2"

    assert {:violation, bad_time_v} =
             check_src(
               [no_info_beam],
               """
               %{
                 module: :no_handle_info_srv,
                 init: 0,
                 clients: [c1: [{:call, :bad_time}]]
               }
               """,
               "bad_send_after_time.exs"
             )

    assert bad_time_v.reason == "unsupported timeout :later"

    assert {:error, erl_sa4_msg} =
             Reader.read_file(Path.join(tmp, "refuse_erl_send_after4.beam"))

    assert erl_sa4_msg =~ "erlang:send_after/4 options are not supported"

    assert {:error, proc_s3_erl_msg} =
             Reader.read_file(Path.join(tmp, "refuse_proc_send3_erl.beam"))

    assert proc_s3_erl_msg =~ "Process.send/3 options are not supported"

    # 4. Elixir Process.send/3, Process.send/2, Process.send_after/4, and GenServer.call/3 refusals.
    ex_refusals_src = Path.join(tmp, "refuse_process_ops.ex")

    File.write!(ex_refusals_src, ~S"""
    defmodule Muro.BeamFixtures.RefuseProcSend3 do
      use GenServer
      @impl true
      def init(s), do: {:ok, s}
      @impl true
      def handle_call(:go, _from, s) do
        Process.send(self(), :hi, [:noconnect])
        {:reply, :ok, s}
      end
    end

    defmodule Muro.BeamFixtures.RefuseProcSend2 do
      use GenServer
      @impl true
      def init(s), do: {:ok, s}
      @impl true
      def handle_call(:go, _from, s) do
        Process.send(self(), :hi)
        {:reply, :ok, s}
      end
    end

    defmodule Muro.BeamFixtures.RefuseProcSendAfter4 do
      use GenServer
      @impl true
      def init(s), do: {:ok, s}
      @impl true
      def handle_call(:go, _from, s) do
        Process.send_after(self(), :tick, 1, abs: true)
        {:reply, :ok, s}
      end
    end

    defmodule Muro.BeamFixtures.RefuseCall3Ex do
      use GenServer
      @impl true
      def init(s), do: {:ok, s}
      @impl true
      def handle_call(:go, _from, target) do
        {:reply, GenServer.call(target, :ping, 5000), target}
      end
    end
    """)

    prev_debug_info = Code.get_compiler_option(:debug_info)
    Code.put_compiler_option(:debug_info, true)

    {:ok, ex_mods, _} =
      try do
        ExUnit.CaptureIO.capture_io(:stderr, fn ->
          send(
            self(),
            {:compiled,
             Kernel.ParallelCompiler.compile_to_path([ex_refusals_src], tmp,
               return_diagnostics: true
             )}
          )
        end)

        assert_received {:compiled, res}
        res
      after
        Code.put_compiler_option(:debug_info, prev_debug_info)
      end

    on_exit(fn ->
      for m <- ex_mods do
        :code.purge(m)
        :code.delete(m)
      end
    end)

    assert {:error, ps3_msg} =
             Reader.read_file(Path.join(tmp, "Elixir.Muro.BeamFixtures.RefuseProcSend3.beam"))

    assert ps3_msg =~ "send/3 options are not supported"

    assert {:error, ps2_msg} =
             Reader.read_file(Path.join(tmp, "Elixir.Muro.BeamFixtures.RefuseProcSend2.beam"))

    assert ps2_msg =~ "remote call Process:send/2 is not supported"

    assert {:error, psa4_msg} =
             Reader.read_file(
               Path.join(tmp, "Elixir.Muro.BeamFixtures.RefuseProcSendAfter4.beam")
             )

    assert psa4_msg =~ "Process.send_after/4 options are not supported"

    assert {:error, call3_ex_msg} =
             Reader.read_file(Path.join(tmp, "Elixir.Muro.BeamFixtures.RefuseCall3Ex.beam"))

    assert call3_ex_msg =~ "GenServer.call/3 timeout is not supported"
  end

  test "wait-graph cycle detection catches call deadlocks alongside looping or unrelated servers",
       %{tmp: tmp} do
    bg_erl = Path.join(tmp, "cycle_bg_srv.erl")

    File.write!(bg_erl, ~S"""
    -module(cycle_bg_srv).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2, handle_info/2]).

    init(arm_timer) ->
        erlang:send_after(1, self(), tick),
        {ok, idle};
    init(arm_spin) ->
        gen_server:cast(self(), spin),
        {ok, idle};
    init(S) ->
        {ok, S}.

    handle_call(self_ping, _From, S) ->
        gen_server:call(self(), self_ping),
        {reply, ok, S};
    handle_call(arm_timeout, _From, S) ->
        {reply, ok, S, 0};
    handle_call(arm_timer, _From, S) ->
        erlang:send_after(1, self(), tick),
        {reply, ok, S};
    handle_call({ask, Target}, _From, S) ->
        R = gen_server:call(Target, ping),
        {reply, R, S};
    handle_call(ping, _From, S) ->
        {reply, pong, S}.

    handle_cast(spin, S) ->
        gen_server:cast(self(), spin),
        {noreply, S};
    handle_cast(bump, N) ->
        {noreply, N + 1};
    handle_cast({cast_and_wait, A, Slow}, S) ->
        gen_server:cast(A, start_cycle),
        R = gen_server:call(Slow, ping),
        {noreply, {S, R}};
    handle_cast(start_cycle, Other) ->
        gen_server:call(Other, ping),
        {noreply, Other}.

    handle_info(timeout, S) ->
        {noreply, S, 0};
    handle_info(tick, S) ->
        erlang:send_after(1, self(), tick),
        {noreply, S}.
    """)

    {:ok, :cycle_bg_srv} =
      :compile.file(String.to_charlist(bg_erl), [
        :debug_info,
        {:outdir, String.to_charlist(tmp)},
        :return_errors
      ])

    bg_beam = Path.join(tmp, "cycle_bg_srv.beam")
    cycle_beam = Path.join(tmp, "ping_cycle.beam")

    # 1. Self-call deadlock + timeout-0 heartbeat (both concurrent and pre-armed).
    assert {:violation, self_conc} =
             check_src(
               [bg_beam],
               """
               %{
                 servers: [
                   a: %{module: :cycle_bg_srv, init: :idle},
                   ticker: %{module: :cycle_bg_srv, init: :idle}
                 ],
                 clients: [
                   c1: [{:call, :a, :self_ping}],
                   c2: [{:call, :ticker, :arm_timeout}]
                 ]
               }
               """,
               "self_call_timeout_concurrent.exs"
             )

    assert self_conc.reason == "deadlock (a waits for a)"

    assert {:violation, self_seq} =
             check_src(
               [bg_beam],
               """
               %{
                 servers: [
                   a: %{module: :cycle_bg_srv, init: :idle},
                   ticker: %{module: :cycle_bg_srv, init: :idle}
                 ],
                 clients: [
                   c1: [{:call, :ticker, :arm_timeout, expect: :ok}, {:call, :a, :self_ping}]
                 ]
               }
               """,
               "self_call_timeout_armed.exs"
             )

    assert self_seq.reason == "deadlock (a waits for a)"
    refute Explorer.format_violation(self_seq) =~ "timeout info"

    # 2. Mutual cycle a <-> b + periodic send_after (init-armed and client-armed).
    assert {:violation, timer_init} =
             check_src(
               [cycle_beam, bg_beam],
               """
               %{
                 servers: [
                   a: %{module: :ping_cycle, init: :b},
                   b: %{module: :ping_cycle, init: :a},
                   ticker: %{module: :cycle_bg_srv, init: :arm_timer}
                 ],
                 clients: [c1: [{:call, :a, :ping}]]
               }
               """,
               "cycle_send_after_init.exs"
             )

    assert timer_init.reason == "deadlock (a waits for b; b waits for a)"
    timer_init_text = Explorer.format_violation(timer_init)
    assert timer_init_text =~ "counterexample (6 steps):"
    refute timer_init_text =~ "timer info"

    assert {:violation, timer_client} =
             check_src(
               [cycle_beam, bg_beam],
               """
               %{
                 servers: [
                   a: %{module: :ping_cycle, init: :b},
                   b: %{module: :ping_cycle, init: :a},
                   ticker: %{module: :cycle_bg_srv, init: :idle}
                 ],
                 clients: [
                   c1: [{:call, :ticker, :arm_timer, expect: :ok}, {:call, :a, :ping}]
                 ]
               }
               """,
               "cycle_send_after_client.exs"
             )

    assert timer_client.reason == "deadlock (a waits for b; b waits for a)"

    # 3. Mutual cycle a <-> b + self-cast loop with ensures: fn _ -> false end.
    assert {:violation, spin_client} =
             check_src(
               [cycle_beam, bg_beam],
               """
               %{
                 servers: [
                   a: %{module: :ping_cycle, init: :b},
                   b: %{module: :ping_cycle, init: :a},
                   spinner: %{module: :cycle_bg_srv, init: :idle}
                 ],
                 clients: [
                   c1: [{:call, :a, :ping}],
                   c2: [{:cast, :spinner, :spin}]
                 ],
                 ensures: fn _ -> false end
               }
               """,
               "cycle_spin_client.exs"
             )

    assert spin_client.reason == "deadlock (a waits for b; b waits for a)"

    assert {:violation, spin_init} =
             check_src(
               [cycle_beam, bg_beam],
               """
               %{
                 servers: [
                   a: %{module: :ping_cycle, init: :b},
                   b: %{module: :ping_cycle, init: :a},
                   spinner: %{module: :cycle_bg_srv, init: :arm_spin}
                 ],
                 clients: [c1: [{:call, :a, :ping}]],
                 ensures: fn _ -> false end
               }
               """,
               "cycle_spin_init.exs"
             )

    assert spin_init.reason == "deadlock (a waits for b; b waits for a)"

    # 4. Mutual cycle a <-> b + finite unrelated casts keeps the shortest trace.
    assert {:violation, finite} =
             check_src(
               [cycle_beam, bg_beam],
               """
               %{
                 servers: [
                   a: %{module: :ping_cycle, init: :b},
                   b: %{module: :ping_cycle, init: :a},
                   other: %{module: :cycle_bg_srv, init: 0}
                 ],
                 clients: [
                   c1: [{:call, :a, :ping}],
                   c2: [
                     {:cast, :other, :bump},
                     {:cast, :other, :bump},
                     {:cast, :other, :bump}
                   ]
                 ]
               }
               """,
               "cycle_finite_unrelated.exs"
             )

    assert finite.reason == "deadlock (a waits for b; b waits for a)"
    assert finite.final_state == %{a: :b, b: :a, other: 0}
    finite_text = Explorer.format_violation(finite)
    assert finite_text =~ "counterexample (6 steps):"
    refute finite_text =~ ":bump"
    refute finite_text =~ "c2"

    # 5. Cycle reason excludes unrelated waiting servers (lasso aa -> a -> b -> a and disjoint w -> slow).
    assert {:violation, lasso} =
             check_src(
               [cycle_beam, bg_beam],
               """
               %{
                 servers: [
                   aa: %{module: :cycle_bg_srv, init: :idle},
                   a: %{module: :ping_cycle, init: :b},
                   b: %{module: :ping_cycle, init: :a}
                 ],
                 clients: [c1: [{:call, :aa, {:ask, :a}}]]
               }
               """,
               "cycle_lasso.exs"
             )

    assert lasso.reason == "deadlock (a waits for b; b waits for a)"
    refute lasso.reason =~ "aa waits for"

    assert {:violation, disjoint} =
             check_src(
               [cycle_beam, bg_beam],
               """
               %{
                 servers: [
                   w: %{module: :cycle_bg_srv, init: :idle},
                   slow: %{module: :cycle_bg_srv, init: :idle},
                   a: %{module: :cycle_bg_srv, init: :b},
                   b: %{module: :ping_cycle, init: :a}
                 ],
                 clients: [c1: [{:cast, :w, {:cast_and_wait, :a, :slow}}]]
               }
               """,
               "cycle_disjoint_waiter.exs"
             )

    assert disjoint.reason == "deadlock (a waits for b; b waits for a)"
    refute disjoint.reason =~ "w waits for"
  end

  test "servers: accepts Elixir module alias keys, and nested or mutually recursive sync helpers behave cleanly",
       %{tmp: tmp} do
    two_calls_ex_beam = Path.join(tmp, "Elixir.Muro.BeamFixtures.TwoCallsEx.beam")

    # 1. servers: accepts Elixir module alias keys in both list-of-tuples and map forms.
    for {src, label} <- [
          {"""
           %{
             servers: [
               {Muro.BeamFixtures.EchoSrv,
                %{module: Muro.BeamFixtures.TwoCallsEx, init: :idle}},
               {Muro.BeamFixtures.WorkSrv,
                %{module: Muro.BeamFixtures.TwoCallsEx, init: Muro.BeamFixtures.EchoSrv}}
             ],
             clients: [c1: [{:call, Muro.BeamFixtures.WorkSrv, :go, expect: :two}]],
             ensures: fn st ->
               Map.get(st, Muro.BeamFixtures.EchoSrv) == :idle and
                 Map.get(st, Muro.BeamFixtures.WorkSrv) == Muro.BeamFixtures.EchoSrv
             end
           }
           """, "alias_servers_list.exs"},
          {"""
           %{
             servers: %{
               Muro.BeamFixtures.EchoSrv => %{module: Muro.BeamFixtures.TwoCallsEx, init: :idle},
               Muro.BeamFixtures.WorkSrv => %{
                 module: Muro.BeamFixtures.TwoCallsEx,
                 init: Muro.BeamFixtures.EchoSrv
               }
             },
             clients: [c1: [{:call, Muro.BeamFixtures.WorkSrv, :go, expect: :two}]],
             ensures: fn st ->
               Map.get(st, Muro.BeamFixtures.EchoSrv) == :idle and
                 Map.get(st, Muro.BeamFixtures.WorkSrv) == Muro.BeamFixtures.EchoSrv
             end
           }
           """, "alias_servers_map.exs"}
        ] do
      assert {:ok, _} = check_src([two_calls_ex_beam], src, label)
    end

    assert {:error, dup_msg} =
             Spec.parse_string(
               """
               %{
                 servers: [
                   {Muro.BeamFixtures.EchoSrv, %{module: :ping_ok, init: :a}},
                   {:"Elixir.Muro.BeamFixtures.EchoSrv", %{module: :ping_ok, init: :a}}
                 ],
                 clients: [c1: [{:call, Muro.BeamFixtures.EchoSrv, :ping}]]
               }
               """,
               "dup_alias_server.exs"
             )

    assert dup_msg =~ "duplicate server name"

    assert {:error, bad_key_msg} =
             Spec.parse_string(
               """
               %{
                 servers: [{123, %{module: :ping_ok, init: :a}}],
                 clients: [c1: [{:call, :a, :ping}]]
               }
               """,
               "bad_server_key.exs"
             )

    assert bad_key_msg =~ "server name must be an atom, got 123"

    # 2. Mutually recursive sync helpers are refused without extra unrolling.
    mutual_sync_erl = Path.join(tmp, "refuse_mutual_sync.erl")

    File.write!(mutual_sync_erl, ~S"""
    -module(refuse_mutual_sync).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2]).

    init(S) -> {ok, S}.
    handle_call({go, N}, _From, Target) -> {reply, sync_a(N, Target), Target}.
    handle_cast(_Msg, S) -> {noreply, S}.

    sync_a(0, Target) -> gen_server:call(Target, ping);
    sync_a(N, Target) -> sync_b(N - 1, Target).

    sync_b(0, Target) -> gen_server:call(Target, ping);
    sync_b(N, Target) -> sync_a(N - 1, Target).
    """)

    # 3. Nested non-recursive sync helpers and self/0 captured across GenServer.call/2.
    nested_self_erl = Path.join(tmp, "nested_sync_self.erl")

    File.write!(nested_self_erl, ~S"""
    -module(nested_sync_self).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2]).

    init(S) -> {ok, S}.

    handle_call({run, Target}, _From, S) ->
        Me = self(),
        R = outer_sync(Target),
        gen_server:cast(Me, {got, R}),
        {reply, R, S};
    handle_call(ping, _From, S) ->
        {reply, pong, S}.

    handle_cast({got, R}, S) -> {noreply, {done, R, S}}.

    outer_sync(Target) -> inner_sync(Target).
    inner_sync(Target) -> gen_server:call(Target, ping).
    """)

    for erl <- [mutual_sync_erl, nested_self_erl] do
      {:ok, _} =
        :compile.file(String.to_charlist(erl), [
          :debug_info,
          {:outdir, String.to_charlist(tmp)},
          :return_errors
        ])
    end

    assert {:error, mutual_msg} =
             Beam.lower_file(Path.join(tmp, "refuse_mutual_sync.beam"))

    assert mutual_msg =~ "GenServer.call/2 inside recursive local helper"

    assert {:ok, _} =
             check_src(
               [Path.join(tmp, "nested_sync_self.beam")],
               """
               %{
                 servers: [
                   echo: %{module: :nested_sync_self, init: :idle},
                   w1: %{module: :nested_sync_self, init: :s1},
                   w2: %{module: :nested_sync_self, init: :s2}
                 ],
                 clients: [
                   c1: [{:call, :w1, {:run, :echo}, expect: :pong}],
                   c2: [{:call, :w2, {:run, :echo}, expect: :pong}]
                 ],
                 ensures: fn st ->
                   st.w1 == {:done, :pong, :s1} and st.w2 == {:done, :pong, :s2}
                 end
               }
               """,
               "nested_sync_self.exs"
             )
  end

  defp check_pair(tmp, beam, mod, echo_init, worker_init, client, ensures) do
    check_src(
      [Path.join(tmp, beam)],
      """
      %{
        servers: [
          echo: %{module: #{inspect(mod)}, init: #{echo_init}},
          worker: %{module: #{inspect(mod)}, init: #{worker_init}}
        ],
        clients: [c1: [#{client}]],
        ensures: fn st -> #{ensures} end
      }
      """,
      "pair.exs"
    )
  end

  defp check_src(beams, src, label, opts \\ []) do
    {:ok, spec} = Spec.parse_string(src, label)
    Beam.check_spec(beams, spec, opts)
  end

  defp core_file_annotation(beam_path, mod) do
    {:ok, {^mod, [{:debug_info, {:debug_info_v1, backend, data}}]}} =
      :beam_lib.chunks(String.to_charlist(beam_path), [:debug_info])

    {:ok, core} = backend.debug_info(:core_v1, mod, data, [])

    Enum.find_value(:cerl.module_attrs(core), fn {k, v} ->
      if :cerl.is_literal(k) and :cerl.concrete(k) == :file and :cerl.is_literal(v) do
        case :cerl.concrete(v) do
          [{filename, _line} | _] -> to_string(filename)
          _ -> nil
        end
      end
    end)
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

  defp run_on_beam(mod, {:info, msg, state}), do: apply(mod, :handle_info, [msg, state])

  defp agree_beam(mod, key) do
    try do
      run_on_beam(mod, key)
    catch
      :error, :function_clause -> {:beam_error, "function_clause"}
      :error, :if_clause -> {:beam_error, "if_clause"}
      :error, :badarg -> {:beam_error, "badarg"}
      :error, :badarith -> {:beam_error, "badarith"}
      :error, {:badrecord, _} -> {:beam_error, "badrecord"}
      :error, {:badmatch, _} -> {:beam_error, "badmatch"}
      :error, {:case_clause, _} -> {:beam_error, "case_clause"}
      :error, {:badmap, _} -> {:beam_error, "badmap"}
      :error, {:badkey, _} -> {:beam_error, "badkey"}
    end
  end

  defp assert_beam_agrees(mod, report) do
    for {key, res} <- report.evaluated do
      beam_val = agree_beam(mod, key)

      assert res.value == beam_val,
             "disagreement for #{inspect(mod)} on #{inspect(key)}:\n" <>
               "  lowered Muro: #{inspect(res.value)}\n" <>
               "  BEAM VM:      #{inspect(beam_val)}"
    end
  end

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
