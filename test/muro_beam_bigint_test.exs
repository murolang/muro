defmodule Muro.BeamBigIntTest do
  use ExUnit.Case, async: false

  alias Muro.Beam
  alias Muro.Beam.{Lower, Spec}

  @i64_min -9_223_372_036_854_775_808
  @i64_max 9_223_372_036_854_775_807
  @u64_max 18_446_744_073_709_551_615
  @huge_pos 123_456_789_012_345_678_901_234_567_890_123_456_789_012_345_678_901
  @huge_neg -987_654_321_098_765_432_109_876_543_210_987_654_321_098_765_432_109
  @pow2_200 1_606_938_044_258_990_275_541_962_092_341_162_602_522_202_993_782_792_835_301_376

  setup_all do
    tmp =
      Path.join(System.tmp_dir!(), "muro_beam_bigint_test_#{System.unique_integer([:positive])}")

    File.mkdir_p!(tmp)

    erlc = System.find_executable("erlc") || raise "erlc not found on PATH"

    erl_arith = Path.join(tmp, "bigint_arith.erl")

    File.write!(erl_arith, ~S"""
    -module(bigint_arith).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2]).

    init(Init) ->
        {ok, Init}.

    handle_call(lit_pos, _From, S) ->
        {reply, 123456789012345678901234567890123456789012345678901, S};
    handle_call(lit_neg, _From, S) ->
        {reply, -987654321098765432109876543210987654321098765432109, S};
    handle_call({pos, A}, _From, S) -> {reply, +A, S};
    handle_call({neg, A}, _From, S) -> {reply, -A, S};
    handle_call({abs, A}, _From, S) -> {reply, abs(A), S};
    handle_call({add, A, B}, _From, S) -> {reply, A + B, S};
    handle_call({sub, A, B}, _From, S) -> {reply, A - B, S};
    handle_call({mul, A, B}, _From, S) -> {reply, A * B, S};
    handle_call({div_op, A, B}, _From, S) -> {reply, A div B, S};
    handle_call({rem_op, A, B}, _From, S) -> {reply, A rem B, S};
    handle_call({mixed, A, B, C, D}, _From, S) ->
        {reply, ((A * B - C) div D) + (A rem D), S};
    handle_call({acc, Delta}, _From, S) ->
        S2 = S + Delta,
        {reply, S2, S2}.

    handle_cast({mul_state, Factor}, S) ->
        {noreply, S * Factor}.
    """)

    erl_extra = Path.join(tmp, "bigint_extra.erl")

    File.write!(erl_extra, ~S"""
    -module(bigint_extra).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2]).

    init(Init) ->
        {ok, Init}.

    handle_call({pat, 9223372036854775808}, _From, S) ->
        {reply, matched_i64_max_plus_1, S};
    handle_call({pat, -9223372036854775809}, _From, S) ->
        {reply, matched_i64_min_minus_1, S};
    handle_call({pat, 123456789012345678901234567890123456789012345678901}, _From, S) ->
        {reply, matched_huge_pos, S};
    handle_call({pat, _}, _From, S) ->
        {reply, matched_other, S};
    handle_call({cmp, A, B}, _From, S) ->
        {reply, {A == B, A =:= B, A /= B, A =/= B, A < B, A =< B, A > B, A >= B, min(A, B), max(A, B)}, S};
    handle_call({guard_big, A}, _From, S) when is_integer(A), A * A > 1000000000000000000000000000000 ->
        {reply, huge_square, S};
    handle_call({guard_big, A}, _From, S) when is_integer(A), A + 1 > A ->
        {reply, grew, S};
    handle_call({guard_big, _}, _From, S) ->
        {reply, fallback, S};
    handle_call({guard_div0, A, B}, _From, S) when A div B > 0 ->
        {reply, pos_quot, S};
    handle_call({guard_div0, _A, _B}, _From, S) ->
        {reply, guard_failed, S};
    handle_call({map_keys, K1, K2}, _From, S) ->
        M0 = #{9223372036854775808 => lit_pos, -9223372036854775809 => lit_neg, 0 => zero},
        M = maps:put(K2, second, maps:put(K1, first, M0)),
        {reply, {maps:get(K1, M), maps:get(K2, M), maps:get(9223372036854775808, M), maps:size(M)}, S};
    handle_call({list_sum, Xs}, _From, S) ->
        {reply, lists:sum(Xs), S};
    handle_call({nth_idx, I, Xs}, _From, S) ->
        {reply, lists:nth(I, Xs), S};
    handle_call({elem_idx, I, T}, _From, S) ->
        {reply, element(I, T), S};
    handle_call({rec_size, T, N}, _From, S) ->
        {reply, erlang:is_record(T, st, N), S}.

    handle_cast(noop, S) ->
        {noreply, S}.
    """)

    for {mod, src} <- [{:bigint_arith, erl_arith}, {:bigint_extra, erl_extra}] do
      {out, 0} = System.cmd(erlc, ["+debug_info", "-o", tmp, src], stderr_to_stdout: true)
      assert out == "" or not String.contains?(out, "error"), out
      beam = Path.join(tmp, "#{mod}.beam")
      {:module, ^mod} = :code.load_binary(mod, String.to_charlist(beam), File.read!(beam))
    end

    erl_arith_beam = Path.join(tmp, "bigint_arith.beam")
    erl_extra_beam = Path.join(tmp, "bigint_extra.beam")

    ex_src = Path.join(tmp, "bigint_ops_ex.ex")

    File.write!(ex_src, ~S"""
    defmodule Muro.BeamBigIntTest.BigIntOpsEx do
      use GenServer

      @impl true
      def init(s), do: {:ok, s}

      @impl true
      def handle_call(:lit_pos, _from, s),
        do: {:reply, 123_456_789_012_345_678_901_234_567_890_123_456_789_012_345_678_901, s}

      def handle_call(:lit_neg, _from, s),
        do: {:reply, -987_654_321_098_765_432_109_876_543_210_987_654_321_098_765_432_109, s}

      def handle_call({:pat, 9_223_372_036_854_775_808}, _from, s),
        do: {:reply, :matched_i64_max_plus_1, s}

      def handle_call({:pat, -9_223_372_036_854_775_809}, _from, s),
        do: {:reply, :matched_i64_min_minus_1, s}

      def handle_call({:pat, _}, _from, s), do: {:reply, :matched_other, s}

      def handle_call({:pos, a}, _from, s), do: {:reply, +a, s}
      def handle_call({:neg, a}, _from, s), do: {:reply, -a, s}
      def handle_call({:abs, a}, _from, s), do: {:reply, abs(a), s}
      def handle_call({:add, a, b}, _from, s), do: {:reply, a + b, s}
      def handle_call({:sub, a, b}, _from, s), do: {:reply, a - b, s}
      def handle_call({:mul, a, b}, _from, s), do: {:reply, a * b, s}
      def handle_call({:div_op, a, b}, _from, s), do: {:reply, div(a, b), s}
      def handle_call({:rem_op, a, b}, _from, s), do: {:reply, rem(a, b), s}

      def handle_call({:cmp, a, b}, _from, s) do
        {:reply, {a == b, a === b, a != b, a !== b, a < b, a <= b, a > b, a >= b, min(a, b), max(a, b)}, s}
      end

      def handle_call({:guard_big, a}, _from, s)
          when is_integer(a) and a * a > 1_000_000_000_000_000_000_000_000_000_000 do
        {:reply, :huge_square, s}
      end

      def handle_call({:guard_big, a}, _from, s) when is_integer(a) and a + 1 > a do
        {:reply, :grew, s}
      end

      def handle_call({:guard_big, _}, _from, s), do: {:reply, :fallback, s}

      def handle_call({:guard_div0, a, b}, _from, s) when div(a, b) > 0,
        do: {:reply, :pos_quot, s}

      def handle_call({:guard_div0, _a, _b}, _from, s), do: {:reply, :guard_failed, s}

      def handle_call({:mixed, a, b, c, d}, _from, s) do
        {:reply, div(a * b - c, d) + rem(a, d), s}
      end

      def handle_call({:enum_sum, xs}, _from, s), do: {:reply, Enum.sum(xs), s}
      def handle_call({:enum_at, xs, i}, _from, s), do: {:reply, Enum.at(xs, i, :miss), s}
      def handle_call({:acc, delta}, _from, s), do: {:reply, s + delta, s + delta}

      @impl true
      def handle_cast({:mul_state, factor}, s), do: {:noreply, s * factor}
    end
    """)

    prev = Code.get_compiler_option(:debug_info)
    Code.put_compiler_option(:debug_info, true)

    {:ok, [ex_mod], _} =
      try do
        Kernel.ParallelCompiler.compile_to_path([ex_src], tmp, return_diagnostics: true)
      after
        Code.put_compiler_option(:debug_info, prev)
      end

    ex_beam = Path.join(tmp, "Elixir.Muro.BeamBigIntTest.BigIntOpsEx.beam")

    on_exit(fn ->
      for m <- [:bigint_arith, :bigint_extra, ex_mod] do
        :code.purge(m)
        :code.delete(m)
      end

      File.rm_rf!(tmp)
    end)

    {:ok,
     tmp: tmp,
     erl_arith_beam: erl_arith_beam,
     erl_extra_beam: erl_extra_beam,
     ex_beam: ex_beam,
     ex_mod: ex_mod}
  end

  defp agree_beam(mod, msg, state) do
    try do
      mod.handle_call(msg, {self(), make_ref()}, state)
    rescue
      ArithmeticError -> {:beam_error, "badarith"}
      ArgumentError -> {:beam_error, "badarg"}
      FunctionClauseError -> {:beam_error, "function_clause"}
      CaseClauseError -> {:beam_error, "case_clause"}
    catch
      :error, :badarith -> {:beam_error, "badarith"}
      :error, :badarg -> {:beam_error, "badarg"}
      :error, :function_clause -> {:beam_error, "function_clause"}
      :error, :case_clause -> {:beam_error, "case_clause"}
      :error, reason when is_atom(reason) -> {:beam_error, Atom.to_string(reason)}
    end
  end

  test "lowered BEAM runtime pins all NatPrim fast-path operations and avoids unary Peano on huge integers",
       %{erl_arith_beam: erl_arith_beam} do
    assert {:ok, lowered} = Beam.lower_file(erl_arith_beam)
    pinned = Muro.Emit.NatPrim.op_table(lowered.db_book)

    for op <- ~w(pred plus minus compare times quot rem) do
      assert Map.has_key?(pinned, op), "expected #{op} to be pinned in NatPrim.op_table"
    end

    # Evaluating 2^200 * (-2^200) must succeed quickly inside default fuel.
    {us, {:ok, %{value: {:reply, prod, 0}}}} =
      :timer.tc(fn ->
        Lower.eval_call(lowered, {:mul, @pow2_200, -@pow2_200}, 0, Beam.default_fuel())
      end)

    assert prod == -(@pow2_200 * @pow2_200)
    assert us < 5_000_000, "huge multiplication took #{us} us; expected O(1) NatPrim reduction"
  end

  test "differential test against live Erlang for literals, signs, boundaries, huge arithmetic, and division by zero",
       %{erl_arith_beam: erl_arith_beam} do
    assert {:ok, lowered} = Beam.lower_file(erl_arith_beam)

    values = [
      0,
      1,
      -1,
      7,
      -7,
      @i64_min,
      @i64_min - 1,
      @i64_min + 1,
      @i64_max,
      @i64_max + 1,
      @i64_max - 1,
      @u64_max,
      -@u64_max,
      @huge_pos,
      @huge_neg
    ]

    unary_cases =
      [:lit_pos, :lit_neg] ++
        for v <- values, op <- [:pos, :neg, :abs], do: {op, v}

    pairs = [
      {0, 0},
      {0, 1},
      {0, -1},
      {1, -1},
      {-1, 1},
      {7, 3},
      {-7, 3},
      {7, -3},
      {-7, -3},
      {2, 5},
      {-2, 5},
      {2, -5},
      {-2, -5},
      {6, 3},
      {-6, 3},
      {@i64_max, 1},
      {@i64_max, -1},
      {@i64_max, @i64_max},
      {@i64_min, -1},
      {@i64_min, 1},
      {@i64_min, -2},
      {@i64_min, @i64_min},
      {@i64_min, @i64_max},
      {@i64_max + 1, @i64_min - 1},
      {@u64_max, @u64_max},
      {@huge_pos, @huge_neg},
      {@huge_neg, @huge_pos},
      {@huge_pos, @huge_pos},
      {@huge_neg, @huge_neg},
      {@huge_pos, 0},
      {@huge_neg, 0},
      {@pow2_200, 3},
      {-@pow2_200, 3},
      {@pow2_200, -@u64_max}
    ]

    binary_cases =
      for {a, b} <- pairs,
          op <- [:add, :sub, :mul, :div_op, :rem_op] do
        {op, a, b}
      end

    mixed_cases = [
      {:mixed, @i64_max, @i64_max, @i64_min, 7},
      {:mixed, @huge_pos, -3, @huge_neg, -97},
      {:mixed, @huge_neg, @i64_min, @huge_pos, 0}
    ]

    for msg <- unary_cases ++ binary_cases ++ mixed_cases do
      assert {:ok, res} = Lower.eval_call(lowered, msg, 0),
             "eval_call failed for #{inspect(msg)}"

      expected = agree_beam(:bigint_arith, msg, 0)

      assert res.value == expected,
             "Erlang bigint arithmetic disagreement on #{inspect(msg)}:\n" <>
               "  lowered: #{inspect(res.value)}\n" <>
               "  BEAM:    #{inspect(expected)}"
    end
  end

  test "differential test against live Erlang for comparisons, guards, patterns, maps, lists, tuples, and records",
       %{erl_extra_beam: erl_extra_beam} do
    assert {:ok, lowered} = Beam.lower_file(erl_extra_beam)

    pattern_cases =
      for v <- [
            @i64_max,
            @i64_max + 1,
            @i64_min,
            @i64_min - 1,
            123_456_789_012_345_678_901_234_567_890_123_456_789_012_345_678_901,
            0,
            -1,
            :not_an_int
          ] do
        {:pat, v}
      end

    guard_big_cases =
      for v <- [0, 1, -1, @i64_min, @i64_max, @i64_max + 1, @huge_pos, @huge_neg, :not_int] do
        {:guard_big, v}
      end

    cmp_pairs = [
      {0, 0},
      {0, 1},
      {0, -1},
      {-1, 1},
      {@i64_min, @i64_min - 1},
      {@i64_max, @i64_max + 1},
      {@i64_min, @i64_max},
      {@huge_neg, @huge_pos},
      {@huge_pos, @huge_pos},
      {@huge_neg, @huge_neg},
      {@huge_neg, :atom},
      {@huge_pos, :atom},
      {:atom, @huge_pos}
    ]

    cmp_cases = for {a, b} <- cmp_pairs, do: {:cmp, a, b}

    guard_div0_cases = [
      {:guard_div0, 7, 3},
      {:guard_div0, -7, 3},
      {:guard_div0, @huge_pos, 0},
      {:guard_div0, @huge_neg, 0},
      {:guard_div0, @i64_min, -1},
      {:guard_div0, @huge_neg, -@u64_max}
    ]

    extra_cases = [
      {:map_keys, @huge_neg, @huge_pos},
      {:map_keys, @i64_min - 1, @i64_max + 1},
      {:list_sum, [@i64_max, @i64_max, @i64_min, @huge_pos, @huge_neg]},
      {:nth_idx, 1, [@huge_neg, @huge_pos]},
      {:nth_idx, 0, [1, 2]},
      {:nth_idx, -1, [1, 2]},
      {:nth_idx, @huge_pos, [1, 2]},
      {:elem_idx, 2, {@huge_neg, @huge_pos}},
      {:elem_idx, 0, {1, 2}},
      {:elem_idx, -5, {1, 2}},
      {:elem_idx, @huge_pos, {1, 2}},
      {:rec_size, {:st, @huge_pos}, 2},
      {:rec_size, {:st, @huge_pos}, 3},
      {:rec_size, {:st, @huge_pos}, 0},
      {:rec_size, {:st, @huge_pos}, -1}
    ]

    for msg <- pattern_cases ++ guard_big_cases ++ cmp_cases ++ guard_div0_cases ++ extra_cases do
      assert {:ok, res} = Lower.eval_call(lowered, msg, 0),
             "eval_call failed for #{inspect(msg)}"

      expected = agree_beam(:bigint_extra, msg, 0)

      assert res.value == expected,
             "Erlang bigint extra disagreement on #{inspect(msg)}:\n" <>
               "  lowered: #{inspect(res.value)}\n" <>
               "  BEAM:    #{inspect(expected)}"
    end
  end

  test "differential test against live Elixir GenServer including Enum and --print-muro round-trip",
       %{ex_beam: ex_beam, ex_mod: ex_mod} do
    assert {:ok, lowered} = Beam.lower_file(ex_beam)

    cases = [
      :lit_pos,
      :lit_neg,
      {:pat, @i64_max + 1},
      {:pat, @i64_min - 1},
      {:pat, 0},
      {:neg, @i64_min},
      {:abs, @i64_min},
      {:abs, @huge_neg},
      {:add, @i64_max, @i64_max},
      {:sub, @i64_min, @i64_max},
      {:mul, @i64_min, @i64_min},
      {:div_op, @i64_min, -1},
      {:rem_op, @i64_min, -1},
      {:div_op, @huge_neg, 7},
      {:rem_op, @huge_neg, 7},
      {:div_op, @huge_pos, 0},
      {:rem_op, @huge_neg, 0},
      {:guard_big, @huge_pos},
      {:guard_big, @i64_max},
      {:guard_div0, @huge_pos, 0},
      {:guard_div0, @huge_pos, 10},
      {:mixed, @huge_pos, @i64_min, @huge_neg, 13},
      {:enum_sum, [@i64_max, 1, @huge_pos, @huge_neg]},
      {:enum_at, [@huge_neg, @huge_pos], 0},
      {:enum_at, [@huge_neg, @huge_pos], -1},
      {:enum_at, [@huge_neg, @huge_pos], @huge_pos},
      {:enum_at, [@huge_neg, @huge_pos], @huge_neg}
    ]

    for msg <- cases do
      assert {:ok, res} = Lower.eval_call(lowered, msg, 0)
      expected = agree_beam(ex_mod, msg, 0)

      assert res.value == expected,
             "Elixir bigint disagreement on #{inspect(msg)}:\n" <>
               "  lowered: #{inspect(res.value)}\n" <>
               "  BEAM:    #{inspect(expected)}"
    end

    # Explorer spec with arbitrary-precision literals in init, messages, expect, invariant, ensures
    spec_src = """
    %{
      module: #{inspect(ex_mod)},
      init: #{@i64_max},
      clients: [
        c1: [
          {:call, {:acc, #{@huge_pos}}, expect: #{@i64_max + @huge_pos}},
          {:cast, {:mul_state, -2}}
        ]
      ],
      invariant: fn s -> is_integer(s) end,
      ensures: fn s -> s == -2 * (#{@i64_max} + #{@huge_pos}) end
    }
    """

    assert {:ok, spec} = Spec.parse_string(spec_src, "bigint_spec.exs")
    assert {:ok, _report} = Beam.check_spec([ex_beam], spec)

    # --print-muro round-trips and passes Muro type checking with huge integer literals
    assert {:ok, muro_src} = Beam.print_muro([ex_beam])
    assert {:ok, parsed} = Muro.Parser.parse(muro_src)
    assert :ok == Muro.Check.check_sig(parsed, fuel: Beam.default_fuel())
  end
end
