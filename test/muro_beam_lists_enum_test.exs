defmodule Muro.BeamListsEnumTest do
  use ExUnit.Case, async: false

  alias Muro.Beam
  alias Muro.Beam.{Explorer, Lower, Reader, Spec}

  @moduletag timeout: 180_000

  setup_all do
    tmp =
      Path.join(System.tmp_dir!(), "muro_beam_lists_enum_#{System.unique_integer([:positive])}")

    File.mkdir_p!(tmp)

    on_exit(fn -> File.rm_rf!(tmp) end)
    {:ok, tmp: tmp}
  end

  # -- Erlang lists and list-operator agreement tests -------------------------

  test "Erlang lists first-order and higher-order pure operations agree with BEAM", %{tmp: tmp} do
    erl_src = ~S"""
    -module(lists_pure_agree).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2, pub_double/1]).

    init(S) -> {ok, S}.

    double(X) -> X * 2.
    pub_double(X) -> X * 2.
    is_pos(X) -> X > 0.
    sub_acc(X, Acc) -> X - Acc.
    cons_acc(X, Acc) -> [X | Acc].
    div_by(X) -> 10 div X.
    div_acc(X, Acc) -> (10 div X) + Acc.
    bad_pred(X) -> X.
    add_acc(X, Acc) -> X + Acc.

    handle_call({rev1, Xs}, _From, S) -> {reply, lists:reverse(Xs), S};
    handle_call({rev2, Xs, Tail}, _From, S) -> {reply, lists:reverse(Xs, Tail), S};
    handle_call({mem, E, Xs}, _From, S) -> {reply, lists:member(E, Xs), S};
    handle_call({app, A, B}, _From, S) -> {reply, lists:append(A, B), S};
    handle_call({pp, A, B}, _From, S) -> {reply, A ++ B, S};
    handle_call({mm, A, B}, _From, S) -> {reply, A -- B, S};
    handle_call({sum, Xs}, _From, S) -> {reply, lists:sum(Xs), S};
    handle_call({last, Xs}, _From, S) -> {reply, lists:last(Xs), S};
    handle_call({nth, N, Xs}, _From, S) -> {reply, lists:nth(N, Xs), S};
    handle_call({max, Xs}, _From, S) -> {reply, lists:max(Xs), S};
    handle_call({min, Xs}, _From, S) -> {reply, lists:min(Xs), S};
    handle_call({del, E, Xs}, _From, S) -> {reply, lists:delete(E, Xs), S};
    handle_call({foldl_local, Xs, Acc}, _From, S) ->
        {reply, lists:foldl(fun sub_acc/2, Acc, Xs), S};
    handle_call({foldl_cons, Xs, Acc}, _From, S) ->
        {reply, lists:foldl(fun cons_acc/2, Acc, Xs), S};
    handle_call({foldl_var, Xs, Acc}, _From, S) ->
        F = fun add_acc/2,
        G = F,
        {reply, lists:foldl(G, Acc, Xs), S};
    handle_call({foldl_div, Xs, Acc}, _From, S) ->
        {reply, lists:foldl(fun div_acc/2, Acc, Xs), S};
    handle_call({foldr_cons, Xs, Acc}, _From, S) ->
        {reply, lists:foldr(fun cons_acc/2, Acc, Xs), S};
    handle_call({foldr_div, Xs, Acc}, _From, S) ->
        {reply, lists:foldr(fun div_acc/2, Acc, Xs), S};
    handle_call({map_local, Xs}, _From, S) ->
        {reply, lists:map(fun double/1, Xs), S};
    handle_call({map_mod, Xs}, _From, S) ->
        {reply, lists:map(fun ?MODULE:pub_double/1, Xs), S};
    handle_call({map_bif, Xs}, _From, S) ->
        {reply, lists:map(fun erlang:abs/1, Xs), S};
    handle_call({map_rem, Xs}, _From, S) ->
        {reply, lists:map(fun lists:reverse/1, Xs), S};
    handle_call({map_closure, Xs, K}, _From, S) ->
        {reply, lists:map(fun(X) -> X + K end, Xs), S};
    handle_call({map_multi, Xs}, _From, S) ->
        F = fun({A, B}) -> A + B; (X) -> X end,
        {reply, lists:map(F, Xs), S};
    handle_call({map_div, Xs}, _From, S) ->
        {reply, lists:map(fun div_by/1, Xs), S};
    handle_call({filter_local, Xs}, _From, S) ->
        {reply, lists:filter(fun is_pos/1, Xs), S};
    handle_call({filter_bad, Xs}, _From, S) ->
        {reply, lists:filter(fun bad_pred/1, Xs), S};
    handle_call({any_local, Xs}, _From, S) ->
        {reply, lists:any(fun is_pos/1, Xs), S};
    handle_call({any_bad, Xs}, _From, S) ->
        {reply, lists:any(fun bad_pred/1, Xs), S};
    handle_call({all_local, Xs}, _From, S) ->
        {reply, lists:all(fun is_pos/1, Xs), S};
    handle_call({all_bad, Xs}, _From, S) ->
        {reply, lists:all(fun bad_pred/1, Xs), S}.

    handle_cast(noop, S) -> {noreply, S}.
    """

    {mod, beam} = compile_and_load_erl!(tmp, :lists_pure_agree, erl_src)

    {:ok, lowered} = Beam.lower_file(beam)

    cases = [
      {:rev1, []},
      {:rev1, [1, 2, 3]},
      {:rev1, [1 | 2]},
      {:rev1, :bad},
      {:rev2, [1, 2], [3, 4]},
      {:rev2, [1, 2], :tail},
      {:rev2, [1 | 2], []},
      {:rev2, :bad, []},
      {:mem, 2, [1, 2, 3]},
      {:mem, 9, [1, 2, 3]},
      {:mem, 1, [1 | 2]},
      {:mem, 3, [1 | 2]},
      {:mem, 1, :bad},
      {:app, [1, 2], [3]},
      {:app, [1, 2], :tail},
      {:app, [], :tail},
      {:app, [1 | 2], [3]},
      {:pp, [1, 2], [3, 4]},
      {:pp, [1 | 2], [3]},
      {:mm, [1, 2, 1, 3], [1, 3]},
      {:mm, [1, 2], []},
      {:mm, [1 | 2], [1]},
      {:mm, [1], [1 | 2]},
      {:mm, :bad, []},
      {:sum, []},
      {:sum, [1, -4, 10]},
      {:sum, [1, :a]},
      {:sum, [:a | 2]},
      {:sum, [1 | 2]},
      {:sum, :bad},
      {:last, [7]},
      {:last, [1, 2, 9]},
      {:last, []},
      {:last, [1 | 2]},
      {:nth, 1, [10, 20]},
      {:nth, 2, [10, 20]},
      {:nth, 1, [10 | 20]},
      {:nth, 2, [10 | 20]},
      {:nth, 0, [10]},
      {:nth, 3, [10, 20]},
      {:nth, :a, [10]},
      {:max, [3, 1, 9, 2]},
      {:max, [1, :a, {2}]},
      {:max, []},
      {:max, [1 | 2]},
      {:min, [3, 1, 9, 2]},
      {:min, []},
      {:min, [1 | 2]},
      {:del, 2, [1, 2, 3, 2]},
      {:del, 9, [1, 2]},
      {:del, 1, [1 | 2]},
      {:del, 9, [1 | 2]},
      {:del, 1, :bad},
      {:foldl_local, [1, 2, 3], 0},
      {:foldl_local, [], 5},
      {:foldl_local, [1 | 2], 0},
      {:foldl_local, :bad, 0},
      {:foldl_cons, [1, 2, 3], []},
      {:foldl_var, [10, 20, 30], 5},
      {:foldl_div, [0 | :bad], 0},
      {:foldl_div, [2, 0], 0},
      {:foldr_cons, [1, 2, 3], []},
      {:foldr_div, [0 | :bad], 0},
      {:foldr_div, [2, 5], 0},
      {:map_local, [1, 2, 3]},
      {:map_local, []},
      {:map_local, [1 | 2]},
      {:map_local, :bad},
      {:map_mod, [3, 4]},
      {:map_bif, [-3, 0, 5]},
      {:map_rem, [[1, 2], [3, 4]]},
      {:map_closure, [1, 2, 3], 10},
      {:map_multi, [{1, 2}, 5, {3, 4}]},
      {:map_div, [0 | :bad]},
      {:filter_local, [-1, 0, 2, 5, -3]},
      {:filter_local, [1 | 2]},
      {:filter_local, :bad},
      {:filter_bad, [1]},
      {:any_local, [-1, 0, 3]},
      {:any_local, [-1, 0]},
      {:any_local, [1 | 2]},
      {:any_local, [-1 | 2]},
      {:any_local, :bad},
      {:any_bad, [1]},
      {:all_local, [1, 2, 3]},
      {:all_local, [1, 0, 3]},
      {:all_local, [0 | 2]},
      {:all_local, [1 | 2]},
      {:all_local, :bad},
      {:all_bad, [1]}
    ]

    for msg <- cases do
      assert {:ok, res} = Lower.eval_call(lowered, msg, :ok)
      beam_val = agree_beam(mod, {:call, msg, :ok})

      assert res.value == beam_val,
             "Erlang lists disagreement on #{inspect(msg)}:\n" <>
               "  lowered Muro: #{inspect(res.value)}\n" <>
               "  BEAM VM:      #{inspect(beam_val)}"
    end

    # Checked signed 64-bit overflow in lists:sum/1 and lists:foldl/3
    i64_max = 9_223_372_036_854_775_807

    assert {:ok, %{value: {:beam_error, "overflow"}}} =
             Lower.eval_call(lowered, {:sum, [i64_max, 1]}, :ok)

    assert {:ok, %{value: {:beam_error, "overflow"}}} =
             Lower.eval_call(lowered, {:foldl_var, [i64_max, 1], 0}, :ok)

    # --print-muro round-trips and passes Muro type checking
    assert {:ok, muro_src} = Beam.print_muro([beam])
    assert {:ok, parsed} = Muro.Parser.parse(muro_src)
    assert :ok == Muro.Check.check_sig(parsed, fuel: Beam.default_fuel())
  end

  # -- Elixir Enum agreement tests -------------------------------------------

  test "Elixir Enum first-order and higher-order pure operations agree with BEAM", %{tmp: tmp} do
    ex_src = ~S"""
    defmodule Muro.BeamFixtures.EnumPureAgree do
      use GenServer

      @impl true
      def init(s), do: {:ok, s}

      defp double(x), do: x * 2
      def pub_double(x), do: x * 2
      defp pos?(x), do: x > 0
      defp sub_acc(x, acc), do: x - acc
      defp identity(x), do: x
      defp div_by(x), do: div(10, x)

      @impl true
      def handle_call({:sum, xs}, _from, s), do: {:reply, Enum.sum(xs), s}
      def handle_call({:rev1, xs}, _from, s), do: {:reply, Enum.reverse(xs), s}
      def handle_call({:rev2, xs, tail}, _from, s), do: {:reply, Enum.reverse(xs, tail), s}
      def handle_call({:mem, xs, e}, _from, s), do: {:reply, Enum.member?(xs, e), s}
      def handle_call({:in_op, e, xs}, _from, s), do: {:reply, e in xs, s}
      def handle_call({:cnt1, xs}, _from, s), do: {:reply, Enum.count(xs), s}
      def handle_call({:empty, xs}, _from, s), do: {:reply, Enum.empty?(xs), s}
      def handle_call({:min, xs}, _from, s), do: {:reply, Enum.min(xs), s}
      def handle_call({:max, xs}, _from, s), do: {:reply, Enum.max(xs), s}
      def handle_call({:concat, a, b}, _from, s), do: {:reply, Enum.concat(a, b), s}
      def handle_call({:at2, xs, i}, _from, s), do: {:reply, Enum.at(xs, i), s}
      def handle_call({:at3, xs, i, d}, _from, s), do: {:reply, Enum.at(xs, i, d), s}
      def handle_call({:any1, xs}, _from, s), do: {:reply, Enum.any?(xs), s}
      def handle_call({:all1, xs}, _from, s), do: {:reply, Enum.all?(xs), s}
      def handle_call({:map_cap, xs}, _from, s), do: {:reply, Enum.map(xs, &double/1), s}
      def handle_call({:map_mod, xs}, _from, s), do: {:reply, Enum.map(xs, &__MODULE__.pub_double/1), s}
      def handle_call({:map_bif, xs}, _from, s), do: {:reply, Enum.map(xs, &abs/1), s}
      def handle_call({:map_rem, xs}, _from, s), do: {:reply, Enum.map(xs, &:lists.reverse/1), s}
      def handle_call({:map_anon, xs}, _from, s), do: {:reply, Enum.map(xs, &(&1 * 2 + 1)), s}
      def handle_call({:map_closure, xs, k}, _from, s), do: {:reply, Enum.map(xs, fn x -> x + k end), s}
      def handle_call({:map_nested, xss}, _from, s) do
        {:reply, Enum.map(xss, fn xs -> Enum.sum(xs) end), s}
      end
      def handle_call({:map_div, xs}, _from, s), do: {:reply, Enum.map(xs, &div_by/1), s}
      def handle_call({:filter_cap, xs}, _from, s), do: {:reply, Enum.filter(xs, &pos?/1), s}
      def handle_call({:filter_truthy, xs}, _from, s), do: {:reply, Enum.filter(xs, &identity/1), s}
      def handle_call({:filter_div, xs}, _from, s), do: {:reply, Enum.filter(xs, &div_by/1), s}
      def handle_call({:reject_cap, xs}, _from, s), do: {:reply, Enum.reject(xs, &pos?/1), s}
      def handle_call({:reduce3_cap, xs, acc}, _from, s), do: {:reply, Enum.reduce(xs, acc, &sub_acc/2), s}
      def handle_call({:reduce3_op, xs, acc}, _from, s), do: {:reply, Enum.reduce(xs, acc, &+/2), s}
      def handle_call({:reduce2_cap, xs}, _from, s), do: {:reply, Enum.reduce(xs, &sub_acc/2), s}
      def handle_call({:reduce2_div, xs}, _from, s) do
        {:reply, Enum.reduce(xs, fn x, acc -> div(10, x) + acc end), s}
      end
      def handle_call({:any2_truthy, xs}, _from, s), do: {:reply, Enum.any?(xs, &identity/1), s}
      def handle_call({:all2_truthy, xs}, _from, s), do: {:reply, Enum.all?(xs, &identity/1), s}
      def handle_call({:cnt2_cap, xs}, _from, s), do: {:reply, Enum.count(xs, &pos?/1), s}
      def handle_call({:find2_cap, xs}, _from, s), do: {:reply, Enum.find(xs, &pos?/1), s}
      def handle_call({:find3_cap, xs, defv}, _from, s), do: {:reply, Enum.find(xs, defv, &pos?/1), s}
      def handle_call({:pipe_sum, xs}, _from, s) do
        res = xs |> Enum.filter(&(&1 > 0)) |> Enum.map(&double/1) |> Enum.sum()
        {:reply, res, s}
      end
    end
    """

    {mod, beam} = compile_and_load_ex!(tmp, "enum_pure_agree.ex", ex_src)

    {:ok, lowered} = Beam.lower_file(beam)

    cases = [
      {:sum, []},
      {:sum, [1, 2, -5, 10]},
      {:sum, [1, :a]},
      {:sum, [:a | 2]},
      {:sum, [1 | 2]},
      {:sum, %{}},
      {:sum, %{a: 1}},
      {:sum, :bad},
      {:rev1, []},
      {:rev1, [1, 2, 3]},
      {:rev1, [1 | 2]},
      {:rev1, %{}},
      {:rev1, :bad},
      {:rev2, [1, 2], [3, 4]},
      {:rev2, [1, 2], [3 | 4]},
      {:rev2, [1 | 2], [3]},
      {:rev2, [1, 2], :tail},
      {:rev2, [], :tail},
      {:mem, [1, 2, 3], 2},
      {:mem, [1, 2, 3], 9},
      {:mem, [1 | 2], 1},
      {:mem, [1 | 2], 3},
      {:mem, %{a: 1}, {:a, 1}},
      {:mem, %{a: 1}, {:a, 2}},
      {:mem, %{a: 1}, :a},
      {:mem, :bad, 1},
      {:in_op, 2, [1, 2, 3]},
      {:in_op, 9, [1, 2, 3]},
      {:in_op, 1, [1 | 2]},
      {:in_op, 3, [1 | 2]},
      {:in_op, {:a, 1}, %{a: 1}},
      {:in_op, :a, %{a: 1}},
      {:in_op, 1, :bad},
      {:cnt1, []},
      {:cnt1, [1, 2, 3]},
      {:cnt1, [1 | 2]},
      {:cnt1, %{a: 1, b: 2}},
      {:cnt1, :bad},
      {:empty, []},
      {:empty, [1]},
      {:empty, [1 | 2]},
      {:empty, %{}},
      {:empty, %{a: 1}},
      {:empty, :bad},
      {:min, [3, 1, 2]},
      {:min, []},
      {:min, [1 | 2]},
      {:min, :bad},
      {:max, [3, 1, 2]},
      {:max, []},
      {:max, [1 | 2]},
      {:max, :bad},
      {:concat, [1, 2], [3, 4]},
      {:concat, [1, 2], [3 | 4]},
      {:concat, [], [1 | 2]},
      {:concat, [1 | 2], [3]},
      {:concat, [1, 2], :bad},
      {:at2, [10, 20, 30], 0},
      {:at2, [10, 20, 30], 2},
      {:at2, [10, 20, 30], -1},
      {:at2, [10, 20, 30], -3},
      {:at2, [10, 20, 30], -4},
      {:at2, [10, 20, 30], 5},
      {:at2, [], -1},
      {:at2, [10 | 20], 0},
      {:at2, [10 | 20], 1},
      {:at2, [10 | 20], -1},
      {:at2, [10], :bad_idx},
      {:at2, :bad, 0},
      {:at3, [10, 20], 5, :missing},
      {:any1, [false, nil, 0]},
      {:any1, [false, nil]},
      {:any1, [1 | 2]},
      {:any1, [false | 2]},
      {:all1, [1, 0, :ok, []]},
      {:all1, [1, nil, 2]},
      {:all1, [false | 2]},
      {:all1, [true | 2]},
      {:map_cap, [1, 2, 3]},
      {:map_cap, []},
      {:map_cap, [1 | 2]},
      {:map_cap, %{}},
      {:map_cap, :bad},
      {:map_mod, [4, 5]},
      {:map_bif, [-4, 0, 2]},
      {:map_rem, [[1, 2], [3]]},
      {:map_anon, [1, 2, 3]},
      {:map_closure, [1, 2, 3], 10},
      {:map_nested, [[1, 2], [], [3, 4, 5]]},
      {:map_div, [0 | :bad]},
      {:filter_cap, [-2, 0, 1, 3]},
      {:filter_truthy, [0, 1, false, nil, [], :ok]},
      {:filter_truthy, [1 | 2]},
      {:filter_div, [0 | :bad]},
      {:reject_cap, [-2, 0, 1, 3]},
      {:reduce3_cap, [1, 2, 3], 0},
      {:reduce3_cap, [1 | 2], 0},
      {:reduce3_cap, :bad, 0},
      {:reduce3_op, [10, 20, 30], 0},
      {:reduce2_cap, [10]},
      {:reduce2_cap, [10, 3]},
      {:reduce2_cap, []},
      {:reduce2_cap, [1 | 2]},
      {:reduce2_div, [1, 0 | :bad]},
      {:any2_truthy, [false, nil, 0]},
      {:any2_truthy, [1 | 2]},
      {:any2_truthy, [false | 2]},
      {:all2_truthy, [1, 0, :a]},
      {:all2_truthy, [nil | 2]},
      {:all2_truthy, [1 | 2]},
      {:cnt2_cap, [-1, 0, 2, 5]},
      {:cnt2_cap, [1 | 2]},
      {:find2_cap, [-1, 0, 4, 5]},
      {:find2_cap, [-1, 0]},
      {:find2_cap, [1 | 2]},
      {:find2_cap, [-1 | 2]},
      {:find3_cap, [-1, 0], :none},
      {:pipe_sum, [-2, 0, 3, 4]}
    ]

    for msg <- cases do
      assert {:ok, res} = Lower.eval_call(lowered, msg, :ok)
      beam_val = agree_beam(mod, {:call, msg, :ok})

      assert res.value == beam_val,
             "Elixir Enum disagreement on #{inspect(msg)}:\n" <>
               "  lowered Muro: #{inspect(res.value)}\n" <>
               "  BEAM VM:      #{inspect(beam_val)}"
    end

    # Signed 64-bit overflow in Enum.sum/1 and Enum.reduce/3
    i64_max = 9_223_372_036_854_775_807

    assert {:ok, %{value: {:beam_error, "overflow"}}} =
             Lower.eval_call(lowered, {:sum, [i64_max, 1]}, :ok)

    assert {:ok, %{value: {:beam_error, "overflow"}}} =
             Lower.eval_call(lowered, {:reduce3_op, [i64_max, 1], 0}, :ok)

    # Order-dependent Enum on non-empty map reports unsupported_enumerable
    # (never approximates BEAM's atom-index/hash map order), and remains a
    # violation even when may_crash: true.
    assert {:ok, %{value: {:beam_error, "unsupported_enumerable"}}} =
             Lower.eval_call(lowered, {:map_cap, %{a: 1}}, :ok)

    {:ok, crash_spec} =
      Spec.parse_string("""
      %{
        module: Muro.BeamFixtures.EnumPureAgree,
        init: :ok,
        may_crash: true,
        clients: [c1: [{:call, {:map_cap, %{a: 1}}, expect_exit: :unsupported_enumerable}]]
      }
      """)

    assert {:violation, report} = Beam.check_spec([beam], crash_spec)
    assert report.reason =~ "unsupported_enumerable"

    # --print-muro round-trips and passes Muro type checking
    assert {:ok, muro_src} = Beam.print_muro([beam])
    assert {:ok, parsed} = Muro.Parser.parse(muro_src)
    assert :ok == Muro.Check.check_sig(parsed, fuel: Beam.default_fuel())
  end

  # -- Interleaving checks (passing + counterexample with source lines) -------

  test "Erlang and Elixir gen_servers using lists/Enum pass when atomic and catch interleaving bugs",
       %{tmp: tmp} do
    erl_bug_src = ~S"""
    -module(ledger_lists_bug).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2]).

    init(Limit) -> {ok, #{limit => Limit, entries => []}}.

    add_amt(X, Acc) -> X + Acc.

    handle_call({can_spend, Amt}, _From, #{limit := Limit, entries := Es} = S) ->
        Used = lists:foldl(fun add_amt/2, 0, Es),
        {reply, Used + Amt =< Limit, S};
    handle_call({commit, Amt}, _From, #{entries := Es} = S) ->
        {reply, ok, S#{entries := lists:reverse([Amt | lists:reverse(Es)])}}.

    handle_cast(noop, S) -> {noreply, S}.
    """

    erl_ok_src = ~S"""
    -module(ledger_lists_ok).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2]).

    init(Limit) -> {ok, #{limit => Limit, entries => []}}.

    add_amt(X, Acc) -> X + Acc.

    handle_call({spend, Amt}, _From, #{limit := Limit, entries := Es} = S) ->
        Used = lists:foldl(fun add_amt/2, 0, Es),
        case Used + Amt =< Limit of
            true -> {reply, ok, S#{entries := lists:reverse([Amt | lists:reverse(Es)])}};
            false -> {reply, over_limit, S}
        end.

    handle_cast(noop, S) -> {noreply, S}.
    """

    {_m1, bug_beam} = compile_and_load_erl!(tmp, :ledger_lists_bug, erl_bug_src)
    {_m2, ok_beam} = compile_and_load_erl!(tmp, :ledger_lists_ok, erl_ok_src)

    {:ok, bug_spec} =
      Spec.parse_string("""
      %{
        module: :ledger_lists_bug,
        init: 10,
        clients: [
          c1: [
            {:call, {:can_spend, 7}},
            {:if_reply, true, [{:call, {:commit, 7}, expect: :ok}], []}
          ],
          c2: [
            {:call, {:can_spend, 7}},
            {:if_reply, true, [{:call, {:commit, 7}, expect: :ok}], []}
          ]
        ],
        invariant: fn s ->
          case s.entries do
            [] -> true
            [a] -> a <= s.limit
            [a, b] -> a + b <= s.limit
            _ -> false
          end
        end
      }
      """)

    assert {:violation, v} = Beam.check_spec([bug_beam], bug_spec)
    assert v.final_state == %{limit: 10, entries: [7, 7]}
    trace = Explorer.format_violation(v)
    assert trace =~ "ledger_lists_bug.erl:9"
    assert trace =~ "ledger_lists_bug.erl:12"

    {:ok, ok_spec} =
      Spec.parse_string("""
      %{
        module: :ledger_lists_ok,
        init: 10,
        clients: [
          c1: [{:call, {:spend, 7}}],
          c2: [{:call, {:spend, 7}}]
        ],
        invariant: fn s ->
          case s.entries do
            [] -> true
            [a] -> a <= s.limit
            [a, b] -> a + b <= s.limit
            _ -> false
          end
        end,
        ensures: fn s -> s.entries == [7] end
      }
      """)

    assert {:ok, report} = Beam.check_spec([ok_beam], ok_spec)
    assert report.states > 0

    # Elixir GenServer using Enum.filter/2, Enum.map/2, Enum.sum/1
    ex_bug_src = ~S"""
    defmodule Muro.BeamFixtures.BudgetEnumBug do
      use GenServer

      @impl true
      def init(limit), do: {:ok, %{limit: limit, items: []}}

      defp positive?(x), do: x > 0
      defp doubled(x), do: x * 2

      @impl true
      def handle_call({:fits?, x}, _from, s) do
        used = s.items |> Enum.filter(&positive?/1) |> Enum.map(&doubled/1) |> Enum.sum()
        {:reply, used + x * 2 <= s.limit, s}
      end

      def handle_call({:add, x}, _from, s) do
        {:reply, :ok, %{s | items: [x | s.items]}}
      end
    end
    """

    {_m3, ex_bug_beam} = compile_and_load_ex!(tmp, "budget_enum_bug.ex", ex_bug_src)

    {:ok, ex_bug_spec} =
      Spec.parse_string("""
      %{
        module: Muro.BeamFixtures.BudgetEnumBug,
        init: 10,
        clients: [
          c1: [
            {:call, {:fits?, 3}},
            {:if_reply, true, [{:call, {:add, 3}, expect: :ok}], []}
          ],
          c2: [
            {:call, {:fits?, 3}},
            {:if_reply, true, [{:call, {:add, 3}, expect: :ok}], []}
          ]
        ],
        invariant: fn s ->
          case s.items do
            [] -> true
            [a] -> a * 2 <= s.limit
            [a, b] -> (a + b) * 2 <= s.limit
            _ -> false
          end
        end
      }
      """)

    assert {:violation, ev} = Beam.check_spec([ex_bug_beam], ex_bug_spec)
    assert ev.final_state == %{limit: 10, items: [3, 3]}
    etrace = Explorer.format_violation(ev)
    assert etrace =~ "budget_enum_bug.ex:11"
    assert etrace =~ "budget_enum_bug.ex:16"
  end

  test "pure lists/Enum calls work alongside effects, GenServer.call suspensions, and self/0", %{
    tmp: tmp
  } do
    ex_src = ~S"""
    defmodule Muro.BeamFixtures.EnumWithEffects do
      use GenServer

      @impl true
      def init(peer), do: {:ok, %{peer: peer, log: []}}

      defp tag_self(x), do: {self(), x}

      @impl true
      def handle_call(:get_nums, _from, s), do: {:reply, [1, 2, 3], s}

      def handle_call({:fetch_and_shift, offset}, _from, s) do
        nums = GenServer.call(s.peer, :get_nums)
        shifted = Enum.map(nums, fn x -> x + offset end)
        GenServer.cast(s.peer, {:record, Enum.sum(shifted)})
        {:reply, shifted, s}
      end

      def handle_call({:tag_all, xs}, _from, s) do
        tags = Enum.map(xs, &tag_self/1)
        {:reply, tags, %{s | log: tags}}
      end

      @impl true
      def handle_cast({:record, n}, s) do
        {:noreply, %{s | log: [n | s.log]}}
      end
    end
    """

    {_mod, beam} = compile_and_load_ex!(tmp, "enum_with_effects.ex", ex_src)

    {:ok, spec} =
      Spec.parse_string("""
      %{
        servers: [
          store: %{module: Muro.BeamFixtures.EnumWithEffects, init: :store},
          worker: %{module: Muro.BeamFixtures.EnumWithEffects, init: :store}
        ],
        clients: [
          c1: [
            {:call, :worker, {:fetch_and_shift, 10}, expect: [11, 12, 13]},
            {:call, :worker, {:tag_all, [1, 2]}, expect: [{_, 1}, {_, 2}]}
          ]
        ],
        ensures: fn st ->
          st.store.log == [36] and
            length(st.worker.log) == 2 and
            is_pid(elem(hd(st.worker.log), 0))
        end
      }
      """)

    assert {:ok, report} = Beam.check_spec([beam], spec)
    assert report.states > 0
  end

  # -- Refusal tests (Erlang and Elixir) -------------------------------------

  test "refuses non-pure calls, effectful callbacks, dynamic/escaping funs, and wrong arity", %{
    tmp: tmp
  } do
    erl_refusals = [
      {"refuse_lists_foreach",
       """
       -module(refuse_lists_foreach).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       noop(X) -> X.
       handle_call({run, Xs}, _From, S) -> {reply, lists:foreach(fun noop/1, Xs), S}.
       """, ["remote call lists:foreach/2 is not supported", "refuse_lists_foreach.erl:6"]},
      {"refuse_lists_dynamic_fun",
       """
       -module(refuse_lists_dynamic_fun).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       handle_call({run, F, Xs}, _From, S) -> {reply, lists:foldl(F, 0, Xs), S}.
       """,
       [
         "function argument to lists:foldl/3 must be a statically known pure function",
         "refuse_lists_dynamic_fun.erl:5"
       ]},
      {"refuse_lists_wrong_arity",
       """
       -module(refuse_lists_wrong_arity).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       inc(X) -> X + 1.
       handle_call({run, Xs}, _From, S) -> {reply, lists:foldl(fun inc/1, 0, Xs), S}.
       """,
       [
         "lists:foldl/3 expects a 2-arity function, got inc/1",
         "refuse_lists_wrong_arity.erl:6"
       ]},
      {"refuse_lists_effect_direct",
       """
       -module(refuse_lists_effect_direct).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       notify(X) -> peer ! X, X.
       handle_call({run, Xs}, _From, S) -> {reply, lists:map(fun notify/1, Xs), S}.
       """,
       [
         "effectful callback notify/1 in lists:map/2 is not supported",
         "refuse_lists_effect_direct.erl:6"
       ]},
      {"refuse_lists_effect_transitive",
       """
       -module(refuse_lists_effect_transitive).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       leaf(X) -> gen_server:cast(peer, X), X.
       wrap(X, Acc) -> leaf(X) + Acc.
       handle_call({run, Xs}, _From, S) -> {reply, lists:foldl(fun wrap/2, 0, Xs), S}.
       """,
       [
         "effectful callback wrap/2 in lists:foldl/3 is not supported",
         "refuse_lists_effect_transitive.erl:7"
       ]},
      {"refuse_lists_effect_anon",
       """
       -module(refuse_lists_effect_anon).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       handle_call({run, Xs}, _From, S) ->
           {reply, lists:map(fun(X) -> peer ! X, X end, Xs), S}.
       """,
       [
         "effectful callback in lists:map/2 is not supported",
         "refuse_lists_effect_anon.erl:6"
       ]},
      {"refuse_lists_remote_impure",
       """
       -module(refuse_lists_remote_impure).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       handle_call({run, Xs}, _From, S) -> {reply, lists:map(fun ets:info/1, Xs), S}.
       """,
       [
         "remote function ets:info/1 in lists:map/2 is not supported",
         "refuse_lists_remote_impure.erl:5"
       ]},
      {"refuse_lists_escape_fun",
       """
       -module(refuse_lists_escape_fun).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       inc(X) -> X + 1.
       handle_call(get, _From, S) ->
           F = fun inc/1,
           {reply, F, S}.
       """, ["anonymous function (fun) is not supported", "refuse_lists_escape_fun.erl:"]},
      {"refuse_lists_tuple_fun",
       """
       -module(refuse_lists_tuple_fun).
       -behaviour(gen_server).
       -export([init/1, handle_call/3]).
       init(S) -> {ok, S}.
       inc(X) -> X + 1.
       handle_call(get, _From, S) ->
           {reply, {fun inc/1}, S}.
       """, ["anonymous function (fun) is not supported", "refuse_lists_tuple_fun.erl:"]}
    ]

    for {name, src, needles} <- erl_refusals do
      {_m, beam} = compile_and_load_erl!(tmp, String.to_atom(name), src, load?: false)
      assert {:error, msg} = Beam.lower_file(beam), "expected refusal for #{name}"

      for needle <- needles do
        assert msg =~ needle, "expected #{inspect(needle)} in #{msg}"
      end
    end

    ex_refusals = [
      {"refuse_enum_each.ex",
       """
       defmodule Muro.BeamFixtures.RefuseEnumEach do
         use GenServer
         @impl true
         def init(s), do: {:ok, s}
         defp id(x), do: x
         @impl true
         def handle_call({:run, xs}, _from, s), do: {:reply, Enum.each(xs, &id/1), s}
       end
       """, ["remote call Enum:each/2 is not supported", "refuse_enum_each.ex:7"]},
      {"refuse_enum_dynamic.ex",
       """
       defmodule Muro.BeamFixtures.RefuseEnumDynamic do
         use GenServer
         @impl true
         def init(s), do: {:ok, s}
         @impl true
         def handle_call({:run, xs, f}, _from, s), do: {:reply, Enum.map(xs, f), s}
       end
       """,
       [
         "function argument to Enum:map/2 must be a statically known pure function",
         "refuse_enum_dynamic.ex:6"
       ]},
      {"refuse_enum_branch_fun.ex",
       """
       defmodule Muro.BeamFixtures.RefuseEnumBranchFun do
         use GenServer
         @impl true
         def init(s), do: {:ok, s}
         defp inc(x), do: x + 1
         defp dec(x), do: x - 1
         @impl true
         def handle_call({:run, xs, flag}, _from, s) do
           f = if flag, do: &inc/1, else: &dec/1
           {:reply, Enum.map(xs, f), s}
         end
       end
       """, ["anonymous function (fun) is not supported", "refuse_enum_branch_fun.ex:"]},
      {"refuse_enum_effect_call.ex",
       """
       defmodule Muro.BeamFixtures.RefuseEnumEffectCall do
         use GenServer
         @impl true
         def init(s), do: {:ok, s}
         defp ask(x), do: GenServer.call(:peer, x)
         @impl true
         def handle_call({:run, xs}, _from, s), do: {:reply, Enum.map(xs, &ask/1), s}
       end
       """,
       [
         "effectful callback ask/1 in Enum:map/2 is not supported",
         "refuse_enum_effect_call.ex:7"
       ]},
      {"refuse_enum_effect_monitor.ex",
       """
       defmodule Muro.BeamFixtures.RefuseEnumEffectMonitor do
         use GenServer
         @impl true
         def init(s), do: {:ok, s}
         @impl true
         def handle_call({:run, xs}, _from, s) do
           {:reply, Enum.filter(xs, fn x -> Process.monitor(x); true end), s}
         end
       end
       """,
       [
         "effectful callback in Enum:filter/2 is not supported",
         "refuse_enum_effect_monitor.ex:7"
       ]},
      {"refuse_enum_io_cap.ex",
       """
       defmodule Muro.BeamFixtures.RefuseEnumIoCap do
         use GenServer
         @impl true
         def init(s), do: {:ok, s}
         @impl true
         def handle_call({:run, xs}, _from, s), do: {:reply, Enum.map(xs, &IO.inspect/1), s}
       end
       """,
       [
         "remote function IO:inspect/1 in Enum:map/2 is not supported",
         "refuse_enum_io_cap.ex:6"
       ]},
      {"refuse_enum_wrong_arity.ex",
       """
       defmodule Muro.BeamFixtures.RefuseEnumWrongArity do
         use GenServer
         @impl true
         def init(s), do: {:ok, s}
         defp add(x, y), do: x + y
         @impl true
         def handle_call({:run, xs}, _from, s), do: {:reply, Enum.map(xs, &add/2), s}
       end
       """,
       [
         "Enum:map/2 expects a 1-arity function, got add/2",
         "refuse_enum_wrong_arity.ex:7"
       ]},
      {"refuse_enum_unexported_mod_cap.ex",
       """
       defmodule Muro.BeamFixtures.RefuseEnumUnexportedModCap do
         use GenServer
         @impl true
         def init(s), do: {:ok, s}
         defp secret(x), do: x + 1
         @impl true
         def handle_call({:run, xs}, _from, s) do
           _ = secret(1)
           {:reply, Enum.map(xs, &__MODULE__.secret/1), s}
         end
       end
       """,
       [
         "unexported or undefined remote function",
         "refuse_enum_unexported_mod_cap.ex:9"
       ]},
      {"refuse_enum_nonstruct_rec.ex",
       """
       defmodule Muro.BeamFixtures.RefuseEnumNonstructRec do
         use GenServer
         @impl true
         def init(s), do: {:ok, s}
         defp spin(0), do: 0
         defp spin(n), do: spin(n - 1)
         @impl true
         def handle_call({:run, xs}, _from, s), do: {:reply, Enum.map(xs, &spin/1), s}
       end
       """, ["lowered Muro book failed type-check", "refuse_enum_nonstruct_rec.ex:"]}
    ]

    for {filename, src, needles} <- ex_refusals do
      {_m, beam} = compile_and_load_ex!(tmp, filename, src, load?: false)
      assert {:error, msg} = Beam.lower_file(beam), "expected refusal for #{filename}"

      for needle <- needles do
        assert msg =~ needle, "expected #{inspect(needle)} in #{msg}"
      end
    end

    # Synthetic Core Erlang: closure capturing a variable that is shadowed
    # between closure creation and the Enum.map call is refused (never
    # silently captures the shadowed inner binding).
    v_xs = :cerl.c_var(:xs)
    v_from = :cerl.c_var(:from)
    v_s = :cerl.c_var(:s)
    v_k = :cerl.c_var(:k)
    v_f = :cerl.c_var(:f)
    v_x = :cerl.c_var(:x)

    shadowed_body =
      :cerl.c_let(
        [v_k],
        :cerl.c_int(10),
        :cerl.c_let(
          [v_f],
          :cerl.c_fun([v_x], :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:+), [v_x, v_k])),
          :cerl.c_let(
            [v_k],
            :cerl.c_int(20),
            :cerl.c_tuple([
              :cerl.c_atom(:reply),
              :cerl.c_call(:cerl.c_atom(Enum), :cerl.c_atom(:map), [v_xs, v_f]),
              v_s
            ])
          )
        )
      )

    shadow_mod =
      :cerl.c_module(
        :cerl.c_atom(:shadow_closure_mod),
        [:cerl.c_fname(:init, 1), :cerl.c_fname(:handle_call, 3)],
        [],
        [
          {:cerl.c_fname(:init, 1),
           :cerl.ann_c_fun(
             [{:function, {:init, 1}}, 3, {:file, ~c"shadow_closure.erl"}],
             [v_s],
             :cerl.c_tuple([:cerl.c_atom(:ok), v_s])
           )},
          {:cerl.c_fname(:handle_call, 3),
           :cerl.ann_c_fun(
             [{:function, {:handle_call, 3}}, 5, {:file, ~c"shadow_closure.erl"}],
             [v_xs, v_from, v_s],
             shadowed_body
           )}
        ]
      )

    assert {:error, shadow_msg} = Reader.read_core(:shadow_closure_mod, shadow_mod)
    assert shadow_msg =~ "captures shadowed variable k"

    # Synthetic Core Erlang: unused `let <f> = fun (x) -> x + 1 end in {reply, ok, s}`
    # is still refused (never silently dropped).
    unused_fun_body =
      :cerl.c_let(
        [v_f],
        :cerl.c_fun(
          [v_x],
          :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:+), [v_x, :cerl.c_int(1)])
        ),
        :cerl.c_tuple([:cerl.c_atom(:reply), :cerl.c_atom(:ok), v_s])
      )

    unused_mod =
      :cerl.c_module(
        :cerl.c_atom(:unused_fun_mod),
        [:cerl.c_fname(:init, 1), :cerl.c_fname(:handle_call, 3)],
        [],
        [
          {:cerl.c_fname(:init, 1),
           :cerl.ann_c_fun(
             [{:function, {:init, 1}}, 3, {:file, ~c"unused_fun.erl"}],
             [v_s],
             :cerl.c_tuple([:cerl.c_atom(:ok), v_s])
           )},
          {:cerl.c_fname(:handle_call, 3),
           :cerl.ann_c_fun(
             [{:function, {:handle_call, 3}}, 5, {:file, ~c"unused_fun.erl"}],
             [v_xs, v_from, v_s],
             unused_fun_body
           )}
        ]
      )

    assert {:error, unused_msg} = Reader.read_core(:unused_fun_mod, unused_mod)
    assert unused_msg =~ "anonymous function (fun) is not supported"
  end

  # -- Helpers ---------------------------------------------------------------

  defp compile_and_load_erl!(tmp, mod, src, opts \\ []) do
    load? = Keyword.get(opts, :load?, true)
    erl_path = Path.join(tmp, "#{mod}.erl")
    File.write!(erl_path, src)

    {:ok, ^mod} =
      :compile.file(String.to_charlist(erl_path), [
        :debug_info,
        {:outdir, String.to_charlist(tmp)},
        :return_errors
      ])

    beam = Path.join(tmp, "#{mod}.beam")

    if load? do
      {:module, ^mod} = :code.load_binary(mod, String.to_charlist(beam), File.read!(beam))

      on_exit(fn ->
        :code.purge(mod)
        :code.delete(mod)
      end)
    end

    {mod, beam}
  end

  defp compile_and_load_ex!(tmp, filename, src, opts \\ []) do
    load? = Keyword.get(opts, :load?, true)
    ex_path = Path.join(tmp, filename)
    File.write!(ex_path, src)

    prev = Code.get_compiler_option(:debug_info)
    Code.put_compiler_option(:debug_info, true)

    {:ok, [mod], _diag} =
      try do
        ExUnit.CaptureIO.capture_io(:stderr, fn ->
          send(
            self(),
            {:compiled_ex,
             Kernel.ParallelCompiler.compile_to_path([ex_path], tmp, return_diagnostics: true)}
          )
        end)

        assert_received {:compiled_ex, res}
        res
      after
        Code.put_compiler_option(:debug_info, prev)
      end

    beam = Path.join(tmp, "#{mod}.beam")

    if load? do
      on_exit(fn ->
        :code.purge(mod)
        :code.delete(mod)
      end)
    else
      :code.purge(mod)
      :code.delete(mod)
    end

    {mod, beam}
  end

  defp agree_beam(mod, {:call, msg, state}) do
    try do
      apply(mod, :handle_call, [msg, {self(), make_ref()}, state])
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
      :error, {:bad_filter, _} -> {:beam_error, "bad_filter"}
      :error, {:bad_generator, _} -> {:beam_error, "bad_generator"}
      :error, {:badstruct, _, _} -> {:beam_error, "badstruct"}
      :error, :cond_clause -> {:beam_error, "cond_clause"}
      :error, {:badbool, _, _} -> {:beam_error, "badbool"}
      :error, %Enum.EmptyError{} -> {:beam_error, "empty_error"}
      :error, %Protocol.UndefinedError{} -> {:beam_error, "protocol_not_implemented"}
    end
  end
end
