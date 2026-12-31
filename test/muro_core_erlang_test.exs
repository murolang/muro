defmodule Muro.CoreErlangTest do
  use ExUnit.Case, async: true

  # The books include mutual evaluator and monotonicity proofs. Under a
  # parallel suite they can exceed the default 60s case timeout.
  @moduletag timeout: 600_000

  test "core-erlang/kernel.muro checks standalone with no axioms, no holes, and no runtime.muro import" do
    assert Muro.check_file("core-erlang/kernel.muro") == :ok
    assert Muro.Check.axiom_lines() == []

    assert {:ok, direct} = Muro.Load.direct_imports("core-erlang/kernel.muro")
    assert direct == ["std:ord.muro", "std:word.muro"]

    assert {:ok, book} = Muro.Load.file("core-erlang/kernel.muro")
    refute Enum.any?(book, &(Map.get(&1, :kind) == :axiom))

    names = Enum.map(book, & &1.name)
    refute "BVal" in names
    refute "BStep" in names

    for required <- ~w(
          CInt CIntOpt ci_of_nat ci_neg ci_opp ci_abs ci_cmp ci_eq
          ci_add ci_sub ci_mul ci_div ci_rem
          ci_opp_invol ci_cmp_refl ci_eq_refl ci_eq_sound ci_add_comm
          ci_add_pos_hom ci_mul_pos_hom ci_div_pos_hom ci_rem_pos_hom
          ci_cmp_pos_hom ci_sub_pos_ge_hom ci_div_zero ci_rem_zero
          CVal CEnv COut COuts CMatch CGuard CBifRes ExtBif no_ext_bif
          CPat CPats CPatKVs CMapOp CExpr CExprs CMapExprs
          CClause CClauses CFun CFuns CMod
          guard_of catch_guard pmatch pmatch_pats pmatch_kvs
          ceval ceval_exprs ceval_map_entries try_clauses ceval_call
          NotFuel NotOutsFuel NotMatchFuel OutMono
          mono_implies_val mono_implies_err mono_implies_agree mono_implies_fuel_down
          ceval_mono ceval_exprs_mono try_clauses_mono pmatch_mono pmatch_pats_mono
          ceval_mono_val ceval_mono_err ceval_fuel_down
          ceval_agree ceval_agree_val ceval_no_spurious_err
          ceval_call_mono ceval_call_agree
          k_bigint_add_ok k_bigint_neg_div_ok k_neg_rem_ok
          k_even_4_ok k_odd_4_ok k_guard_false_ok k_env_second_ok k_env_unbound_ok
        ) do
      assert required in names, "missing expected kernel declaration #{required}"
    end
  end

  test "core-erlang/book.muro checks layered semantics and lower_agrees with no axioms" do
    assert Muro.check_file("core-erlang/book.muro") == :ok
    assert Muro.Check.axiom_lines() == []

    assert {:ok, book} = Muro.Load.file("core-erlang/book.muro")
    refute Enum.any?(book, &(Map.get(&1, :kind) == :axiom))
    names = Enum.map(book, & &1.name)

    for required <- ~w(
          Env env_get
          UOp BOp TOp SExpr LTerm seval slower sinterp bind_cong lower_agrees
          CTerm Mod PAns Msg Mail GStep
          guard_of catch_guard ceval pmatch try_clauses gs_init gs_step gs_cont
          beam_ext_bif sem_eval sem_call
          sem_eval_mono sem_eval_mono_val sem_eval_mono_err sem_eval_fuel_down sem_eval_agree
          gs_init_mono gs_step_mono
          ex_try_fuel_ok ex_rec_is2_ok ex_rec_is3_ok ex_rec_read_ok ex_rec_bad_ok
          ex_bigint_guard_ok ex_elixir_map_big_ok
          frag_pid_ok frag_ref_ok frag_pid_not_tuple_ok ex_pid_case_ok ex_ref_case_ok
          frag_lists_rev_ok frag_lists_mem_ok frag_enum_sum_ok frag_enum_sum_overflow_ok
          frag_enum_in_ok frag_enum_at3_neg_ok frag_enum_at3_default_ok
          frag_lists_rev_imp2_ok frag_enum_concat_map_imp_ok
          frag_enum_count_struct_ok frag_enum_count_non_atom_struct_ok
          ex_lists_rev_improper_ok ex_enum_sum_ok ex_badstruct_ok
        ) do
      assert required in names, "missing expected declaration #{required}"
    end
  end

  test "emitted sequential Core Erlang kernel agrees differentially with live OTP :from_core execution" do
    mod_name = Muro.CoreErlangTest.EmittedKernel
    assert {:ok, elixir_src} = Muro.emit_file("core-erlang/kernel.muro", mod_name)
    [{^mod_name, _}] = Code.compile_string(elixir_src)

    core_mod = :muro_core_kernel_live_fixture

    core_src = ~S"""
    module 'muro_core_kernel_live_fixture' ['add'/2,
                                            'sub'/2,
                                            'mul'/2,
                                            'tdiv'/2,
                                            'trem'/2,
                                            'guard_div'/2,
                                            'alias_pair'/1,
                                            'map_ops'/2,
                                            'is_even'/1,
                                            'is_odd'/1]
      attributes []
    'add'/2 =
      fun (_A, _B) ->
        call 'erlang':'+' (_A, _B)
    'sub'/2 =
      fun (_A, _B) ->
        call 'erlang':'-' (_A, _B)
    'mul'/2 =
      fun (_A, _B) ->
        call 'erlang':'*' (_A, _B)
    'tdiv'/2 =
      fun (_A, _B) ->
        call 'erlang':'div' (_A, _B)
    'trem'/2 =
      fun (_A, _B) ->
        call 'erlang':'rem' (_A, _B)
    'guard_div'/2 =
      fun (_A, _B) ->
        case <_A, _B> of
          <X, Y> when try
                        let <_Q> = call 'erlang':'div' (X, Y) in
                        call 'erlang':'>' (_Q, 0)
                      of <_Try> -> _Try
                      catch <_T, _R> -> 'false' ->
            call 'erlang':'div' (X, Y)
          <_X2, _Y2> when 'true' ->
            'fallback'
        end
    'alias_pair'/1 =
      fun (_P) ->
        case _P of
          <Whole = {A, B}> when 'true' ->
            {Whole, call 'erlang':'+' (A, B)}
          <_Other> when 'true' ->
            primop 'match_fail' ({'badmatch', _Other})
        end
    'map_ops'/2 =
      fun (_K, _V) ->
        let <_M0> = ~{'a'=>1, 'b'=>2}~ in
        let <_M1> = ~{_K=>_V | _M0}~ in
        let <_M2> = ~{'a':=call 'erlang':'+' (_V, 10) | _M1}~ in
        case _M2 of
          <~{'a':=AVal, 'b':=BVal}~> when 'true' ->
            {AVal, BVal, call 'erlang':'map_get' (_K, _M2)}
          <_Other> when 'true' ->
            'no_match'
        end
    'is_even'/1 =
      fun (_N) ->
        case _N of
          <0> when 'true' -> 'true'
          <K> when call 'erlang':'>' (K, 0) ->
            let <_K1> = call 'erlang':'-' (K, 1) in
            apply 'is_odd'/1 (_K1)
          <_Other> when 'true' ->
            call 'erlang':'error' ('function_clause')
        end
    'is_odd'/1 =
      fun (_N) ->
        case _N of
          <0> when 'true' -> 'false'
          <K> when call 'erlang':'>' (K, 0) ->
            let <_K1> = call 'erlang':'-' (K, 1) in
            apply 'is_even'/1 (_K1)
          <_Other> when 'true' ->
            call 'erlang':'error' ('function_clause')
        end
    end
    """

    {:ok, tokens, _} = :core_scan.string(String.to_charlist(core_src))
    {:ok, cerl_mod} = :core_parse.parse(tokens)
    {:ok, ^core_mod, beam_bin} = :compile.forms(cerl_mod, [:from_core, :binary, :return_errors])
    {:module, ^core_mod} = :code.load_binary(core_mod, ~c"nofile", beam_bin)

    on_exit(fn ->
      :code.purge(core_mod)
      :code.delete(core_mod)
    end)

    kmod = build_kernel_fixture_mod(mod_name)
    ext = apply(mod_name, :no_ext_bif, [])

    two200 = Bitwise.bsl(1, 200)
    min_i64 = -9_223_372_036_854_775_808
    max_i64 = 9_223_372_036_854_775_807

    int_pairs = [
      {0, 0},
      {7, 3},
      {-7, 3},
      {7, -3},
      {-7, -3},
      {max_i64, 1},
      {min_i64, -1},
      {two200 + 12345, -(two200 * 3) + 99},
      {-(two200 * 7), two200 + 17},
      {42, 0}
    ]

    for {a, b} <- int_pairs,
        {fname, arity} <- [
          {"add", 2},
          {"sub", 2},
          {"mul", 2},
          {"tdiv", 2},
          {"trem", 2},
          {"guard_div", 2}
        ] do
      beam_out = run_beam(core_mod, String.to_atom(fname), [a, b])

      kern_out =
        decode_out(
          apply(mod_name, :ceval_call, [64, ext, kmod, fname, arity, encode_list([a, b])])
        )

      assert kern_out == beam_out,
             "mismatch on #{fname}(#{a}, #{b}): kernel=#{inspect(kern_out)} beam=#{inspect(beam_out)}"
    end

    assert decode_out(
             apply(mod_name, :ceval_call, [
               64,
               ext,
               kmod,
               "alias_pair",
               1,
               encode_list([{two200, -5}])
             ])
           ) ==
             run_beam(core_mod, :alias_pair, [{two200, -5}])

    assert decode_out(
             apply(mod_name, :ceval_call, [
               64,
               ext,
               kmod,
               "alias_pair",
               1,
               encode_list([:not_pair])
             ])
           ) ==
             run_beam(core_mod, :alias_pair, [:not_pair])

    assert decode_out(
             apply(mod_name, :ceval_call, [
               64,
               ext,
               kmod,
               "map_ops",
               2,
               encode_list([:extra, two200])
             ])
           ) ==
             run_beam(core_mod, :map_ops, [:extra, two200])

    for n <- [0, 1, 5, 6, -1] do
      for fname <- ["is_even", "is_odd"] do
        beam_out = run_beam(core_mod, String.to_atom(fname), [n])

        kern_out =
          decode_out(apply(mod_name, :ceval_call, [128, ext, kmod, fname, 1, encode_list([n])]))

        assert kern_out == beam_out

        # Empirical check of fuel monotonicity across 0..40 alongside the formal proof.
        outcomes =
          for fuel <- 0..40 do
            apply(mod_name, :ceval_call, [fuel, ext, kmod, fname, 1, encode_list([n])])
          end

        finished = Enum.reject(outcomes, &(&1 == :co_fuel))
        assert Enum.uniq(finished) == [List.last(outcomes)]
      end
    end
  end

  defp run_beam(mod, fun, args) do
    {:val, apply(mod, fun, args)}
  rescue
    e in ArithmeticError ->
      _ = e
      {:err, "badarith"}

    e in FunctionClauseError ->
      _ = e
      {:err, "function_clause"}

    e in MatchError ->
      _ = e
      {:err, "badmatch"}

    e in CaseClauseError ->
      _ = e
      {:err, "case_clause"}
  catch
    :error, :badmatch -> {:err, "badmatch"}
    :error, {:badmatch, _} -> {:err, "badmatch"}
    :error, :function_clause -> {:err, "function_clause"}
    :error, {:case_clause, _} -> {:err, "case_clause"}
    :error, :badarith -> {:err, "badarith"}
  end

  defp encode_int(n) when is_integer(n) and n >= 0, do: {:ci_pos, n}
  defp encode_int(n) when is_integer(n) and n < 0, do: {:ci_neg1, -n - 1}

  defp encode_val(n) when is_integer(n), do: {:cv_int, encode_int(n)}
  defp encode_val(a) when is_atom(a), do: {:cv_atom, Atom.to_string(a)}
  defp encode_val([]), do: :cv_nil
  defp encode_val([h | t]), do: {:cv_cons, encode_val(h), encode_val(t)}

  defp encode_val(tup) when is_tuple(tup) do
    {:cv_tuple, tup |> Tuple.to_list() |> encode_list()}
  end

  defp encode_list([]), do: :cv_nil
  defp encode_list([h | t]), do: {:cv_cons, encode_val(h), encode_list(t)}

  defp decode_int({:ci_pos, n}), do: n
  defp decode_int({:ci_neg1, m}), do: -(m + 1)

  defp decode_val({:cv_int, ci}), do: decode_int(ci)
  defp decode_val({:cv_atom, s}), do: String.to_atom(s)
  defp decode_val(:cv_nil), do: []
  defp decode_val({:cv_cons, h, t}), do: [decode_val(h) | decode_val(t)]
  defp decode_val({:cv_tuple, xs}), do: xs |> decode_spine() |> List.to_tuple()

  defp decode_spine(:cv_nil), do: []
  defp decode_spine({:cv_cons, h, t}), do: [decode_val(h) | decode_spine(t)]

  defp decode_out({:co_val, v}), do: {:val, decode_val(v)}
  defp decode_out({:co_err, r}), do: {:err, r}
  defp decode_out(:co_fuel), do: :fuel

  defp build_kernel_fixture_mod(_mod_name) do
    ces = fn list ->
      List.foldr(list, :ces_nil, fn e, acc -> {:ces_cons, e, acc} end)
    end

    cps = fn list ->
      List.foldr(list, :cps_nil, fn p, acc -> {:cps_cons, p, acc} end)
    end

    ccs = fn clauses, tail ->
      List.foldr(clauses, tail, fn cl, acc -> {:ccs_cons, cl, acc} end)
    end

    call = fn m, f, args -> {:ce_call, m, f, ces.(args)} end
    atom = fn s -> {:ce_atom, s} end
    int = fn n -> {:ce_int, encode_int(n)} end
    var = fn i -> {:ce_var, i} end

    # De Bruijn indices: for 2-arg fun (_A, _B), _A is bound first (index 1), _B second (index 0).
    bin_fun = fn name, op ->
      {:c_fun, name, 2, call.("erlang", op, [var.(1), var.(0)])}
    end

    guard_div_fun =
      {:c_fun, "guard_div", 2,
       {:ce_mcase, ces.([var.(1), var.(0)]),
        ccs.(
          [
            {:c_clause, cps.([:cp_var, :cp_var]),
             {:ce_try_guard,
              {:ce_let, call.("erlang", "div", [var.(1), var.(0)]),
               call.("erlang", ">", [var.(0), int.(0)])}},
             call.("erlang", "div", [var.(1), var.(0)])},
            {:c_clause, cps.([:cp_wild, :cp_wild]), atom.("true"), atom.("fallback")}
          ],
          :ccs_nil
        )}}

    # In <Whole = {A, B}>: Whole is bound first (index 2), then A (index 1), then B (index 0).
    alias_pair_fun =
      {:c_fun, "alias_pair", 1,
       {:ce_case, var.(0),
        ccs.(
          [
            {:c_clause, cps.([{:cp_alias, {:cp_tuple, cps.([:cp_var, :cp_var])}}]), atom.("true"),
             {:ce_tuple, ces.([var.(2), call.("erlang", "+", [var.(1), var.(0)])])}},
            {:c_clause, cps.([:cp_wild]), atom.("true"), {:ce_fail, "badmatch"}}
          ],
          :ccs_nil
        )}}

    # fun (_K, _V): _K at index 1, _V at index 0.
    # let _M0 (shifts _K->2, _V->1, _M0->0)
    # let _M1 (shifts _K->3, _V->2, _M0->1, _M1->0)
    # let _M2 (shifts _K->4, _V->3, _M0->2, _M1->1, _M2->0)
    # case _M2 of <~{'a':=AVal, 'b':=BVal}~>: AVal->1, BVal->0, _M2->2, _K->6
    map_ops_fun =
      {:c_fun, "map_ops", 2,
       {:ce_let,
        {:ce_map, :ce_map_empty,
         {:cmes_cons, :cm_assoc, atom.("a"), int.(1),
          {:cmes_cons, :cm_assoc, atom.("b"), int.(2), :cmes_nil}}},
        {:ce_let, {:ce_map, var.(0), {:cmes_cons, :cm_assoc, var.(2), var.(1), :cmes_nil}},
         {:ce_let,
          {:ce_map, var.(0),
           {:cmes_cons, :cm_exact, atom.("a"), call.("erlang", "+", [var.(2), int.(10)]),
            :cmes_nil}},
          {:ce_case, var.(0),
           ccs.(
             [
               {:c_clause,
                cps.([
                  {:cp_map,
                   {:cpkv_cons, {:cv_atom, "a"}, :cp_var,
                    {:cpkv_cons, {:cv_atom, "b"}, :cp_var, :cpkv_nil}}}
                ]), atom.("true"),
                {:ce_tuple,
                 ces.([var.(1), var.(0), call.("erlang", "map_get", [var.(6), var.(2)])])}},
               {:c_clause, cps.([:cp_wild]), atom.("true"), atom.("no_match")}
             ],
             :ccs_nil
           )}}}}}

    parity_fun = fn name, zero_ans, peer ->
      {:c_fun, name, 1,
       {:ce_case, var.(0),
        ccs.(
          [
            {:c_clause, cps.([{:cp_int, encode_int(0)}]), atom.("true"), atom.(zero_ans)},
            {:c_clause, cps.([:cp_var]), call.("erlang", ">", [var.(0), int.(0)]),
             {:ce_let, call.("erlang", "-", [var.(0), int.(1)]),
              {:ce_apply, peer, 1, ces.([var.(0)])}}}
          ],
          {:ccs_fail, "function_clause"}
        )}}
    end

    funs =
      List.foldr(
        [
          bin_fun.("add", "+"),
          bin_fun.("sub", "-"),
          bin_fun.("mul", "*"),
          bin_fun.("tdiv", "div"),
          bin_fun.("trem", "rem"),
          guard_div_fun,
          alias_pair_fun,
          map_ops_fun,
          parity_fun.("is_even", "true", "is_odd"),
          parity_fun.("is_odd", "false", "is_even")
        ],
        :cfs_nil,
        fn fn_def, acc -> {:cfs_cons, fn_def, acc} end
      )

    {:c_mod, "muro_core_kernel_live_fixture", funs}
  end
end
