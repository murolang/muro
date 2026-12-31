defmodule Muro.BeamCompilerShapesTest do
  use ExUnit.Case, async: false

  alias Muro.Beam.{Explorer, Lower, Reader, Spec}

  @moduletag timeout: 180_000

  @recorded_versions [
    {"elixir_1_18_otp_28", "Elixir 1.18.4 / OTP 28.1"},
    {"elixir_1_20_otp_28", "Elixir 1.20.4 / OTP 28.1"},
    {"elixir_1_20_otp_29", "Elixir 1.20.4 / OTP 29.1"}
  ]

  setup_all do
    tmp =
      Path.join(System.tmp_dir!(), "muro_beam_shapes_#{System.unique_integer([:positive])}")

    File.mkdir_p!(tmp)

    erlc = System.find_executable("erlc") || raise "erlc not found on PATH"

    {out, 0} =
      System.cmd(erlc, ["+debug_info", "-o", tmp, "test/fixtures/beam/compat_erl.erl"],
        stderr_to_stdout: true
      )

    assert out == "" or not String.contains?(out, "error"), "erlc failed:\n#{out}"

    prev_debug_info = Code.get_compiler_option(:debug_info)
    Code.put_compiler_option(:debug_info, true)

    {:ok, [ex_mod], _diag} =
      try do
        Kernel.ParallelCompiler.compile_to_path(["test/fixtures/beam/compat_ex.ex"], tmp,
          return_diagnostics: true
        )
      after
        Code.put_compiler_option(:debug_info, prev_debug_info)
      end

    erl_beam = Path.join(tmp, "compat_erl.beam")

    {:module, :compat_erl} =
      :code.load_binary(:compat_erl, String.to_charlist(erl_beam), File.read!(erl_beam))

    on_exit(fn ->
      :code.purge(:compat_erl)
      :code.delete(:compat_erl)
      :code.purge(ex_mod)
      :code.delete(ex_mod)
      File.rm_rf!(tmp)
    end)

    {:ok, tmp: tmp, ex_mod: ex_mod, ex_beam: Path.join(tmp, "#{ex_mod}.beam"), erl_beam: erl_beam}
  end

  # -- Multi-version Elixir and OTP compatibility tests -----------------------

  test "same Elixir and Erlang modules lower to identical results across recorded and live compiler versions",
       %{ex_mod: ex_mod, ex_beam: ex_beam, erl_beam: erl_beam} do
    # Verify recorded Elixir 1.18 and 1.20 Core Erlang genuinely contain
    # distinct version-specific shapes and no local machine paths.
    ex_1_18_core = read_recorded_core("elixir_1_18_otp_28", "compat_ex.core.etf")
    ex_1_20_core = read_recorded_core("elixir_1_20_otp_29", "compat_ex.core.etf")
    ex_1_18_text = IO.iodata_to_binary(:core_pp.format(ex_1_18_core))
    ex_1_20_text = IO.iodata_to_binary(:core_pp.format(ex_1_20_core))

    assert ex_1_18_text =~ "'badkey'"
    assert ex_1_18_text =~ "'badstruct'"
    assert ex_1_18_text =~ "'member?'"
    refute ex_1_18_text =~ "'__in__'"

    refute ex_1_20_text =~ "'badkey'"
    refute ex_1_20_text =~ "'badstruct'"
    assert ex_1_20_text =~ "'__in__'"

    for {dir, _label} <- @recorded_versions,
        file <- ["compat_ex.core.etf", "compat_erl.core.etf"] do
      text = IO.iodata_to_binary(:core_pp.format(read_recorded_core(dir, file)))
      refute text =~ "/Users/"
      refute text =~ "/home/"
    end

    {:ok, ex_spec} =
      Spec.parse_string("""
      %{
        module: Muro.BeamFixtures.CompatEx,
        init: 10,
        clients: [
          c1: [
            {:call, :read_field, expect: 10},
            {:call, {:set_stock, 20}, expect: :ok},
            {:call, :read_field, expect: 20},
            {:call, {:map_upd, %{a: 1, b: 2}, 9}, expect: %{a: 9, b: 2}},
            {:call, {:bool_ops, true, false}, expect: {false, true, :not_both, false}},
            {:call, {:bool_ops, false, true}, expect: {false, true, :not_both, true}},
            {:call, {:cond_bool, 1}, expect: :one},
            {:call, {:cond_bool, 2}, expect: :two},
            {:call, {:cond_truthy, :yes}, expect: :truthy},
            {:call, {:guard_check, 5, 0}, expect: :yes},
            {:call, {:guard_check, 0, 2}, expect: :yes},
            {:call, {:guard_check, 0, 0}, expect: :no},
            {:call, {:in_items, 2}, expect: true},
            {:call, {:in_items, 9}, expect: false},
            {:call, :enum_summary, expect: {[2, 4, 6], [1, 2, 3], 12, 26}},
            {:call, {:enum_closure, 10}, expect: [11, 12, 13]},
            {:cast, {:push, 4}},
            {:call, {:in_items, 4}, expect: true}
          ]
        ],
        ensures: fn s -> s.stock == 20 and s.items == [4, 1, 2, 3] end
      }
      """)

    {:ok, live_ex_ir} = Reader.read_file(ex_beam)
    {:ok, live_ex_lowered} = Lower.lower(live_ex_ir)
    assert {:ok, live_ex_report} = Explorer.check(live_ex_lowered, ex_spec)

    for {key, res} <- live_ex_report.evaluated do
      assert res.value == agree_beam(ex_mod, key), "live Elixir disagreement on #{inspect(key)}"
    end

    # Error paths on live Elixir module
    for {msg, expected_err} <- [
          {{:cond_bool, 99}, "cond_clause"},
          {{:cond_truthy, false}, "cond_clause"},
          {{:bool_ops, 1, true}, "badbool"},
          {{:map_upd, :not_a_map, 1}, "badmap"},
          {{:map_upd, %{}, 1}, "badkey"}
        ] do
      st = %{__struct__: ex_mod, stock: 1, items: []}

      assert {:ok, %{value: {:beam_error, ^expected_err}}} =
               Lower.eval_call(live_ex_lowered, msg, st)

      assert agree_beam(ex_mod, {:call, msg, st}) ==
               {:beam_error, expected_err}
    end

    for {dir, label} <- @recorded_versions do
      core = read_recorded_core(dir, "compat_ex.core.etf")

      assert {:ok, ir} = Reader.read_core(Muro.BeamFixtures.CompatEx, core),
             "#{label} read failed"

      assert {:ok, lowered} = Lower.lower(ir), "#{label} lower failed"
      assert {:ok, report} = Explorer.check(lowered, ex_spec), "#{label} explore failed"

      assert report.states == live_ex_report.states, "#{label} state count differed"

      assert report.transitions == live_ex_report.transitions,
             "#{label} transition count differed"

      assert evaluated_values(report) == evaluated_values(live_ex_report),
             "#{label} evaluated values differed from live compiler"

      # Dot access on missing key and non-map agree across all recorded versions
      assert {:ok, %{value: {:beam_error, "badkey"}}} =
               Lower.eval_call(lowered, :read_field, %{})

      assert {:ok, %{value: {:beam_error, "badmap"}}} =
               Lower.eval_call(lowered, :read_field, 42)
    end

    # Erlang compat_erl across live compiler and all recorded versions
    {:ok, erl_spec} =
      Spec.parse_string("""
      %{
        module: :compat_erl,
        init: 10,
        clients: [
          c1: [
            {:call, :read_rec, expect: 10},
            {:call, {:set_rec, 20}, expect: :ok},
            {:call, :read_rec, expect: 20},
            {:call, {:upd_map, %{a: 1, b: 2}, 9}, expect: %{a: 9, b: 2}},
            {:call, {:guard_check, 5, 0}, expect: :yes},
            {:call, {:guard_check, 0, 2}, expect: :yes},
            {:call, {:guard_check, 0, 0}, expect: :no},
            {:call, {:if_op, 15}, expect: :big},
            {:call, {:if_op, 3}, expect: :pos},
            {:call, {:if_op, -1}, expect: :nonpos},
            {:call, {:member, 2}, expect: true},
            {:call, {:member, 9}, expect: false},
            {:call, :lists_summary, expect: {[3, 2, 1], [2, 4, 6], [1, 2, 3], 26}},
            {:cast, {:push, 4}},
            {:call, {:member, 4}, expect: true}
          ]
        ],
        ensures: fn s -> elem(s, 1) == 20 and elem(s, 2) == [4, 1, 2, 3] end
      }
      """)

    {:ok, live_erl_ir} = Reader.read_file(erl_beam)
    {:ok, live_erl_lowered} = Lower.lower(live_erl_ir)
    assert {:ok, live_erl_report} = Explorer.check(live_erl_lowered, erl_spec)

    for {key, res} <- live_erl_report.evaluated do
      assert res.value == agree_beam(:compat_erl, key),
             "live Erlang disagreement on #{inspect(key)}"
    end

    for {dir, label} <- @recorded_versions do
      core = read_recorded_core(dir, "compat_erl.core.etf")
      assert {:ok, ir} = Reader.read_core(:compat_erl, core), "#{label} read failed"
      assert {:ok, lowered} = Lower.lower(ir), "#{label} lower failed"
      assert {:ok, report} = Explorer.check(lowered, erl_spec), "#{label} explore failed"

      assert report.states == live_erl_report.states, "#{label} erl state count differed"

      assert report.transitions == live_erl_report.transitions,
             "#{label} erl transition count differed"

      assert evaluated_values(report) == evaluated_values(live_erl_report),
             "#{label} erl evaluated values differed from live compiler"
    end
  end

  # -- Shape 1: Function clause dispatch case ---------------------------------

  test "Shape 1: function clause dispatch accepts annotation/let variations and preserves user case_clause" do
    v0 = :cerl.c_var(0)
    v1 = :cerl.c_var(1)
    v2 = :cerl.c_var(2)
    a0 = :cerl.c_var(:a0)

    # 1a. Dispatch case WITHOUT {:function, ...} on case, WITH :compiler_generated
    #     on the match_fail primop only, wrapped in an unused pure param-alias let.
    dispatch_case =
      :cerl.c_let(
        [a0],
        v0,
        :cerl.c_case(
          :cerl.c_values([a0, v1, v2]),
          [
            :cerl.ann_c_clause(
              [10, {:file, ~c"s1.erl"}],
              [:cerl.c_atom(:ping), v1, v2],
              :cerl.c_atom(true),
              :cerl.c_tuple([:cerl.c_atom(:reply), :cerl.c_atom(:pong), v2])
            ),
            :cerl.c_clause(
              [v0, v1, v2],
              :cerl.c_let([:cerl.c_var(:g)], :cerl.c_atom(true), :cerl.c_var(:g)),
              :cerl.ann_c_primop([:compiler_generated], :cerl.c_atom(:match_fail), [
                :cerl.c_tuple([:cerl.c_atom(:function_clause), v0, v1, v2])
              ])
            )
          ]
        )
      )

    mod = make_mod(:s1_ok, "s1.erl", init_identity(), dispatch_case)
    assert {:ok, ir} = Reader.read_core(:s1_ok, mod)
    assert length(ir.handle_call.clauses) == 1
    assert hd(ir.handle_call.clauses).line == 10
    assert {:ok, lowered} = Lower.lower(ir)
    assert {:ok, %{value: {:reply, :pong, 1}}} = Lower.eval_call(lowered, :ping, 1)
    assert {:ok, %{value: {:beam_error, "function_clause"}}} = Lower.eval_call(lowered, :other, 1)

    # 1b. User 1-arg init(X) -> case X of 1 -> {ok, 1} end MUST NOT be treated
    #     as function clause dispatch: unmatched X must stay case_clause, not function_clause.
    user_init_case =
      :cerl.c_case(
        v0,
        [
          :cerl.ann_c_clause(
            [4, {:file, ~c"s1_user.erl"}],
            [:cerl.c_int(1)],
            :cerl.c_atom(true),
            :cerl.c_tuple([:cerl.c_atom(:ok), :cerl.c_int(1)])
          ),
          :cerl.ann_c_clause(
            [:compiler_generated, 4, {:file, ~c"s1_user.erl"}],
            [v0],
            :cerl.c_atom(true),
            :cerl.c_primop(:cerl.c_atom(:match_fail), [
              :cerl.c_tuple([:cerl.c_atom(:case_clause), v0])
            ])
          )
        ]
      )

    mod_user = make_mod(:s1_user, "s1_user.erl", user_init_case, reply_state())
    assert {:ok, ir_u} = Reader.read_core(:s1_user, mod_user)
    assert {:ok, lowered_u} = Lower.lower(ir_u)
    assert {:ok, %{value: {:ok, 1}}} = Lower.eval_init(lowered_u, 1)
    assert {:ok, %{value: {:beam_error, "case_clause"}}} = Lower.eval_init(lowered_u, 2)

    # 1c. 0-arity local helper whose body is an Erlang `if` (`case <>` ending in
    #     `if_clause`) MUST NOT be treated as a function-head dispatch case.
    h0_if_body =
      :cerl.c_case(
        :cerl.c_values([]),
        [
          :cerl.c_clause(
            [],
            :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:>), [:cerl.c_int(1), :cerl.c_int(2)]),
            :cerl.c_atom(:a)
          ),
          :cerl.ann_c_clause(
            [:compiler_generated],
            [],
            :cerl.c_atom(true),
            :cerl.c_primop(:cerl.c_atom(:match_fail), [:cerl.c_atom(:if_clause)])
          )
        ]
      )

    h0_mod =
      :cerl.c_module(
        :cerl.c_atom(:s1_h0_if),
        [:cerl.c_fname(:init, 1), :cerl.c_fname(:handle_call, 3)],
        [],
        [
          {:cerl.c_fname(:init, 1),
           :cerl.ann_c_fun(
             [{:function, {:init, 1}}, 3, {:file, ~c"s1_h0.erl"}],
             [v0],
             init_identity()
           )},
          {:cerl.c_fname(:handle_call, 3),
           :cerl.ann_c_fun(
             [{:function, {:handle_call, 3}}, 5, {:file, ~c"s1_h0.erl"}],
             [v0, v1, v2],
             :cerl.c_tuple([
               :cerl.c_atom(:reply),
               :cerl.c_apply(:cerl.c_fname(:helper0, 0), []),
               v2
             ])
           )},
          {:cerl.c_fname(:helper0, 0),
           :cerl.ann_c_fun(
             [{:function, {:helper0, 0}}, 8, {:file, ~c"s1_h0.erl"}],
             [],
             h0_if_body
           )}
        ]
      )

    assert {:ok, ir_h0} = Reader.read_core(:s1_h0_if, h0_mod)
    assert {:ok, lowered_h0} = Lower.lower(ir_h0)
    assert {:ok, %{value: {:beam_error, "if_clause"}}} = Lower.eval_call(lowered_h0, :go, 0)
  end

  test "Shape 1: live compiled Erlang 0-arity helpers with if and guarded clauses agree with BEAM",
       %{tmp: tmp} do
    erl_src = ~S"""
    -module(zero_arity_if_live).
    -behaviour(gen_server).
    -export([init/1, handle_call/3, handle_cast/2]).

    init(S) -> {ok, S}.

    handle_call(fail_if, _From, S) -> {reply, helper0_fail(), S};
    handle_call(ok_if, _From, S) -> {reply, helper0_ok(), S};
    handle_call(guarded, _From, S) -> {reply, helper0_guarded(), S}.

    handle_cast(noop, S) -> {noreply, S}.

    helper0_fail() ->
        if 1 div 0 == 1 -> a end.

    helper0_ok() ->
        if 1 div 0 == 1 -> a; true -> b end.

    helper0_guarded() when 1 div 0 == 1 -> a.
    """

    erl_path = Path.join(tmp, "zero_arity_if_live.erl")
    File.write!(erl_path, erl_src)
    erlc = System.find_executable("erlc") || raise "erlc not found on PATH"

    {_out, 0} =
      System.cmd(erlc, ["+debug_info", "-o", tmp, erl_path], stderr_to_stdout: true)

    beam = Path.join(tmp, "zero_arity_if_live.beam")

    {:module, :zero_arity_if_live} =
      :code.load_binary(:zero_arity_if_live, String.to_charlist(beam), File.read!(beam))

    on_exit(fn ->
      :code.purge(:zero_arity_if_live)
      :code.delete(:zero_arity_if_live)
    end)

    assert {:ok, ir} = Reader.read_file(beam)
    assert {:ok, lowered} = Lower.lower(ir)

    for msg <- [:fail_if, :ok_if, :guarded] do
      assert {:ok, res} = Lower.eval_call(lowered, msg, :ok)
      assert res.value == agree_beam(:zero_arity_if_live, {:call, msg, :ok})
    end
  end

  # -- Shape 2: match_fail fallbacks ------------------------------------------

  test "Shape 2: match_fail accepts pure let reconstruction and annotation placement, refuses impure let or unannotated primop" do
    v0 = :cerl.c_var(0)
    v2 = :cerl.c_var(2)
    v_tag = :cerl.c_var(:tag)
    v_err = :cerl.c_var(:err)

    # 2a. Pure let constructing tag and error tuple, with :eval_failure annotation on primop.
    mf_pure_let =
      :cerl.c_let(
        [v_tag],
        :cerl.c_atom(:case_clause),
        :cerl.c_let(
          [v_err],
          :cerl.c_tuple([v_tag, v0]),
          :cerl.ann_c_primop([{:eval_failure, :case_clause}], :cerl.c_atom(:match_fail), [v_err])
        )
      )

    case_ok =
      :cerl.c_case(
        v0,
        [
          :cerl.c_clause(
            [:cerl.c_atom(:a)],
            :cerl.c_atom(true),
            :cerl.c_tuple([:cerl.c_atom(:reply), :cerl.c_int(1), v2])
          ),
          :cerl.c_clause([v0], :cerl.c_atom(true), mf_pure_let)
        ]
      )

    mod_ok = make_mod(:s2_ok, "s2.erl", init_identity(), case_ok)
    assert {:ok, ir} = Reader.read_core(:s2_ok, mod_ok)
    assert {:ok, lowered} = Lower.lower(ir)
    assert {:ok, %{value: {:beam_error, "case_clause"}}} = Lower.eval_call(lowered, :b, 0)

    # 2b. Impure let (div by zero) before match_fail MUST NOT be discarded -> refused.
    mf_impure_let =
      :cerl.c_let(
        [v_err],
        :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:div), [:cerl.c_int(1), :cerl.c_int(0)]),
        :cerl.ann_c_primop([:compiler_generated], :cerl.c_atom(:match_fail), [
          :cerl.c_tuple([:cerl.c_atom(:case_clause), v_err])
        ])
      )

    case_impure =
      :cerl.c_case(
        v0,
        [
          :cerl.c_clause(
            [:cerl.c_atom(:a)],
            :cerl.c_atom(true),
            :cerl.c_tuple([:cerl.c_atom(:reply), :cerl.c_int(1), v2])
          ),
          :cerl.ann_c_clause([:compiler_generated], [v0], :cerl.c_atom(true), mf_impure_let)
        ]
      )

    mod_impure = make_mod(:s2_impure, "s2.erl", init_identity(), case_impure)
    assert {:error, msg_imp} = Reader.read_core(:s2_impure, mod_impure)
    assert msg_imp =~ "primitive operation match_fail/1 is not supported"

    # 2c. Unannotated primop match_fail (no :compiler_generated / :eval_failure anywhere) -> refused.
    case_unann =
      :cerl.c_case(
        v0,
        [
          :cerl.c_clause(
            [:cerl.c_atom(:a)],
            :cerl.c_atom(true),
            :cerl.c_tuple([:cerl.c_atom(:reply), :cerl.c_int(1), v2])
          ),
          :cerl.c_clause(
            [v0],
            :cerl.c_atom(true),
            :cerl.c_primop(:cerl.c_atom(:match_fail), [
              :cerl.c_tuple([:cerl.c_atom(:case_clause), v0])
            ])
          )
        ]
      )

    mod_unann = make_mod(:s2_unann, "s2.erl", init_identity(), case_unann)
    assert {:error, msg_unann} = Reader.read_core(:s2_unann, mod_unann)
    assert msg_unann =~ "primitive operation match_fail/1 is not supported"

    # 2d. Multi-element :values as RHS of a 1-var let is NOT treated as a pure let -> refused.
    mf_bad_values_let =
      :cerl.c_let(
        [v_err],
        :cerl.c_values([:cerl.c_atom(:case_clause), v0]),
        :cerl.ann_c_primop([:compiler_generated], :cerl.c_atom(:match_fail), [
          :cerl.c_tuple([:cerl.c_atom(:case_clause), v0])
        ])
      )

    case_bad_vals =
      :cerl.c_case(
        v0,
        [
          :cerl.c_clause(
            [:cerl.c_atom(:a)],
            :cerl.c_atom(true),
            :cerl.c_tuple([:cerl.c_atom(:reply), :cerl.c_int(1), v2])
          ),
          :cerl.ann_c_clause([:compiler_generated], [v0], :cerl.c_atom(true), mf_bad_values_let)
        ]
      )

    mod_bad_vals = make_mod(:s2_bad_vals, "s2.erl", init_identity(), case_bad_vals)
    assert {:error, _} = Reader.read_core(:s2_bad_vals, mod_bad_vals)
  end

  # -- Shape 3: Map update guard ----------------------------------------------

  test "Shape 3: map update guard accepts reversed/boolean/try forms and preserves error order for impure lets" do
    v0 = :cerl.c_var(0)
    v2 = :cerl.c_var(2)
    v_tmp = :cerl.c_var(:tmp)

    map_upd =
      :cerl.ann_c_map([], v2, [:cerl.c_map_pair_exact(:cerl.c_atom(:a), v0)])

    badmap_fail =
      :cerl.ann_c_primop([{:eval_failure, :badmap}], :cerl.c_atom(:match_fail), [
        :cerl.c_tuple([:cerl.c_atom(:badmap), v2])
      ])

    # 3a. case is_map(S) of <'false'> -> badmap; <'true'> -> map_upd end (swapped order + ann on case)
    swapped_bool_upd =
      :cerl.ann_c_case(
        [:compiler_generated],
        :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:is_map), [v2]),
        [
          :cerl.c_clause([:cerl.c_atom(false)], :cerl.c_atom(true), badmap_fail),
          :cerl.c_clause([:cerl.c_atom(true)], :cerl.c_atom(true), map_upd)
        ]
      )

    body_3a = :cerl.c_tuple([:cerl.c_atom(:reply), :cerl.c_atom(:ok), swapped_bool_upd])

    assert {:ok, ir_3a} =
             Reader.read_core(:s3a, make_mod(:s3a, "s3.erl", init_identity(), body_3a))

    assert {:ok, l_3a} = Lower.lower(ir_3a)
    assert {:ok, %{value: {:reply, :ok, %{a: 7}}}} = Lower.eval_call(l_3a, 7, %{a: 0})
    assert {:ok, %{value: {:beam_error, "badmap"}}} = Lower.eval_call(l_3a, 7, :not_a_map)

    # 3b. case <> of (<> when not is_map(S) -> badmap); (<> when 'true' -> map_upd) end
    neg_guard_upd =
      :cerl.ann_c_case(
        [:compiler_generated],
        :cerl.c_values([]),
        [
          :cerl.c_clause(
            [],
            :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:not), [
              :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:is_map), [v2])
            ]),
            badmap_fail
          ),
          :cerl.c_clause([], :cerl.c_atom(true), map_upd)
        ]
      )

    body_3b = :cerl.c_tuple([:cerl.c_atom(:reply), :cerl.c_atom(:ok), neg_guard_upd])

    assert {:ok, ir_3b} =
             Reader.read_core(:s3b, make_mod(:s3b, "s3.erl", init_identity(), body_3b))

    assert {:ok, l_3b} = Lower.lower(ir_3b)
    assert {:ok, %{value: {:reply, :ok, %{a: 9}}}} = Lower.eval_call(l_3b, 9, %{a: 0})
    assert {:ok, %{value: {:beam_error, "badmap"}}} = Lower.eval_call(l_3b, 9, 123)

    # 3c. Impure let inside guarded map update branch MUST NOT be hoisted above is_map(S):
    #     when S is not a map and v0 == 0, badmap MUST happen before 1 div 0 (badarith)!
    impure_body =
      :cerl.c_let(
        [v_tmp],
        :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:div), [:cerl.c_int(1), v0]),
        :cerl.ann_c_map([], v2, [:cerl.c_map_pair_exact(:cerl.c_atom(:a), v_tmp)])
      )

    guarded_impure =
      :cerl.ann_c_case(
        [:compiler_generated],
        :cerl.c_values([]),
        [
          :cerl.c_clause(
            [],
            :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:is_map), [v2]),
            impure_body
          ),
          :cerl.c_clause([], :cerl.c_atom(true), badmap_fail)
        ]
      )

    body_3c = :cerl.c_tuple([:cerl.c_atom(:reply), :cerl.c_atom(:ok), guarded_impure])

    assert {:ok, ir_3c} =
             Reader.read_core(:s3c, make_mod(:s3c, "s3.erl", init_identity(), body_3c))

    assert {:ok, l_3c} = Lower.lower(ir_3c)
    assert {:ok, %{value: {:beam_error, "badmap"}}} = Lower.eval_call(l_3c, 0, :not_a_map)
    assert {:ok, %{value: {:beam_error, "badarith"}}} = Lower.eval_call(l_3c, 0, %{a: 1})
    assert {:ok, %{value: {:reply, :ok, %{a: 1}}}} = Lower.eval_call(l_3c, 1, %{a: 0})

    # 3d. Impure map pair value directly inside ~{'a' := 1 div v0 | M}~ MUST NOT
    #     collapse past is_map(M): when M is not a map and v0 == 0, badmap fires first!
    impure_pair_map =
      :cerl.ann_c_map([], v2, [
        :cerl.c_map_pair_exact(
          :cerl.c_atom(:a),
          :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:div), [:cerl.c_int(1), v0])
        )
      ])

    guarded_impure_pair =
      :cerl.ann_c_case(
        [:compiler_generated],
        :cerl.c_values([]),
        [
          :cerl.c_clause(
            [],
            :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:is_map), [v2]),
            impure_pair_map
          ),
          :cerl.c_clause([], :cerl.c_atom(true), badmap_fail)
        ]
      )

    body_3d = :cerl.c_tuple([:cerl.c_atom(:reply), :cerl.c_atom(:ok), guarded_impure_pair])

    assert {:ok, ir_3d} =
             Reader.read_core(:s3d, make_mod(:s3d, "s3.erl", init_identity(), body_3d))

    assert {:ok, l_3d} = Lower.lower(ir_3d)
    assert {:ok, %{value: {:beam_error, "badmap"}}} = Lower.eval_call(l_3d, 0, :not_a_map)
    assert {:ok, %{value: {:beam_error, "badarith"}}} = Lower.eval_call(l_3d, 0, %{a: 1})
    assert {:ok, %{value: {:reply, :ok, %{a: 1}}}} = Lower.eval_call(l_3d, 1, %{a: 0})

    # 3e. Effectful map pair value directly inside ~{'a' := gen_server:cast(...) | M}~
    #     MUST NOT execute the cast when M is not a map!
    effectful_pair_map =
      :cerl.ann_c_map([], v2, [
        :cerl.c_map_pair_exact(
          :cerl.c_atom(:a),
          :cerl.c_call(:cerl.c_atom(:gen_server), :cerl.c_atom(:cast), [
            :cerl.c_atom(:peer),
            :cerl.c_atom(:ping)
          ])
        )
      ])

    guarded_effectful_pair =
      :cerl.ann_c_case(
        [:compiler_generated],
        :cerl.c_values([]),
        [
          :cerl.c_clause(
            [],
            :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:is_map), [v2]),
            effectful_pair_map
          ),
          :cerl.c_clause([], :cerl.c_atom(true), badmap_fail)
        ]
      )

    body_3e = :cerl.c_tuple([:cerl.c_atom(:reply), :cerl.c_atom(:ok), guarded_effectful_pair])

    assert {:ok, ir_3e} =
             Reader.read_core(:s3e, make_mod(:s3e, "s3.erl", init_identity(), body_3e))

    assert {:ok, l_3e} = Lower.lower(ir_3e)

    assert {:ok, %{value: {:beam_error, "badmap"}, effects: []}} =
             Lower.eval_call(l_3e, :go, :not_a_map)

    assert {:ok, %{value: {:reply, :ok, %{a: :ok}}, effects: [{:cast, :peer, :ping}]}} =
             Lower.eval_call(l_3e, :go, %{a: 0})

    # 3f. 0-pair map update ~{ | M}~ MUST NOT drop the is_map(M) guard!
    empty_pair_map = :cerl.ann_c_map([], v2, [])

    guarded_empty_pair =
      :cerl.ann_c_case(
        [:compiler_generated],
        :cerl.c_values([]),
        [
          :cerl.c_clause(
            [],
            :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:is_map), [v2]),
            empty_pair_map
          ),
          :cerl.c_clause([], :cerl.c_atom(true), badmap_fail)
        ]
      )

    body_3f = :cerl.c_tuple([:cerl.c_atom(:reply), :cerl.c_atom(:ok), guarded_empty_pair])

    assert {:ok, ir_3f} =
             Reader.read_core(:s3f, make_mod(:s3f, "s3.erl", init_identity(), body_3f))

    assert {:ok, l_3f} = Lower.lower(ir_3f)
    assert {:ok, %{value: {:beam_error, "badmap"}}} = Lower.eval_call(l_3f, :go, :not_a_map)
    assert {:ok, %{value: {:reply, :ok, %{a: 1}}}} = Lower.eval_call(l_3f, :go, %{a: 1})
  end

  # -- Shape 4: Guard error trap try ------------------------------------------

  test "Shape 4: guard try accepts pure let and Try =:= true, refuses semantics-changing try body/handler" do
    v0 = :cerl.c_var(0)
    v2 = :cerl.c_var(2)
    vt = :cerl.c_var(:Try)
    vt2 = :cerl.c_var(:Try2)
    vf = :cerl.c_var(:F)

    # 4a. try (10 div X > 1) of <Try> -> let <Try2> = Try in Try2 =:= 'true' catch -> let <F> = 'false' in F
    guard_ok =
      :cerl.c_try(
        :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:>), [
          :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:div), [:cerl.c_int(10), v0]),
          :cerl.c_int(1)
        ]),
        [vt],
        :cerl.c_let(
          [vt2],
          vt,
          :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:"=:="), [vt2, :cerl.c_atom(true)])
        ),
        [:cerl.c_var(:T), :cerl.c_var(:R)],
        :cerl.c_let([vf], :cerl.c_atom(false), vf)
      )

    case_ok =
      :cerl.c_case(
        v0,
        [
          :cerl.c_clause(
            [v0],
            guard_ok,
            :cerl.c_tuple([:cerl.c_atom(:reply), :cerl.c_atom(:ok), v2])
          ),
          :cerl.c_clause(
            [v0],
            :cerl.c_atom(true),
            :cerl.c_tuple([:cerl.c_atom(:reply), :cerl.c_atom(:no), v2])
          )
        ]
      )

    assert {:ok, ir} =
             Reader.read_core(:s4_ok, make_mod(:s4_ok, "s4.erl", init_identity(), case_ok))

    assert {:ok, l} = Lower.lower(ir)
    assert {:ok, %{value: {:reply, :ok, 0}}} = Lower.eval_call(l, 2, 0)
    assert {:ok, %{value: {:reply, :no, 0}}} = Lower.eval_call(l, 0, 0)

    # 4b. Semantics-changing try body `not Try` MUST be refused (on error, catch returns false, not `not false`!).
    guard_bad_body =
      :cerl.c_try(
        :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:>), [
          :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:div), [:cerl.c_int(10), v0]),
          :cerl.c_int(1)
        ]),
        [vt],
        :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:not), [vt]),
        [:cerl.c_var(:T), :cerl.c_var(:R)],
        :cerl.c_atom(false)
      )

    case_bad =
      :cerl.c_case(
        v0,
        [
          :cerl.c_clause(
            [v0],
            guard_bad_body,
            :cerl.c_tuple([:cerl.c_atom(:reply), :cerl.c_atom(:ok), v2])
          ),
          :cerl.c_clause(
            [v0],
            :cerl.c_atom(true),
            :cerl.c_tuple([:cerl.c_atom(:reply), :cerl.c_atom(:no), v2])
          )
        ]
      )

    assert {:error, msg} =
             Reader.read_core(:s4_bad, make_mod(:s4_bad, "s4.erl", init_identity(), case_bad))

    assert msg =~ "try expression is not supported"
  end

  # -- Shape 5: Guard short-circuit case --------------------------------------

  test "Shape 5: guard short-circuit case accepts swapped bool order, ann on case, and pure let; refuses catch-all first" do
    v0 = :cerl.c_var(0)
    v2 = :cerl.c_var(2)
    ve = :cerl.c_var(:e)
    vp = :cerl.c_var(:p)

    # 5a. Swapped 'false'/'true', :compiler_generated on case node, pure let in 3rd clause.
    guard_case_ok =
      :cerl.ann_c_case(
        [:compiler_generated],
        :cerl.c_values([:cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:is_integer), [v0])]),
        [
          :cerl.c_clause([:cerl.c_atom(false)], :cerl.c_atom(true), :cerl.c_atom(false)),
          :cerl.c_clause(
            [:cerl.c_atom(true)],
            :cerl.c_atom(true),
            :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:>), [v0, :cerl.c_int(0)])
          ),
          :cerl.c_clause(
            [vp],
            :cerl.c_atom(true),
            :cerl.c_let(
              [ve],
              :cerl.c_tuple([:cerl.c_atom(:badarg), vp]),
              :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:error), [ve])
            )
          )
        ]
      )

    body_ok =
      :cerl.c_case(
        v0,
        [
          :cerl.c_clause(
            [v0],
            guard_case_ok,
            :cerl.c_tuple([:cerl.c_atom(:reply), :cerl.c_atom(:pos), v2])
          ),
          :cerl.c_clause(
            [v0],
            :cerl.c_atom(true),
            :cerl.c_tuple([:cerl.c_atom(:reply), :cerl.c_atom(:other), v2])
          )
        ]
      )

    assert {:ok, ir} =
             Reader.read_core(:s5_ok, make_mod(:s5_ok, "s5.erl", init_identity(), body_ok))

    assert {:ok, l} = Lower.lower(ir)
    assert {:ok, %{value: {:reply, :pos, 0}}} = Lower.eval_call(l, 5, 0)
    assert {:ok, %{value: {:reply, :other, 0}}} = Lower.eval_call(l, :atom, 0)

    # 5b. Catch-all placed BEFORE 'true'/'false' changes meaning -> MUST be refused!
    guard_case_bad_order =
      :cerl.ann_c_case(
        [:compiler_generated],
        :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:is_integer), [v0]),
        [
          :cerl.c_clause(
            [vp],
            :cerl.c_atom(true),
            :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:error), [
              :cerl.c_tuple([:cerl.c_atom(:badarg), vp])
            ])
          ),
          :cerl.c_clause([:cerl.c_atom(true)], :cerl.c_atom(true), :cerl.c_atom(true)),
          :cerl.c_clause([:cerl.c_atom(false)], :cerl.c_atom(true), :cerl.c_atom(false))
        ]
      )

    body_bad =
      :cerl.c_case(
        v0,
        [
          :cerl.c_clause(
            [v0],
            guard_case_bad_order,
            :cerl.c_tuple([:cerl.c_atom(:reply), :cerl.c_atom(:pos), v2])
          ),
          :cerl.c_clause(
            [v0],
            :cerl.c_atom(true),
            :cerl.c_tuple([:cerl.c_atom(:reply), :cerl.c_atom(:other), v2])
          )
        ]
      )

    assert {:error, msg} =
             Reader.read_core(:s5_bad, make_mod(:s5_bad, "s5.erl", init_identity(), body_bad))

    assert msg =~ "unsupported case expression in guard"
  end

  # -- Shape 6: Elixir struct/map dot access ----------------------------------

  test "Shape 6: Elixir dot access accepts 1.18, 1.20, direct badkey, swapped inner clauses, and pure lets; refuses unsafe variants" do
    v0 = :cerl.c_var(0)
    v2 = :cerl.c_var(2)
    vm1 = :cerl.c_var(:m1)
    vm2 = :cerl.c_var(:m2)
    vr = :cerl.c_var(:r)
    vok = :cerl.c_var(:okv)
    verr = :cerl.c_var(:errv)
    vt = :cerl.c_var(:tmp)

    map_pat = :cerl.c_map_pattern([:cerl.c_map_pair_exact(:cerl.c_atom(:stock), vm1)])

    # 6a. Elixir 1.20 shape with SWAPPED {error, V} before {ok, V}, no case_clause tail,
    #     intermediate pure let in ok/err arms, and :compiler_generated on outer case.
    inner_120_swapped =
      :cerl.c_let(
        [vr],
        :cerl.c_call(:cerl.c_atom(:elixir_erl_pass), :cerl.c_atom(:no_parens_remote), [
          vm2,
          :cerl.c_atom(:stock)
        ]),
        :cerl.c_case(
          vr,
          [
            :cerl.c_clause(
              [:cerl.c_tuple([:cerl.c_atom(:error), verr])],
              :cerl.c_atom(true),
              :cerl.c_let(
                [vt],
                verr,
                :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:error), [vt])
              )
            ),
            :cerl.c_clause(
              [:cerl.c_tuple([:cerl.c_atom(:ok), vok])],
              :cerl.c_atom(true),
              :cerl.c_let([vt], vok, vt)
            )
          ]
        )
      )

    dot_120_swapped =
      :cerl.ann_c_case(
        [:compiler_generated],
        v2,
        [
          :cerl.c_clause([map_pat], :cerl.c_atom(true), :cerl.c_let([vt], vm1, vt)),
          :cerl.c_clause([vm2], :cerl.c_atom(true), inner_120_swapped)
        ]
      )

    body_6a = :cerl.c_tuple([:cerl.c_atom(:reply), dot_120_swapped, v2])

    assert {:ok, ir_6a} =
             Reader.read_core(:s6a, make_mod(:s6a, "s6.ex", init_identity(), body_6a))

    assert {:ok, l_6a} = Lower.lower(ir_6a)
    assert {:ok, %{value: {:reply, 5, %{stock: 5}}}} = Lower.eval_call(l_6a, :get, %{stock: 5})
    assert {:ok, %{value: {:beam_error, "badkey"}}} = Lower.eval_call(l_6a, :get, %{})
    assert {:ok, %{value: {:beam_error, "badmap"}}} = Lower.eval_call(l_6a, :get, 1)

    # 6b. Elixir 1.18 shape: 2-clause no_parens_remote ending in erlang:error({badkey, stock, V})
    inner_118 =
      :cerl.ann_c_case(
        [:compiler_generated],
        :cerl.c_call(:cerl.c_atom(:elixir_erl_pass), :cerl.c_atom(:no_parens_remote), [
          vm2,
          :cerl.c_atom(:stock)
        ]),
        [
          :cerl.ann_c_clause(
            [:compiler_generated],
            [:cerl.c_tuple([:cerl.c_atom(:ok), vok])],
            :cerl.c_atom(true),
            vok
          ),
          :cerl.ann_c_clause(
            [:compiler_generated],
            [:cerl.c_var(:_other)],
            :cerl.c_atom(true),
            :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:error), [
              :cerl.c_tuple([:cerl.c_atom(:badkey), :cerl.c_atom(:stock), vm2])
            ])
          )
        ]
      )

    dot_118 =
      :cerl.c_case(
        v2,
        [
          :cerl.ann_c_clause([:compiler_generated], [map_pat], :cerl.c_atom(true), vm1),
          :cerl.ann_c_clause([:compiler_generated], [vm2], :cerl.c_atom(true), inner_118)
        ]
      )

    body_6b = :cerl.c_tuple([:cerl.c_atom(:reply), dot_118, v2])

    assert {:ok, ir_6b} =
             Reader.read_core(:s6b, make_mod(:s6b, "s6.ex", init_identity(), body_6b))

    assert {:ok, l_6b} = Lower.lower(ir_6b)
    assert {:ok, %{value: {:reply, 8, %{stock: 8}}}} = Lower.eval_call(l_6b, :get, %{stock: 8})
    assert {:ok, %{value: {:beam_error, "badkey"}}} = Lower.eval_call(l_6b, :get, %{})

    # 6c. Direct compiler-generated 2-clause map field access ending in badkey
    dot_direct =
      :cerl.ann_c_case(
        [:compiler_generated],
        v2,
        [
          :cerl.c_clause([map_pat], :cerl.c_atom(true), vm1),
          :cerl.c_clause(
            [vm2],
            :cerl.c_atom(true),
            :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:error), [
              :cerl.c_tuple([:cerl.c_atom(:badkey), :cerl.c_atom(:stock), vm2])
            ])
          )
        ]
      )

    body_6c = :cerl.c_tuple([:cerl.c_atom(:reply), dot_direct, v2])

    assert {:ok, ir_6c} =
             Reader.read_core(:s6c, make_mod(:s6c, "s6.ex", init_identity(), body_6c))

    assert {:ok, l_6c} = Lower.lower(ir_6c)
    assert {:ok, %{value: {:reply, 3, %{stock: 3}}}} = Lower.eval_call(l_6c, :get, %{stock: 3})

    # 6d. Refused: mismatched field name in badkey fallback
    dot_bad_field =
      :cerl.ann_c_case(
        [:compiler_generated],
        v2,
        [
          :cerl.c_clause([map_pat], :cerl.c_atom(true), vm1),
          :cerl.c_clause(
            [vm2],
            :cerl.c_atom(true),
            :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:error), [
              :cerl.c_tuple([:cerl.c_atom(:badkey), :cerl.c_atom(:other_field), vm2])
            ])
          )
        ]
      )

    assert {:error, msg_6d} =
             Reader.read_core(
               :s6d,
               make_mod(
                 :s6d,
                 "s6.ex",
                 init_identity(),
                 :cerl.c_tuple([:cerl.c_atom(:reply), dot_bad_field, v2])
               )
             )

    assert msg_6d =~ "erlang:error/1"

    # 6e. Refused: user-written (unannotated) case raising badkey
    dot_unann =
      :cerl.c_case(
        v2,
        [
          :cerl.c_clause([map_pat], :cerl.c_atom(true), vm1),
          :cerl.c_clause(
            [vm2],
            :cerl.c_atom(true),
            :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:error), [
              :cerl.c_tuple([:cerl.c_atom(:badkey), :cerl.c_atom(:stock), vm2])
            ])
          )
        ]
      )

    assert {:error, msg_6e} =
             Reader.read_core(
               :s6e,
               make_mod(
                 :s6e,
                 "s6.ex",
                 init_identity(),
                 :cerl.c_tuple([:cerl.c_atom(:reply), dot_unann, v2])
               )
             )

    assert msg_6e =~ "erlang:error/1"

    # 6f. Refused: outer catch-all BEFORE map pattern (changes meaning!)
    dot_bad_order =
      :cerl.ann_c_case(
        [:compiler_generated],
        v2,
        [
          :cerl.c_clause(
            [vm2],
            :cerl.c_atom(true),
            :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:error), [
              :cerl.c_tuple([:cerl.c_atom(:badkey), :cerl.c_atom(:stock), vm2])
            ])
          ),
          :cerl.c_clause([map_pat], :cerl.c_atom(true), vm1)
        ]
      )

    assert {:error, msg_6f} =
             Reader.read_core(
               :s6f,
               make_mod(
                 :s6f,
                 "s6.ex",
                 init_identity(),
                 :cerl.c_tuple([:cerl.c_atom(:reply), dot_bad_order, v2])
               )
             )

    assert msg_6f =~ "erlang:error/1"

    # 6g. Refused: impure let inside c1 body (cannot collapse to maps:get without losing div error)
    dot_impure =
      :cerl.ann_c_case(
        [:compiler_generated],
        v2,
        [
          :cerl.c_clause(
            [map_pat],
            :cerl.c_atom(true),
            :cerl.c_let(
              [vt],
              :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:div), [:cerl.c_int(1), v0]),
              vm1
            )
          ),
          :cerl.c_clause(
            [vm2],
            :cerl.c_atom(true),
            :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:error), [
              :cerl.c_tuple([:cerl.c_atom(:badkey), :cerl.c_atom(:stock), vm2])
            ])
          )
        ]
      )

    assert {:error, msg_6g} =
             Reader.read_core(
               :s6g,
               make_mod(
                 :s6g,
                 "s6.ex",
                 init_identity(),
                 :cerl.c_tuple([:cerl.c_atom(:reply), dot_impure, v2])
               )
             )

    assert msg_6g =~ "erlang:error/1"

    # 6h. Elixir 1.18 let-wrapped no_parens_remote threading body_env aliases and refusing shadowed targets
    v_alias = :cerl.c_var(:target_alias)

    inner_118_body_alias =
      :cerl.c_let(
        [vr],
        :cerl.c_call(:cerl.c_atom(:elixir_erl_pass), :cerl.c_atom(:no_parens_remote), [
          vm2,
          :cerl.c_atom(:stock)
        ]),
        :cerl.c_let(
          [v_alias],
          vm2,
          :cerl.c_case(
            vr,
            [
              :cerl.c_clause(
                [:cerl.c_tuple([:cerl.c_atom(:ok), vok])],
                :cerl.c_atom(true),
                vok
              ),
              :cerl.c_clause(
                [:cerl.c_var(:_other)],
                :cerl.c_atom(true),
                :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:error), [
                  :cerl.c_tuple([:cerl.c_atom(:badkey), :cerl.c_atom(:stock), v_alias])
                ])
              )
            ]
          )
        )
      )

    dot_118_alias =
      :cerl.ann_c_case(
        [:compiler_generated],
        v2,
        [
          :cerl.c_clause([map_pat], :cerl.c_atom(true), vm1),
          :cerl.c_clause([vm2], :cerl.c_atom(true), inner_118_body_alias)
        ]
      )

    assert {:ok, ir_6h} =
             Reader.read_core(
               :s6h,
               make_mod(
                 :s6h,
                 "s6.ex",
                 init_identity(),
                 :cerl.c_tuple([:cerl.c_atom(:reply), dot_118_alias, v2])
               )
             )

    assert {:ok, l_6h} = Lower.lower(ir_6h)
    assert {:ok, %{value: {:reply, 12, %{stock: 12}}}} = Lower.eval_call(l_6h, :get, %{stock: 12})

    inner_118_body_shadow =
      :cerl.c_let(
        [vr],
        :cerl.c_call(:cerl.c_atom(:elixir_erl_pass), :cerl.c_atom(:no_parens_remote), [
          vm2,
          :cerl.c_atom(:stock)
        ]),
        :cerl.c_let(
          [vm2],
          :cerl.c_atom(:bogus),
          :cerl.c_case(
            vr,
            [
              :cerl.c_clause(
                [:cerl.c_tuple([:cerl.c_atom(:ok), vok])],
                :cerl.c_atom(true),
                vok
              ),
              :cerl.c_clause(
                [:cerl.c_var(:_other)],
                :cerl.c_atom(true),
                :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:error), [
                  :cerl.c_tuple([:cerl.c_atom(:badkey), :cerl.c_atom(:stock), vm2])
                ])
              )
            ]
          )
        )
      )

    dot_118_shadow =
      :cerl.ann_c_case(
        [:compiler_generated],
        v2,
        [
          :cerl.c_clause([map_pat], :cerl.c_atom(true), vm1),
          :cerl.c_clause([vm2], :cerl.c_atom(true), inner_118_body_shadow)
        ]
      )

    assert {:error, msg_6i} =
             Reader.read_core(
               :s6i,
               make_mod(
                 :s6i,
                 "s6.ex",
                 init_identity(),
                 :cerl.c_tuple([:cerl.c_atom(:reply), dot_118_shadow, v2])
               )
             )

    assert msg_6i =~ "elixir_erl_pass:no_parens_remote/2"
  end

  # -- Shape 7: Elixir badbool, cond_clause, and badstruct fallbacks ----------

  test "Shape 7: badbool, cond_clause, and badstruct accept harmless variations and refuse unsafe ones" do
    v0 = :cerl.c_var(0)
    v2 = :cerl.c_var(2)
    vp = :cerl.c_var(:p)
    ve = :cerl.c_var(:e)

    # 7a. badbool with 'true' before 'false', :compiler_generated on case, pure let for tuple.
    bb_ok =
      :cerl.ann_c_case(
        [:compiler_generated],
        v0,
        [
          :cerl.c_clause([:cerl.c_atom(true)], :cerl.c_atom(true), :cerl.c_atom(true)),
          :cerl.c_clause([:cerl.c_atom(false)], :cerl.c_atom(true), :cerl.c_atom(false)),
          :cerl.c_clause(
            [vp],
            :cerl.c_atom(true),
            :cerl.c_let(
              [ve],
              :cerl.c_tuple([:cerl.c_atom(:badbool), :cerl.c_atom(:or), vp]),
              :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:error), [ve])
            )
          )
        ]
      )

    assert {:ok, ir_7a} =
             Reader.read_core(
               :s7a,
               make_mod(
                 :s7a,
                 "s7.ex",
                 init_identity(),
                 :cerl.c_tuple([:cerl.c_atom(:reply), bb_ok, v2])
               )
             )

    assert {:ok, l_7a} = Lower.lower(ir_7a)
    assert {:ok, %{value: {:beam_error, "badbool"}}} = Lower.eval_call(l_7a, 42, 0)

    # 7b. badbool placed in non-boolean case -> refused!
    bb_nonbool =
      :cerl.ann_c_case(
        [:compiler_generated],
        v0,
        [
          :cerl.c_clause([:cerl.c_int(1)], :cerl.c_atom(true), :cerl.c_atom(:one)),
          :cerl.c_clause([:cerl.c_int(2)], :cerl.c_atom(true), :cerl.c_atom(:two)),
          :cerl.c_clause(
            [vp],
            :cerl.c_atom(true),
            :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:error), [
              :cerl.c_tuple([:cerl.c_atom(:badbool), :cerl.c_atom(:and), vp])
            ])
          )
        ]
      )

    assert {:error, msg_7b} =
             Reader.read_core(
               :s7b,
               make_mod(
                 :s7b,
                 "s7.ex",
                 init_identity(),
                 :cerl.c_tuple([:cerl.c_atom(:reply), bb_nonbool, v2])
               )
             )

    assert msg_7b =~ "erlang:error/1"

    # 7c. cond_clause with SWAPPED 'false' first, 'true' second, and pure let constructing 'cond_clause'.
    cond_swapped =
      :cerl.c_case(
        :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:>), [v0, :cerl.c_int(0)]),
        [
          :cerl.c_clause(
            [:cerl.c_atom(false)],
            :cerl.c_atom(true),
            :cerl.c_let(
              [ve],
              :cerl.c_atom(:cond_clause),
              :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:error), [ve])
            )
          ),
          :cerl.c_clause([:cerl.c_atom(true)], :cerl.c_atom(true), :cerl.c_atom(:pos))
        ]
      )

    assert {:ok, ir_7c} =
             Reader.read_core(
               :s7c,
               make_mod(
                 :s7c,
                 "s7.ex",
                 init_identity(),
                 :cerl.c_tuple([:cerl.c_atom(:reply), cond_swapped, v2])
               )
             )

    assert {:ok, l_7c} = Lower.lower(ir_7c)
    assert {:ok, %{value: {:reply, :pos, 0}}} = Lower.eval_call(l_7c, 3, 0)
    assert {:ok, %{value: {:beam_error, "cond_clause"}}} = Lower.eval_call(l_7c, -1, 0)

    # 7d. Truthy cond_clause with non-try guard (direct call '/=' instead of try wrapper)
    cond_direct_guard =
      :cerl.c_case(
        v0,
        [
          :cerl.c_clause(
            [vp],
            :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:"/="), [vp, :cerl.c_atom(false)]),
            :cerl.c_atom(:ok)
          ),
          :cerl.c_clause(
            [:cerl.c_var(:_u)],
            :cerl.c_atom(true),
            :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:error), [:cerl.c_atom(:cond_clause)])
          )
        ]
      )

    assert {:ok, ir_7d} =
             Reader.read_core(
               :s7d,
               make_mod(
                 :s7d,
                 "s7.ex",
                 init_identity(),
                 :cerl.c_tuple([:cerl.c_atom(:reply), cond_direct_guard, v2])
               )
             )

    assert {:ok, l_7d} = Lower.lower(ir_7d)
    assert {:ok, %{value: {:reply, :ok, 0}}} = Lower.eval_call(l_7d, 1, 0)
    assert {:ok, %{value: {:beam_error, "cond_clause"}}} = Lower.eval_call(l_7d, false, 0)

    # 7e. User-written non-cond case raising cond_clause -> refused!
    cond_user_bad =
      :cerl.c_case(
        v0,
        [
          :cerl.c_clause([:cerl.c_int(1)], :cerl.c_atom(true), :cerl.c_atom(:one)),
          :cerl.c_clause(
            [vp],
            :cerl.c_atom(true),
            :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:error), [:cerl.c_atom(:cond_clause)])
          )
        ]
      )

    assert {:error, msg_7e} =
             Reader.read_core(
               :s7e,
               make_mod(
                 :s7e,
                 "s7.ex",
                 init_identity(),
                 :cerl.c_tuple([:cerl.c_atom(:reply), cond_user_bad, v2])
               )
             )

    assert msg_7e =~ "erlang:error/1"

    # 7f. badstruct with matching struct mod accepted; mismatched struct mod refused!
    struct_pat =
      :cerl.c_alias(
        vp,
        :cerl.c_map_pattern([
          :cerl.c_map_pair_exact(:cerl.c_atom(:__struct__), :cerl.c_atom(MySt))
        ])
      )

    bs_ok =
      :cerl.c_case(
        v2,
        [
          :cerl.c_clause([struct_pat], :cerl.c_atom(true), vp),
          :cerl.ann_c_clause(
            [:compiler_generated],
            [vp],
            :cerl.c_atom(true),
            :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:error), [
              :cerl.c_tuple([:cerl.c_atom(:badstruct), :cerl.c_atom(MySt), vp])
            ])
          )
        ]
      )

    assert {:ok, ir_7f} =
             Reader.read_core(
               :s7f,
               make_mod(
                 :s7f,
                 "s7.ex",
                 init_identity(),
                 :cerl.c_tuple([:cerl.c_atom(:reply), bs_ok, v2])
               )
             )

    assert {:ok, l_7f} = Lower.lower(ir_7f)
    assert {:ok, %{value: {:beam_error, "badstruct"}}} = Lower.eval_call(l_7f, :x, %{a: 1})

    bs_wrong_mod =
      :cerl.c_case(
        v2,
        [
          :cerl.c_clause([struct_pat], :cerl.c_atom(true), vp),
          :cerl.ann_c_clause(
            [:compiler_generated],
            [vp],
            :cerl.c_atom(true),
            :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:error), [
              :cerl.c_tuple([:cerl.c_atom(:badstruct), :cerl.c_atom(OtherSt), vp])
            ])
          )
        ]
      )

    assert {:error, msg_7g} =
             Reader.read_core(
               :s7g,
               make_mod(
                 :s7g,
                 "s7.ex",
                 init_identity(),
                 :cerl.c_tuple([:cerl.c_atom(:reply), bs_wrong_mod, v2])
               )
             )

    assert msg_7g =~ "erlang:error/1"
  end

  # -- Helpers ---------------------------------------------------------------

  defp read_recorded_core(dir, filename) do
    Path.join(["test/fixtures/beam/recorded", dir, filename])
    |> File.read!()
    |> :erlang.binary_to_term()
  end

  defp evaluated_values(report) do
    Map.new(report.evaluated, fn {k, v} -> {k, v.value} end)
  end

  defp init_identity do
    v0 = :cerl.c_var(0)
    :cerl.c_tuple([:cerl.c_atom(:ok), v0])
  end

  defp reply_state do
    v2 = :cerl.c_var(2)
    :cerl.c_tuple([:cerl.c_atom(:reply), v2, v2])
  end

  defp make_mod(mod, file, init_body, call_body) do
    v0 = :cerl.c_var(0)
    v1 = :cerl.c_var(1)
    v2 = :cerl.c_var(2)
    cl = String.to_charlist(file)

    :cerl.c_module(
      :cerl.c_atom(mod),
      [:cerl.c_fname(:init, 1), :cerl.c_fname(:handle_call, 3)],
      [],
      [
        {:cerl.c_fname(:init, 1),
         :cerl.ann_c_fun([{:function, {:init, 1}}, 3, {:file, cl}], [v0], init_body)},
        {:cerl.c_fname(:handle_call, 3),
         :cerl.ann_c_fun(
           [{:function, {:handle_call, 3}}, 5, {:file, cl}],
           [v0, v1, v2],
           call_body
         )}
      ]
    )
  end

  defp agree_beam(mod, {:init, arg}), do: apply(mod, :init, [arg])

  defp agree_beam(mod, {:cast, msg, state}), do: apply(mod, :handle_cast, [msg, state])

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
      :error, {:badstruct, _, _} -> {:beam_error, "badstruct"}
      :error, :cond_clause -> {:beam_error, "cond_clause"}
      :error, {:badbool, _, _} -> {:beam_error, "badbool"}
      :error, %Enum.EmptyError{} -> {:beam_error, "empty_error"}
      :error, %Protocol.UndefinedError{} -> {:beam_error, "protocol_not_implemented"}
    end
  end
end
