defmodule Muro.Emit.Core do
  @moduledoc """
  Emit `Muro.IR` directly to Core Erlang (`<stem>.core`), compilable by OTP with
  `:from_core` without invoking the Elixir compiler (`elixirc`).

  One emitter produces the exact same `.core` bytes whether or not `--validate`
  is requested. In-scope Milestone 1 runs emit canonical Core Erlang expressions
  matching `recon_ce` and `np_expected_ce_body` in `core-erlang/validate.muro`.
  Out-of-scope (`tested_only`) runs over machine words, `String`, `Bytes`,
  `Slice`, streams, and closures also emit faithful Core Erlang so mixed books
  compile cleanly to `.beam`. `F32` runs follow `Muro.Emit.F32Refuse` (omitted
  when uncalled, refused if called by an emitted run), and tensor runs are
  refused rather than approximated.
  """

  alias Muro.{Fail, IR, Word}
  alias Muro.Emit.{BufRefuse, F32Refuse}
  alias Muro.Emit.Core.Scope

  @word_bits %{u8: 8, u32: 32, u64: 64, i64: 64}

  @doc """
  Validate an optional `:module` override for `--backend core`.
  """
  def check_module_name(nil), do: :ok

  def check_module_name(mod) when is_atom(mod) and not is_boolean(mod) do
    check_module_name_str(Atom.to_string(mod))
  end

  def check_module_name(mod) when is_binary(mod) do
    check_module_name_str(mod)
  end

  def check_module_name(other) do
    {:error, "invalid Core Erlang module name #{inspect(other)}"}
  end

  defp check_module_name_str(""), do: {:error, "Core Erlang module name cannot be empty"}

  defp check_module_name_str(str) when is_binary(str) do
    cond do
      not String.valid?(str) ->
        {:error, "Core Erlang module name is not valid UTF-8"}

      String.length(str) > 255 ->
        {:error, "Core Erlang module name exceeds 255 characters"}

      str |> String.to_charlist() |> Enum.any?(&control_char?/1) ->
        {:error, "Core Erlang module name cannot contain control characters"}

      true ->
        :ok
    end
  end

  defp control_char?(cp), do: cp < 32 or (cp >= 127 and cp <= 159)

  @doc """
  Render `raw_book` (a checked book from `Muro.Load.file/2`) as Core Erlang.

  Returns `{:ok, %{source: core_source, analysis: analysis, mod_name: mod_name}}`
  or `{:error, message}`.
  """
  def render(raw_book, stem, opts \\ [])
      when is_list(raw_book) and is_binary(stem) and is_list(opts) do
    mod_opt = Keyword.get(opts, :module)
    analysis = Scope.analyze(raw_book)
    emit_book = analysis.emit_book

    with :ok <- check_module_name(mod_opt),
         :ok <- BufRefuse.prepare(emit_book, :core),
         :ok <- Fail.refuse_emit(emit_book),
         {:ok, kept_book, f32_notes} <- F32Refuse.prepare(emit_book, :elixir),
         {:ok, closure_funs, closure_steps} <- elaborate_closure_fallbacks(kept_book, analysis) do
      mod_name = resolve_mod_name(stem, mod_opt)
      mutate = Keyword.get(opts, :_test_mutate)
      dropped_f32 = MapSet.new(f32_notes, &elem(&1, 0))

      case build_module(
             mod_name,
             analysis,
             dropped_f32,
             f32_notes,
             closure_funs,
             closure_steps,
             mutate
           ) do
        {:ok, source} ->
          {:ok, %{source: source, analysis: analysis, mod_name: mod_name}}

        {:error, _} = err ->
          err
      end
    end
  end

  defp resolve_mod_name(stem, nil), do: stem
  defp resolve_mod_name(_stem, mod) when is_atom(mod), do: Atom.to_string(mod)
  defp resolve_mod_name(_stem, mod) when is_binary(mod) and mod != "", do: mod

  defp elaborate_closure_fallbacks(kept_book, analysis) do
    needs_closure? =
      Enum.any?(analysis.funs, fn f ->
        f.ir_fun == nil and not f32_or_tensor?(f)
      end)

    if needs_closure? do
      case IR.elaborate_partial(kept_book, closures: true, refuse_f32: true) do
        {:ok, funs, _skipped} ->
          {user, steps} = Enum.split_with(funs, &(not Map.get(&1, :generated, false)))
          {:ok, Map.new(user, &{&1.name, &1}), steps}
      end
    else
      {:ok, %{}, []}
    end
  end

  defp f32_or_tensor?(%{scope: {:out_of_scope, reason}}) when is_binary(reason) do
    String.ends_with?(reason, ": F32") or String.ends_with?(reason, ": tensor")
  end

  defp f32_or_tensor?(_), do: false

  defp build_module(
         mod_name,
         analysis,
         dropped_f32,
         f32_notes,
         closure_funs,
         closure_steps,
         mutate
       ) do
    try do
      all_steps = merge_steps(analysis.steps, closure_steps)
      helpers = allocate_helper_names(analysis.funs, all_steps)

      emitted_funs =
        Enum.flat_map(analysis.funs, fn f ->
          if MapSet.member?(dropped_f32, f.name) do
            []
          else
            [emit_top_fun!(f, analysis, closure_funs, helpers, mutate)]
          end
        end)

      step_defs =
        Enum.map(all_steps, fn step ->
          emit_step_fun!(step, analysis, helpers)
        end)

      need_bfold? =
        Enum.any?(emitted_funs ++ step_defs, fn d -> d.uses_bfold end)

      need_uncons? =
        Enum.any?(emitted_funs ++ step_defs, fn d -> d.uses_uncons end)

      extra_helpers =
        if(need_bfold?, do: [bfold_helper_def(helpers.bfold)], else: []) ++
          if(need_uncons?,
            do: [uncons_helper_def(helpers.uncons, all_steps, helpers.steps)],
            else: []
          )

      exports =
        (emitted_funs
         |> Enum.filter(& &1.export)
         |> Enum.map(fn d -> "#{core_atom(d.ce_name)}/#{d.arity}" end)) ++
          ["'module_info'/0", "'module_info'/1"]

      banner =
        case f32_notes do
          [] ->
            ""

          notes ->
            Enum.map_join(notes, fn {name, op} ->
              "% f32 omitted: run #{name} (#{F32Refuse.op_name(op)})\n"
            end)
        end

      defs_text =
        (Enum.map(emitted_funs, & &1.code) ++
           Enum.map(step_defs, & &1.code) ++
           extra_helpers ++
           [module_info_0(mod_name), module_info_1(mod_name)])
        |> Enum.join("\n\n")

      source =
        banner <>
          "module #{core_atom(mod_name)} [#{Enum.join(exports, ", ")}]\n" <>
          "  attributes []\n\n" <>
          defs_text <>
          "\nend\n"

      {:ok, source}
    catch
      {:core_emit_error, msg} -> {:error, msg}
    end
  end

  defp allocate_helper_names(funs, all_steps) do
    used0 =
      funs
      |> Enum.map(& &1.ce_name)
      |> MapSet.new()
      |> MapSet.put("module_info")

    {step_map, used1} =
      Enum.reduce(all_steps, {%{}, used0}, fn step, {acc, used} ->
        ce = Scope.allocate_fresh_name("muro__step__" <> step.name, used)
        {Map.put(acc, step.name, ce), MapSet.put(used, ce)}
      end)

    bfold_ce = Scope.allocate_fresh_name("muro__bfold", used1)
    used2 = MapSet.put(used1, bfold_ce)
    uncons_ce = Scope.allocate_fresh_name("muro__stream_uncons", used2)

    %{steps: step_map, bfold: bfold_ce, uncons: uncons_ce}
  end

  defp merge_steps(steps1, steps2) do
    seen = MapSet.new(steps1, & &1.name)
    steps1 ++ Enum.reject(steps2, &MapSet.member?(seen, &1.name))
  end

  defp emit_top_fun!(f, analysis, closure_funs, helpers, mutate) do
    cond do
      f.scope == :in_scope and f.nat_prim != nil ->
        {pvars, code} = emit_nat_prim_body(f.nat_prim.op, f.arity, mutate)

        %{
          ce_name: f.ce_name,
          arity: f.arity,
          export: f.export,
          uses_bfold: false,
          uses_uncons: false,
          code: format_fun_def(f.ce_name, pvars, code)
        }

      f.scope == :in_scope ->
        {pvars, var_env, lay_env, st} = init_fun_state(f.params, analysis, mutate)
        {body_code, st1} = emit_in_scope_expr(f.ir_fun.body, var_env, lay_env, st)

        %{
          ce_name: f.ce_name,
          arity: f.arity,
          export: f.export,
          uses_bfold: false,
          uses_uncons: false,
          code: format_fun_def(f.ce_name, pvars, body_code),
          mutated: st1.mutated
        }

      f.ir_fun != nil ->
        {pvars, var_env, st} = init_tested_state(f.ir_fun.params, analysis, helpers)
        {body_code, st1} = emit_tested_expr(f.ir_fun.body, var_env, st)

        %{
          ce_name: f.ce_name,
          arity: length(pvars),
          export: f.export,
          uses_bfold: st1.uses_bfold,
          uses_uncons: st1.uses_uncons,
          code: format_fun_def(f.ce_name, pvars, body_code)
        }

      Map.has_key?(closure_funs, f.name) ->
        cf = Map.fetch!(closure_funs, f.name)
        {pvars, var_env, st} = init_tested_state(cf.params, analysis, helpers)
        {body_code, st1} = emit_tested_expr(cf.body, var_env, st)

        %{
          ce_name: f.ce_name,
          arity: length(pvars),
          export: f.export,
          uses_bfold: st1.uses_bfold,
          uses_uncons: st1.uses_uncons,
          code: format_fun_def(f.ce_name, pvars, body_code)
        }

      true ->
        reason =
          case f.scope do
            {:out_of_scope, r} -> r
            _ -> "c:machine: run #{f.name}"
          end

        throw({:core_emit_error, reason})
    end
  end

  defp emit_step_fun!(step, analysis, helpers) do
    ce_name = Map.fetch!(helpers.steps, step.name)
    {pvars, var_env, st} = init_tested_state(step.params, analysis, helpers)
    {body_code, st1} = emit_tested_expr(step.body, var_env, st)

    %{
      ce_name: ce_name,
      arity: length(pvars),
      export: false,
      uses_bfold: st1.uses_bfold,
      uses_uncons: st1.uses_uncons,
      code: format_fun_def(ce_name, pvars, body_code)
    }
  end

  defp format_core_let(cv, rc, bc) do
    if core_var_used?(bc, cv) do
      "let <#{cv}> = #{rc} in\n#{bc}"
    else
      "let <#{cv}> = ( #{rc} -| ['compiler_generated'] ) in\n#{bc}"
    end
  end

  defp core_var_used?(code, cv) do
    Regex.match?(~r/(?<![A-Za-z0-9_])#{Regex.escape(cv)}(?![A-Za-z0-9_])/, code)
  end

  defp format_fun_def(ce_name, pvars, body_code) do
    "#{core_atom(ce_name)}/#{length(pvars)} =\n" <>
      "  fun (#{Enum.join(pvars, ", ")}) ->\n" <>
      indent(body_code, 4)
  end

  defp module_info_0(mod_name) do
    "'module_info'/0 =\n" <>
      "  fun () ->\n" <>
      "    call 'erlang':'get_module_info'(#{core_atom(mod_name)})"
  end

  defp module_info_1(mod_name) do
    "'module_info'/1 =\n" <>
      "  fun (_P0) ->\n" <>
      "    call 'erlang':'get_module_info'(#{core_atom(mod_name)}, _P0)"
  end

  # -- Pinned NatPrim Core Erlang bodies (exact match to np_expected_ce_body) --

  defp emit_nat_prim_body(:pred, 1, mutate) do
    delta = if mutate == :off_by_one_pred, do: 2, else: 1

    code =
      "case _P0 of\n" <>
        "  <0> when 'true' ->\n" <>
        "    0\n" <>
        "  <_V0> when call 'erlang':'>'(_V0, 0) ->\n" <>
        "    call 'erlang':'-'(_V0, #{delta})\n" <>
        "end"

    {["_P0"], code}
  end

  defp emit_nat_prim_body(:plus, 2, mutate) do
    {a, b} = maybe_swap_prim_vars("_P0", "_P1", mutate)
    {["_P0", "_P1"], "call 'erlang':'+'(#{a}, #{b})"}
  end

  defp emit_nat_prim_body(:max, 2, _mutate) do
    {["_P0", "_P1"], "call 'erlang':'max'(_P0, _P1)"}
  end

  defp emit_nat_prim_body(:min, 2, _mutate) do
    {["_P0", "_P1"], "call 'erlang':'min'(_P0, _P1)"}
  end

  defp emit_nat_prim_body(:times, 2, _mutate) do
    {["_P0", "_P1"], "call 'erlang':'*'(_P0, _P1)"}
  end

  defp emit_nat_prim_body(:minus, 2, mutate) do
    {a, b} = maybe_swap_prim_vars("_P0", "_P1", mutate)
    {["_P0", "_P1"], "call 'erlang':'max'(call 'erlang':'-'(#{a}, #{b}), 0)"}
  end

  defp emit_nat_prim_body(:compare, 2, mutate) do
    {a, b} = maybe_swap_prim_vars("_P0", "_P1", mutate)

    code =
      "case call 'erlang':'<'(#{a}, #{b}) of\n" <>
        "  <'true'> when 'true' ->\n" <>
        "    'lt'\n" <>
        "  <'false'> when 'true' ->\n" <>
        "    case call 'erlang':'=:='(#{a}, #{b}) of\n" <>
        "      <'true'> when 'true' ->\n" <>
        "        'eq'\n" <>
        "      <'false'> when 'true' ->\n" <>
        "        'gt'\n" <>
        "    end\n" <>
        "end"

    {["_P0", "_P1"], code}
  end

  defp emit_nat_prim_body(:quot, 2, mutate) do
    emit_div_guard_body("div", mutate)
  end

  defp emit_nat_prim_body(:rem, 2, mutate) do
    emit_div_guard_body("rem", mutate)
  end

  defp emit_div_guard_body(bif, :drop_div_zero_guard) do
    {["_P0", "_P1"], "call 'erlang':'#{bif}'(_P0, _P1)"}
  end

  defp emit_div_guard_body(bif, _mutate) do
    code =
      "case _P1 of\n" <>
        "  <0> when 'true' ->\n" <>
        "    0\n" <>
        "  <_V0> when 'true' ->\n" <>
        "    call 'erlang':'#{bif}'(_P0, _V0)\n" <>
        "end"

    {["_P0", "_P1"], code}
  end

  defp maybe_swap_prim_vars(a, b, :wrong_var_slot), do: {b, a}
  defp maybe_swap_prim_vars(a, b, _), do: {a, b}

  # -- In-scope Milestone 1 expression emission (exact match to recon_ce) ------

  defp init_fun_state(params, analysis, mutate) do
    {pvars, var_env, lay_env} =
      params
      |> Enum.with_index()
      |> Enum.reduce({[], %{}, %{}}, fn {{pname, play}, idx}, {vs, venv, lenv} ->
        cvar = "_P#{idx}"
        {vs ++ [cvar], Map.put(venv, pname, cvar), Map.put(lenv, pname, play)}
      end)

    st = %{
      next_id: 0,
      analysis: analysis,
      mutate: mutate,
      mutated: false
    }

    {pvars, var_env, lay_env, st}
  end

  defp fresh_var(st) do
    {"_V#{st.next_id}", %{st | next_id: st.next_id + 1}}
  end

  defp fresh_vars(0, st), do: {[], st}

  defp fresh_vars(k, st) when k > 0 do
    Enum.map_reduce(1..k, st, fn _, acc -> fresh_var(acc) end)
  end

  defp emit_in_scope_expr({:var, x}, var_env, _lay_env, st) do
    actual = Map.fetch!(var_env, x)

    if st.mutate == :wrong_var_slot and not st.mutated do
      alt =
        var_env
        |> Map.values()
        |> Enum.uniq()
        |> Enum.find(&(&1 != actual))

      if alt != nil do
        {alt, %{st | mutated: true}}
      else
        {actual, st}
      end
    else
      {actual, st}
    end
  end

  defp emit_in_scope_expr(:ze, _var_env, _lay_env, st), do: {"0", st}
  defp emit_in_scope_expr({:nat, n}, _var_env, _lay_env, st), do: {Integer.to_string(n), st}

  defp emit_in_scope_expr({:su, e}, var_env, lay_env, st) do
    {ec, st1} = emit_in_scope_expr(e, var_env, lay_env, st)
    {"call 'erlang':'+'(#{ec}, 1)", st1}
  end

  defp emit_in_scope_expr(:tt, _var_env, _lay_env, st), do: {"'tt'", st}
  defp emit_in_scope_expr({:wrd, _, true, []}, _var_env, _lay_env, st), do: {"'true'", st}
  defp emit_in_scope_expr({:wrd, _, false, []}, _var_env, _lay_env, st), do: {"'false'", st}
  defp emit_in_scope_expr({:wrd, _, :none, []}, _var_env, _lay_env, st), do: {"'none'", st}

  defp emit_in_scope_expr({:wrd, _, :some, [e]}, var_env, lay_env, st) do
    {ec, st1} = emit_in_scope_expr(e, var_env, lay_env, st)
    {"{'some', #{ec}}", st1}
  end

  defp emit_in_scope_expr({:pair, a, b}, var_env, lay_env, st) do
    {ac, st1} = emit_in_scope_expr(a, var_env, lay_env, st)
    {bc, st2} = emit_in_scope_expr(b, var_env, lay_env, st1)
    {"{#{ac}, #{bc}}", st2}
  end

  defp emit_in_scope_expr(:abort, _var_env, _lay_env, st) do
    {"call 'erlang':'error'('abort')", st}
  end

  defp emit_in_scope_expr({:let, _x, :erased, _g, _rhs, body}, var_env, lay_env, st) do
    emit_in_scope_expr(body, var_env, lay_env, st)
  end

  defp emit_in_scope_expr({:let, x, _ir_lay, _g, rhs, body}, var_env, lay_env, st) do
    rhs_lay = infer_quick_lay(rhs, lay_env, st.analysis)
    {rc, st1} = emit_in_scope_expr(rhs, var_env, lay_env, st)
    {cv, st2} = fresh_var(st1)

    {bc, st3} =
      emit_in_scope_expr(body, Map.put(var_env, x, cv), Map.put(lay_env, x, rhs_lay), st2)

    {format_core_let(cv, rc, bc), st3}
  end

  defp emit_in_scope_expr({:letp, a, b, rhs, body}, var_env, lay_env, st) do
    {la, lb} =
      case infer_quick_lay(rhs, lay_env, st.analysis) do
        {:pair, pa, pb} -> {pa, pb}
        _ -> {:opaque, :opaque}
      end

    {rc, st1} = emit_in_scope_expr(rhs, var_env, lay_env, st)
    {[va, vb], st2} = fresh_vars(2, st1)

    var_env1 = var_env |> Map.put(a, va) |> Map.put(b, vb)
    lay_env1 = lay_env |> Map.put(a, la) |> Map.put(b, lb)
    {bc, st3} = emit_in_scope_expr(body, var_env1, lay_env1, st2)

    code =
      "case #{rc} of\n" <>
        "  <{#{va}, #{vb}}> when 'true' ->\n" <>
        indent(bc, 4) <>
        "\nend"

    {code, st3}
  end

  defp emit_in_scope_expr({:con, _dname, cname, []}, _var_env, _lay_env, st) do
    {core_atom(cname), st}
  end

  defp emit_in_scope_expr({:con, _dname, cname, args}, var_env, lay_env, st) do
    {arg_codes, st1} =
      Enum.map_reduce(args, st, fn a, acc -> emit_in_scope_expr(a, var_env, lay_env, acc) end)

    {arg_codes, st2} =
      if st1.mutate == :swap_ctor_fields and not st1.mutated and length(arg_codes) >= 2 do
        {Enum.reverse(arg_codes), %{st1 | mutated: true}}
      else
        {arg_codes, st1}
      end

    {"{#{core_atom(cname)}, #{Enum.join(arg_codes, ", ")}}", st2}
  end

  defp emit_in_scope_expr({:call, fname, args}, var_env, lay_env, st) do
    callee = Map.fetch!(st.analysis.fun_index, fname)

    {arg_codes, st1} =
      Enum.map_reduce(args, st, fn a, acc -> emit_in_scope_expr(a, var_env, lay_env, acc) end)

    {"apply #{core_atom(callee.ce_name)}/#{callee.arity}(#{Enum.join(arg_codes, ", ")})", st1}
  end

  defp emit_in_scope_expr({:match, scrut, arms}, var_env, lay_env, st) do
    scrut_lay = infer_quick_lay(scrut, lay_env, st.analysis)
    {sc, st1} = emit_in_scope_expr(scrut, var_env, lay_env, st)

    case classify_match(scrut_lay, arms, st.analysis) do
      {:nat, z_body, y, s_body} ->
        {zc, st2} = emit_in_scope_expr(z_body, var_env, lay_env, st1)
        {[vn, vp], st3} = fresh_vars(2, st2)

        {delta, st4} =
          if st3.mutate == :off_by_one_pred and not st3.mutated do
            {2, %{st3 | mutated: true}}
          else
            {1, st3}
          end

        {sbc, st5} =
          emit_in_scope_expr(
            s_body,
            Map.put(var_env, y, vp),
            Map.put(lay_env, y, :nat),
            st4
          )

        code =
          "case #{sc} of\n" <>
            "  <0> when 'true' ->\n" <>
            indent(zc, 4) <>
            "\n  <#{vn}> when call 'erlang':'>'(#{vn}, 0) ->\n" <>
            "    let <#{vp}> = ( call 'erlang':'-'(#{vn}, #{delta}) -| ['compiler_generated'] ) in\n" <>
            indent(sbc, 4) <>
            "\nend"

        {code, st5}

      {:wbool, t_body, f_body} ->
        {tc, st2} = emit_in_scope_expr(t_body, var_env, lay_env, st1)
        {fc, st3} = emit_in_scope_expr(f_body, var_env, lay_env, st2)

        code =
          "case #{sc} of\n" <>
            "  <'true'> when 'true' ->\n" <>
            indent(tc, 4) <>
            "\n  <'false'> when 'true' ->\n" <>
            indent(fc, 4) <>
            "\nend"

        {code, st3}

      {:opt, pay_lay, y, some_body, none_body} ->
        {vy, st2} = fresh_var(st1)

        {some_c, st3} =
          emit_in_scope_expr(
            some_body,
            Map.put(var_env, y, vy),
            Map.put(lay_env, y, pay_lay),
            st2
          )

        {none_c, st4} = emit_in_scope_expr(none_body, var_env, lay_env, st3)

        code =
          "case #{sc} of\n" <>
            "  <{'some', #{vy}}> when 'true' ->\n" <>
            indent(some_c, 4) <>
            "\n  <'none'> when 'true' ->\n" <>
            indent(none_c, 4) <>
            "\nend"

        {code, st4}

      {:data, data_info, targs} ->
        {clause_codes, st2} =
          Enum.zip(arms, data_info.ctors)
          |> Enum.map_reduce(st1, fn {{:arm, cname, fnames, arm_body}, cinfo}, acc_st ->
            {fvars, acc_st1} = fresh_vars(length(fnames), acc_st)

            flays =
              Enum.map(cinfo.fields, fn fl -> subst_targs(fl, targs) end)

            var_env1 =
              Enum.zip(fnames, fvars)
              |> Enum.reduce(var_env, fn {fnm, fv}, e -> Map.put(e, fnm, fv) end)

            lay_env1 =
              Enum.zip(fnames, flays)
              |> Enum.reduce(lay_env, fn {fnm, fl}, e -> Map.put(e, fnm, fl) end)

            {arm_c, acc_st2} = emit_in_scope_expr(arm_body, var_env1, lay_env1, acc_st1)

            pat =
              case fvars do
                [] -> core_atom(cname)
                _ -> "{#{core_atom(cname)}, #{Enum.join(fvars, ", ")}}"
              end

            clause = "  <#{pat}> when 'true' ->\n" <> indent(arm_c, 4)
            {clause, acc_st2}
          end)

        code = "case #{sc} of\n" <> Enum.join(clause_codes, "\n") <> "\nend"
        {code, st2}
    end
  end

  defp classify_match(:nat, [{:arm, "zero", [], z_b}, {:arm, "suc", [y], s_b}], _an),
    do: {:nat, z_b, y, s_b}

  defp classify_match(:wbool, [{:arm, "wtrue", [], t_b}, {:arm, "wfalse", [], f_b}], _an),
    do: {:wbool, t_b, f_b}

  defp classify_match({:opt, pay}, [{:arm, "wsome", [y], s_b}, {:arm, "wnone", [], n_b}], _an),
    do: {:opt, pay, y, s_b, n_b}

  defp classify_match({:data, d_idx, targs}, _arms, an) do
    {:data, Enum.at(an.data_decls, d_idx), targs}
  end

  defp classify_match(_lay, [{:arm, "zero", [], z_b}, {:arm, "suc", [y], s_b}], _an),
    do: {:nat, z_b, y, s_b}

  defp classify_match(_lay, [{:arm, "wtrue", [], t_b}, {:arm, "wfalse", [], f_b}], _an),
    do: {:wbool, t_b, f_b}

  defp classify_match(_lay, [{:arm, "wsome", [y], s_b}, {:arm, "wnone", [], n_b}], _an),
    do: {:opt, :opaque, y, s_b, n_b}

  defp classify_match(_lay, arms, an) do
    data_info = resolve_data_from_arms!(arms, an)
    {:data, data_info, List.duplicate(:opaque, data_info.nparams)}
  end

  defp resolve_data_from_arms!([{:arm, first_c, _, _} | _] = arms, an) do
    arm_names = Enum.map(arms, fn {:arm, cname, _, _} -> cname end)

    Enum.find(an.data_decls, fn d ->
      Enum.map(d.ctors, & &1.cname) == arm_names
    end) ||
      Enum.find(an.data_decls, fn d ->
        Enum.any?(d.ctors, &(&1.cname == first_c))
      end) ||
      throw({:core_emit_error, "c:unsupported: unknown match arms #{inspect(arm_names)}"})
  end

  defp infer_quick_lay({:var, x}, lay_env, _an), do: Map.get(lay_env, x, :opaque)
  defp infer_quick_lay(:ze, _le, _an), do: :nat
  defp infer_quick_lay({:nat, _}, _le, _an), do: :nat
  defp infer_quick_lay({:su, _}, _le, _an), do: :nat
  defp infer_quick_lay(:tt, _le, _an), do: :unit
  defp infer_quick_lay(:abort, _le, _an), do: :opaque
  defp infer_quick_lay({:wrd, _, b, []}, _le, _an) when b in [true, false], do: :wbool
  defp infer_quick_lay({:wrd, _, :none, []}, _le, _an), do: {:opt, :opaque}

  defp infer_quick_lay({:wrd, _, :some, [e]}, le, an),
    do: {:opt, infer_quick_lay(e, le, an)}

  defp infer_quick_lay({:pair, a, b}, le, an),
    do: {:pair, infer_quick_lay(a, le, an), infer_quick_lay(b, le, an)}

  defp infer_quick_lay({:con, dname, cname, args}, le, an) do
    case Map.fetch(an.data_index, dname) do
      {:ok, d} ->
        targs =
          if d.nparams == 0 do
            []
          else
            ctor_info = Enum.find(d.ctors, &(&1.cname == cname))

            subst =
              if ctor_info != nil do
                Enum.zip(ctor_info.fields, args)
                |> Enum.reduce(%{}, fn {pf, arg}, acc ->
                  unify_quick_lay(pf, infer_quick_lay(arg, le, an), acc)
                end)
              else
                %{}
              end

            Enum.map(0..(d.nparams - 1), &Map.get(subst, &1, :opaque))
          end

        {:data, d.d_idx, targs}

      :error ->
        :opaque
    end
  end

  defp infer_quick_lay({:call, fname, args}, le, an) do
    case Map.fetch(an.fun_index, fname) do
      {:ok, f} ->
        targs =
          if f.ntparams == 0 do
            []
          else
            p_lays = Enum.map(f.params, &elem(&1, 1))

            subst =
              Enum.zip(p_lays, args)
              |> Enum.reduce(%{}, fn {pf, arg}, acc ->
                unify_quick_lay(pf, infer_quick_lay(arg, le, an), acc)
              end)

            Enum.map(0..(f.ntparams - 1), &Map.get(subst, &1, :opaque))
          end

        subst_targs(f.ret, targs)

      :error ->
        :opaque
    end
  end

  defp infer_quick_lay({:let, _x, :erased, _g, _rhs, body}, le, an),
    do: infer_quick_lay(body, le, an)

  defp infer_quick_lay({:let, x, _l, _g, rhs, body}, le, an) do
    rl = infer_quick_lay(rhs, le, an)
    infer_quick_lay(body, Map.put(le, x, rl), an)
  end

  defp infer_quick_lay({:letp, a, b, rhs, body}, le, an) do
    {la, lb} =
      case infer_quick_lay(rhs, le, an) do
        {:pair, pa, pb} -> {pa, pb}
        _ -> {:opaque, :opaque}
      end

    infer_quick_lay(body, le |> Map.put(a, la) |> Map.put(b, lb), an)
  end

  defp infer_quick_lay({:match, scrut, arms}, le, an) do
    scrut_lay = infer_quick_lay(scrut, le, an)

    case classify_match(scrut_lay, arms, an) do
      {:nat, z_b, y, s_b} ->
        merge_quick_lay(
          infer_quick_lay(z_b, le, an),
          infer_quick_lay(s_b, Map.put(le, y, :nat), an)
        )

      {:wbool, t_b, f_b} ->
        merge_quick_lay(
          infer_quick_lay(t_b, le, an),
          infer_quick_lay(f_b, le, an)
        )

      {:opt, pay_lay, y, s_b, n_b} ->
        merge_quick_lay(
          infer_quick_lay(s_b, Map.put(le, y, pay_lay), an),
          infer_quick_lay(n_b, le, an)
        )

      {:data, data_info, targs} ->
        Enum.zip(arms, data_info.ctors)
        |> Enum.reduce(:opaque, fn {{:arm, _cname, fnames, arm_body}, cinfo}, acc ->
          flays = Enum.map(cinfo.fields, &subst_targs(&1, targs))

          le1 =
            Enum.zip(fnames, flays)
            |> Enum.reduce(le, fn {fnm, fl}, e -> Map.put(e, fnm, fl) end)

          merge_quick_lay(acc, infer_quick_lay(arm_body, le1, an))
        end)
    end
  end

  defp infer_quick_lay(_other, _le, _an), do: :opaque

  defp merge_quick_lay(:opaque, b), do: b
  defp merge_quick_lay(a, :opaque), do: a
  defp merge_quick_lay({:opt, a}, {:opt, b}), do: {:opt, merge_quick_lay(a, b)}

  defp merge_quick_lay({:pair, a1, a2}, {:pair, b1, b2}),
    do: {:pair, merge_quick_lay(a1, b1), merge_quick_lay(a2, b2)}

  defp merge_quick_lay({:data, d, as}, {:data, d, bs}) when length(as) == length(bs),
    do: {:data, d, Enum.zip_with(as, bs, &merge_quick_lay/2)}

  defp merge_quick_lay(a, _b), do: a

  defp unify_quick_lay({:tparam, idx}, actual, acc) do
    if actual != :opaque and Scope.lay_live?(actual) do
      Map.put_new(acc, idx, actual)
    else
      acc
    end
  end

  defp unify_quick_lay({:pair, pa, pb}, {:pair, aa, ab}, acc) do
    acc |> then(&unify_quick_lay(pa, aa, &1)) |> then(&unify_quick_lay(pb, ab, &1))
  end

  defp unify_quick_lay({:opt, pa}, {:opt, aa}, acc), do: unify_quick_lay(pa, aa, acc)

  defp unify_quick_lay({:data, d, pargs}, {:data, d, aargs}, acc)
       when length(pargs) == length(aargs) do
    Enum.zip(pargs, aargs)
    |> Enum.reduce(acc, fn {p, a}, m -> unify_quick_lay(p, a, m) end)
  end

  defp unify_quick_lay(_, _, acc), do: acc

  defp subst_targs({:tparam, idx}, targs), do: Enum.at(targs, idx, :opaque)

  defp subst_targs({:pair, a, b}, targs),
    do: {:pair, subst_targs(a, targs), subst_targs(b, targs)}

  defp subst_targs({:opt, a}, targs), do: {:opt, subst_targs(a, targs)}

  defp subst_targs({:data, d_idx, args}, targs),
    do: {:data, d_idx, Enum.map(args, &subst_targs(&1, targs))}

  defp subst_targs(other, _targs), do: other

  # -- Out-of-scope (tested_only) Core Erlang emission -------------------------

  defp init_tested_state(params, analysis, helpers) do
    live_params =
      Enum.reject(params, fn
        {_n, :type, :erased} -> true
        _ -> false
      end)

    {pvars, var_env} =
      live_params
      |> Enum.with_index()
      |> Enum.reduce({[], %{}}, fn {p, idx}, {vs, env} ->
        pname = IR.param_name(p)
        cvar = "_P#{idx}"
        {vs ++ [cvar], Map.put(env, pname, cvar)}
      end)

    st = %{
      next_id: 0,
      analysis: analysis,
      helpers: helpers,
      uses_bfold: false,
      uses_uncons: false
    }

    {pvars, var_env, st}
  end

  defp emit_tested_expr({:var, x}, env, st), do: {Map.fetch!(env, x), st}
  defp emit_tested_expr(:ze, _env, st), do: {"0", st}
  defp emit_tested_expr({:nat, n}, _env, st), do: {Integer.to_string(n), st}

  defp emit_tested_expr({:su, e}, env, st) do
    {ec, st1} = emit_tested_expr(e, env, st)
    {"call 'erlang':'+'(#{ec}, 1)", st1}
  end

  defp emit_tested_expr(:tt, _env, st), do: {"'tt'", st}
  defp emit_tested_expr(:abort, _env, st), do: {"call 'erlang':'error'('abort')", st}

  defp emit_tested_expr({:pair, a, b}, env, st) do
    {ac, st1} = emit_tested_expr(a, env, st)
    {bc, st2} = emit_tested_expr(b, env, st1)
    {"{#{ac}, #{bc}}", st2}
  end

  defp emit_tested_expr({:let, _x, :erased, _g, _rhs, body}, env, st) do
    emit_tested_expr(body, env, st)
  end

  defp emit_tested_expr({:let, x, _lay, _g, rhs, body}, env, st) do
    {rc, st1} = emit_tested_expr(rhs, env, st)
    {cv, st2} = fresh_var(st1)
    {bc, st3} = emit_tested_expr(body, Map.put(env, x, cv), st2)
    {format_core_let(cv, rc, bc), st3}
  end

  defp emit_tested_expr({:letp, a, b, _lay, rhs, body}, env, st),
    do: emit_tested_expr({:letp, a, b, rhs, body}, env, st)

  defp emit_tested_expr({:letp, a, b, rhs, body}, env, st) do
    {rc, st1} = emit_tested_expr(rhs, env, st)
    {[va, vb], st2} = fresh_vars(2, st1)
    {bc, st3} = emit_tested_expr(body, env |> Map.put(a, va) |> Map.put(b, vb), st2)

    code =
      "case #{rc} of\n" <>
        "  <{#{va}, #{vb}}> when 'true' ->\n" <>
        indent(bc, 4) <>
        "\nend"

    {code, st3}
  end

  defp emit_tested_expr({:con, _dname, cname, []}, _env, st), do: {core_atom(cname), st}

  defp emit_tested_expr({:con, _dname, cname, args}, env, st) do
    {arg_codes, st1} = Enum.map_reduce(args, st, &emit_tested_expr(&1, env, &2))
    {"{#{core_atom(cname)}, #{Enum.join(arg_codes, ", ")}}", st1}
  end

  defp emit_tested_expr({:call, fname, args}, env, st) do
    live_args = Enum.reject(args, &match?({:targ, _}, &1))
    {arg_codes, st1} = Enum.map_reduce(live_args, st, &emit_tested_expr(&1, env, &2))

    case Map.fetch(st1.analysis.fun_index, fname) do
      {:ok, callee} ->
        if length(arg_codes) == callee.emitted_arity do
          {"apply #{core_atom(callee.ce_name)}/#{callee.emitted_arity}(#{Enum.join(arg_codes, ", ")})",
           st1}
        else
          throw({:core_emit_error, "c:machine: run #{fname}"})
        end

      :error ->
        throw({:core_emit_error, "c:machine: run #{fname}"})
    end
  end

  defp emit_tested_expr({:lam, x, _lay, _g, body}, env, st) do
    {vx, st1} = fresh_var(st)
    {bc, st2} = emit_tested_expr(body, Map.put(env, x, vx), st1)
    {"fun (#{vx}) ->\n" <> indent(bc, 2), st2}
  end

  defp emit_tested_expr({:appv, f, a}, env, st) do
    {fc, st1} = emit_tested_expr(f, env, st)
    {ac, st2} = emit_tested_expr(a, env, st1)
    {vf, st3} = fresh_var(st2)
    {"let <#{vf}> = #{fc} in\napply #{vf}(#{ac})", st3}
  end

  defp emit_tested_expr({:match, scrut, _kind, arms}, env, st),
    do: emit_tested_expr({:match, scrut, arms}, env, st)

  defp emit_tested_expr({:match, scrut, arms}, env, st) do
    {sc, st1} = emit_tested_expr(scrut, env, st)

    case arms do
      [{:arm, "zero", [], z_b}, {:arm, "suc", [y], s_b}] ->
        {zc, st2} = emit_tested_expr(z_b, env, st1)
        {[vn, vp], st3} = fresh_vars(2, st2)
        {sbc, st4} = emit_tested_expr(s_b, Map.put(env, y, vp), st3)

        code =
          "case #{sc} of\n" <>
            "  <0> when 'true' ->\n" <>
            indent(zc, 4) <>
            "\n  <#{vn}> when call 'erlang':'>'(#{vn}, 0) ->\n" <>
            "    let <#{vp}> = ( call 'erlang':'-'(#{vn}, 1) -| ['compiler_generated'] ) in\n" <>
            indent(sbc, 4) <>
            "\nend"

        {code, st4}

      [{:arm, "wtrue", [], t_b}, {:arm, "wfalse", [], f_b}] ->
        {tc, st2} = emit_tested_expr(t_b, env, st1)
        {fc, st3} = emit_tested_expr(f_b, env, st2)

        code =
          "case #{sc} of\n" <>
            "  <'true'> when 'true' ->\n" <>
            indent(tc, 4) <>
            "\n  <'false'> when 'true' ->\n" <>
            indent(fc, 4) <>
            "\nend"

        {code, st3}

      [{:arm, "wsome", [y], s_b}, {:arm, "wnone", [], n_b}] ->
        {vy, st2} = fresh_var(st1)
        {some_c, st3} = emit_tested_expr(s_b, Map.put(env, y, vy), st2)
        {none_c, st4} = emit_tested_expr(n_b, env, st3)

        code =
          "case #{sc} of\n" <>
            "  <{'some', #{vy}}> when 'true' ->\n" <>
            indent(some_c, 4) <>
            "\n  <'none'> when 'true' ->\n" <>
            indent(none_c, 4) <>
            "\nend"

        {code, st4}

      _ ->
        {clauses, st2} =
          Enum.map_reduce(arms, st1, fn {:arm, cname, fnames, body}, acc_st ->
            {fvars, acc_st1} = fresh_vars(length(fnames), acc_st)

            env1 =
              Enum.zip(fnames, fvars)
              |> Enum.reduce(env, fn {fnm, fv}, e -> Map.put(e, fnm, fv) end)

            {bc, acc_st2} = emit_tested_expr(body, env1, acc_st1)

            pat =
              case fvars do
                [] -> core_atom(cname)
                _ -> "{#{core_atom(cname)}, #{Enum.join(fvars, ", ")}}"
              end

            {"  <#{pat}> when 'true' ->\n" <> indent(bc, 4), acc_st2}
          end)

        {"case #{sc} of\n" <> Enum.join(clauses, "\n") <> "\nend", st2}
    end
  end

  defp emit_tested_expr({:wrd, _k, true, []}, _env, st), do: {"'true'", st}
  defp emit_tested_expr({:wrd, _k, false, []}, _env, st), do: {"'false'", st}
  defp emit_tested_expr({:wrd, _k, :none, []}, _env, st), do: {"'none'", st}

  defp emit_tested_expr({:wrd, _k, :some, [e]}, env, st) do
    {ec, st1} = emit_tested_expr(e, env, st)
    {"{'some', #{ec}}", st1}
  end

  defp emit_tested_expr({:wrd, k, {:lit, k, n}, []}, _env, st) do
    {Integer.to_string(Word.residue(k, n)), st}
  end

  defp emit_tested_expr({:wrd, k, {:of, k}, [e]}, env, st) do
    {ec, st1} = emit_tested_expr(e, env, st)
    {mask_word(k, ec), st1}
  end

  defp emit_tested_expr({:wrd, _k, :ton, [e]}, env, st) do
    emit_tested_expr(e, env, st)
  end

  defp emit_tested_expr({:wrd, dst_k, {:cast, dst_k}, [e]}, env, st) do
    {ec, st1} = emit_tested_expr(e, env, st)
    {mask_word(dst_k, ec), st1}
  end

  defp emit_tested_expr({:wrd, k, op, args}, env, st) do
    {ac, st1} = Enum.map_reduce(args, st, &emit_tested_expr(&1, env, &2))
    emit_word_op(k, op, ac, st1)
  end

  defp emit_tested_expr({:str, bin}, _env, st) when is_binary(bin) do
    {binary_expr(bin), st}
  end

  defp emit_tested_expr({:scat, a, b}, env, st) do
    {ac, st1} = emit_tested_expr(a, env, st)
    {bc, st2} = emit_tested_expr(b, env, st1)
    {"call 'erlang':'iolist_to_binary'([#{ac} | [#{bc} | []]])", st2}
  end

  defp emit_tested_expr({:slen, a}, env, st) do
    {ac, st1} = emit_tested_expr(a, env, st)
    {"call 'erlang':'length'(call 'unicode':'characters_to_list'(#{ac}))", st1}
  end

  defp emit_tested_expr({:seq, a, b}, env, st) do
    {ac, st1} = emit_tested_expr(a, env, st)
    {bc, st2} = emit_tested_expr(b, env, st1)
    {"call 'erlang':'=:='(#{ac}, #{bc})", st2}
  end

  defp emit_tested_expr({:sbytes, a}, env, st), do: emit_tested_expr(a, env, st)
  defp emit_tested_expr({:byt, bin}, _env, st) when is_binary(bin), do: {binary_expr(bin), st}

  defp emit_tested_expr({:bcat, a, b}, env, st) do
    {ac, st1} = emit_tested_expr(a, env, st)
    {bc, st2} = emit_tested_expr(b, env, st1)
    {"call 'erlang':'iolist_to_binary'([#{ac} | [#{bc} | []]])", st2}
  end

  defp emit_tested_expr({:blen, a}, env, st) do
    {ac, st1} = emit_tested_expr(a, env, st)
    {"call 'erlang':'byte_size'(#{ac})", st1}
  end

  defp emit_tested_expr({:beq, a, b}, env, st) do
    {ac, st1} = emit_tested_expr(a, env, st)
    {bc, st2} = emit_tested_expr(b, env, st1)
    {"call 'erlang':'=:='(#{ac}, #{bc})", st2}
  end

  defp emit_tested_expr({:bget, s, i}, env, st) do
    {sc, st1} = emit_tested_expr(s, env, st)
    {ic, st2} = emit_tested_expr(i, env, st1)
    {[vs, vi], st3} = fresh_vars(2, st2)

    code =
      "let <#{vs}> = #{sc} in\n" <>
        "let <#{vi}> = #{ic} in\n" <>
        "case call 'erlang':'<'(#{vi}, call 'erlang':'byte_size'(#{vs})) of\n" <>
        "  <'true'> when 'true' ->\n" <>
        "    {'some', call 'binary':'at'(#{vs}, #{vi})}\n" <>
        "  <'false'> when 'true' ->\n" <>
        "    'none'\n" <>
        "end"

    {code, st3}
  end

  defp emit_tested_expr({:bsub, s, off, len}, env, st) do
    {sc, st1} = emit_tested_expr(s, env, st)
    {oc, st2} = emit_tested_expr(off, env, st1)
    {lc, st3} = emit_tested_expr(len, env, st2)
    {[vs, vo, vl, vsz, vavail, vtake], st4} = fresh_vars(6, st3)

    code =
      "let <#{vs}> = #{sc} in\n" <>
        "let <#{vo}> = #{oc} in\n" <>
        "let <#{vl}> = #{lc} in\n" <>
        "let <#{vsz}> = call 'erlang':'byte_size'(#{vs}) in\n" <>
        "case call 'erlang':'>='(#{vo}, #{vsz}) of\n" <>
        "  <'true'> when 'true' ->\n" <>
        "    call 'erlang':'list_to_binary'([])\n" <>
        "  <'false'> when 'true' ->\n" <>
        "    let <#{vavail}> = call 'erlang':'-'(#{vsz}, #{vo}) in\n" <>
        "    let <#{vtake}> = call 'erlang':'min'(#{vl}, #{vavail}) in\n" <>
        "    call 'binary':'part'(#{vs}, #{vo}, #{vtake})\n" <>
        "end"

    {code, st4}
  end

  defp emit_tested_expr({:bunc, s}, env, st) do
    {sc, st1} = emit_tested_expr(s, env, st)
    {[vs, vsz], st2} = fresh_vars(2, st1)

    code =
      "let <#{vs}> = #{sc} in\n" <>
        "let <#{vsz}> = call 'erlang':'byte_size'(#{vs}) in\n" <>
        "case #{vsz} of\n" <>
        "  <0> when 'true' ->\n" <>
        "    'nothing'\n" <>
        "  <_> when 'true' ->\n" <>
        "    {'just', {call 'binary':'at'(#{vs}, 0), call 'binary':'part'(#{vs}, 1, call 'erlang':'-'(#{vsz}, 1))}}\n" <>
        "end"

    {code, st2}
  end

  defp emit_tested_expr({:bfold, step, caps, z, s}, env, st) do
    {cap_codes, st1} =
      Enum.map_reduce(caps, st, fn {_n, tm}, acc -> emit_tested_expr(tm, env, acc) end)

    {zc, st2} = emit_tested_expr(z, env, st1)
    {sc, st3} = emit_tested_expr(s, env, st2)
    {[vb, vr, va], st4} = fresh_vars(3, st3)
    step_ce = Map.fetch!(st4.helpers.steps, step)
    bfold_ce = st4.helpers.bfold

    step_fun =
      "fun (#{vb}, #{vr}, #{va}) -> apply #{core_atom(step_ce)}/#{length(cap_codes) + 3}(#{Enum.join(cap_codes ++ [vb, vr, va], ", ")})"

    code = "apply #{core_atom(bfold_ce)}/3(#{step_fun}, #{zc}, #{sc})"
    {code, %{st4 | uses_bfold: true}}
  end

  defp emit_tested_expr({:stream, seed, caps, step}, env, st) do
    {cap_codes, st1} =
      Enum.map_reduce(caps, st, fn {_n, tm}, acc -> emit_tested_expr(tm, env, acc) end)

    {seed_c, st2} = emit_tested_expr(seed, env, st1)
    caps_tuple = "{#{Enum.join(cap_codes, ", ")}}"
    {"{'muro_stream', #{core_atom(step)}, #{caps_tuple}, #{seed_c}}", st2}
  end

  defp emit_tested_expr({:uncons, s}, env, st) do
    {sc, st1} = emit_tested_expr(s, env, st)
    {"apply #{core_atom(st1.helpers.uncons)}/1(#{sc})", %{st1 | uses_uncons: true}}
  end

  defp emit_tested_expr(other, _env, _st) do
    throw({:core_emit_error, "c:unsupported: #{inspect(other)}"})
  end

  defp emit_word_op(k, :add, [a, b], st),
    do: {mask_word(k, "call 'erlang':'+'(#{a}, #{b})"), st}

  defp emit_word_op(k, :sub, [a, b], st),
    do: {mask_word(k, "call 'erlang':'-'(#{a}, #{b})"), st}

  defp emit_word_op(k, :mul, [a, b], st),
    do: {mask_word(k, "call 'erlang':'*'(#{a}, #{b})"), st}

  defp emit_word_op(k, :and, [a, b], st),
    do: {mask_word(k, "call 'erlang':'band'(#{a}, #{b})"), st}

  defp emit_word_op(k, :or, [a, b], st),
    do: {mask_word(k, "call 'erlang':'bor'(#{a}, #{b})"), st}

  defp emit_word_op(k, :xor, [a, b], st),
    do: {mask_word(k, "call 'erlang':'bxor'(#{a}, #{b})"), st}

  defp emit_word_op(k, :not, [a], st),
    do: {mask_word(k, "call 'erlang':'bnot'(#{a})"), st}

  defp emit_word_op(_k, :eq, [a, b], st),
    do: {"call 'erlang':'=:='(#{a}, #{b})", st}

  defp emit_word_op(:i64, :lt, [a, b], st) do
    {"call 'erlang':'<'(#{to_signed_i64(a)}, #{to_signed_i64(b)})", st}
  end

  defp emit_word_op(:i64, :le, [a, b], st) do
    {"call 'erlang':'=<'(#{to_signed_i64(a)}, #{to_signed_i64(b)})", st}
  end

  defp emit_word_op(_k, :lt, [a, b], st),
    do: {"call 'erlang':'<'(#{a}, #{b})", st}

  defp emit_word_op(_k, :le, [a, b], st),
    do: {"call 'erlang':'=<'(#{a}, #{b})", st}

  defp emit_word_op(k, :shl, [x, amt], st) do
    bits = Map.fetch!(@word_bits, k)
    {va, st1} = fresh_var(st)

    code =
      "let <#{va}> = #{amt} in\n" <>
        "case call 'erlang':'>='(#{va}, #{bits}) of\n" <>
        "  <'true'> when 'true' -> 0\n" <>
        "  <'false'> when 'true' -> #{mask_word(k, "call 'erlang':'bsl'(#{x}, #{va})")}\n" <>
        "end"

    {code, st1}
  end

  defp emit_word_op(:i64, :shr, [x, amt], st) do
    {va, st1} = fresh_var(st)

    code =
      "let <#{va}> = #{amt} in\n" <>
        "case call 'erlang':'>='(#{va}, 64) of\n" <>
        "  <'true'> when 'true' -> #{mask_word(:i64, "call 'erlang':'bsr'(#{to_signed_i64(x)}, 63)")}\n" <>
        "  <'false'> when 'true' -> #{mask_word(:i64, "call 'erlang':'bsr'(#{to_signed_i64(x)}, #{va})")}\n" <>
        "end"

    {code, st1}
  end

  defp emit_word_op(k, :shr, [x, amt], st) do
    bits = Map.fetch!(@word_bits, k)
    {va, st1} = fresh_var(st)

    code =
      "let <#{va}> = #{amt} in\n" <>
        "case call 'erlang':'>='(#{va}, #{bits}) of\n" <>
        "  <'true'> when 'true' -> 0\n" <>
        "  <'false'> when 'true' -> call 'erlang':'bsr'(#{x}, #{va})\n" <>
        "end"

    {code, st1}
  end

  defp emit_word_op(:i64, op, [a, b], st) when op in [:div, :rem] do
    bif = if op == :div, do: "div", else: "rem"
    {[va, vb], st1} = fresh_vars(2, st)
    min_i64 = Bitwise.bsl(1, 63)
    neg_one = Bitwise.bsl(1, 64) - 1

    code =
      "let <#{va}> = #{a} in\n" <>
        "let <#{vb}> = #{b} in\n" <>
        "case #{vb} of\n" <>
        "  <0> when 'true' -> 'none'\n" <>
        "  <#{neg_one}> when call 'erlang':'=:='(#{va}, #{min_i64}) -> 'none'\n" <>
        "  <_> when 'true' -> {'some', #{mask_word(:i64, "call 'erlang':'#{bif}'(#{to_signed_i64(va)}, #{to_signed_i64(vb)})")}}\n" <>
        "end"

    {code, st1}
  end

  defp emit_word_op(_k, op, [a, b], st) when op in [:div, :rem] do
    bif = if op == :div, do: "div", else: "rem"
    {vb, st1} = fresh_var(st)

    code =
      "let <#{vb}> = #{b} in\n" <>
        "case #{vb} of\n" <>
        "  <0> when 'true' -> 'none'\n" <>
        "  <_> when 'true' -> {'some', call 'erlang':'#{bif}'(#{a}, #{vb})}\n" <>
        "end"

    {code, st1}
  end

  defp emit_word_op(k, op, [a, b], st) when op in [:cadd, :csub, :cmul] do
    bif =
      case op do
        :cadd -> "+"
        :csub -> "-"
        :cmul -> "*"
      end

    {vr, st1} = fresh_var(st)

    if k == :i64 do
      min_s = -Bitwise.bsl(1, 63)
      max_s = Bitwise.bsl(1, 63) - 1

      code =
        "let <#{vr}> = call 'erlang':'#{bif}'(#{to_signed_i64(a)}, #{to_signed_i64(b)}) in\n" <>
          "case call 'erlang':'and'(call 'erlang':'>='(#{vr}, #{min_s}), call 'erlang':'=<'(#{vr}, #{max_s})) of\n" <>
          "  <'true'> when 'true' -> {'some', #{mask_word(:i64, vr)}}\n" <>
          "  <'false'> when 'true' -> 'none'\n" <>
          "end"

      {code, st1}
    else
      max_u = Bitwise.bsl(1, Map.fetch!(@word_bits, k)) - 1

      code =
        "let <#{vr}> = call 'erlang':'#{bif}'(#{a}, #{b}) in\n" <>
          "case call 'erlang':'and'(call 'erlang':'>='(#{vr}, 0), call 'erlang':'=<'(#{vr}, #{max_u})) of\n" <>
          "  <'true'> when 'true' -> {'some', #{vr}}\n" <>
          "  <'false'> when 'true' -> 'none'\n" <>
          "end"

      {code, st1}
    end
  end

  defp mask_word(k, expr) do
    mask = Bitwise.bsl(1, Map.fetch!(@word_bits, k)) - 1
    "call 'erlang':'band'(#{expr}, #{mask})"
  end

  defp to_signed_i64(expr) do
    sign = Bitwise.bsl(1, 63)
    full = Bitwise.bsl(1, 64)

    "case call 'erlang':'>='(#{expr}, #{sign}) of\n" <>
      "  <'true'> when 'true' -> call 'erlang':'-'(#{expr}, #{full})\n" <>
      "  <'false'> when 'true' -> #{expr}\n" <>
      "end"
  end

  defp binary_expr(bin) when is_binary(bin) do
    bytes = :binary.bin_to_list(bin)

    list_code =
      List.foldr(bytes, "[]", fn b, acc -> "[#{b} | #{acc}]" end)

    "call 'erlang':'list_to_binary'(#{list_code})"
  end

  defp bfold_helper_def(bfold_ce) do
    "#{core_atom(bfold_ce)}/3 =\n" <>
      "  fun (_F, _Acc, _Bin) ->\n" <>
      "    case call 'erlang':'byte_size'(_Bin) of\n" <>
      "      <0> when 'true' ->\n" <>
      "        _Acc\n" <>
      "      <_Sz> when 'true' ->\n" <>
      "        let <_B> = call 'binary':'at'(_Bin, 0) in\n" <>
      "        let <_Rest> = call 'binary':'part'(_Bin, 1, call 'erlang':'-'(_Sz, 1)) in\n" <>
      "        let <_Next> = apply _F(_B, _Rest, _Acc) in\n" <>
      "        apply #{core_atom(bfold_ce)}/3(_F, _Next, _Rest)\n" <>
      "    end"
  end

  defp uncons_helper_def(uncons_ce, steps, step_ce_names) do
    stream_steps = Enum.reject(steps, &(Map.get(&1, :fold, false) == true))

    clauses =
      Enum.map(stream_steps, fn step ->
        step_ce = Map.fetch!(step_ce_names, step.name)
        arity = length(step.params)
        cap_count = max(arity - 1, 0)
        cap_vars = if cap_count == 0, do: [], else: Enum.map(0..(cap_count - 1), &"_C#{&1}")
        caps_pat = "{#{Enum.join(cap_vars, ", ")}}"

        call_args =
          if arity == cap_count + 1 do
            cap_vars ++ ["_Seed"]
          else
            cap_vars
          end

        "      <{'muro_stream', #{core_atom(step.name)}, #{caps_pat}, _Seed}> when 'true' ->\n" <>
          "        case apply #{core_atom(step_ce)}/#{arity}(#{Enum.join(call_args, ", ")}) of\n" <>
          "          <{_Head, _NextSeed}> when 'true' ->\n" <>
          "            {_Head, {'muro_stream', #{core_atom(step.name)}, #{caps_pat}, _NextSeed}}\n" <>
          "        end"
      end)

    body =
      if clauses == [] do
        "    call 'erlang':'error'('bad_stream')"
      else
        "    case _S of\n" <> Enum.join(clauses, "\n") <> "\n    end"
      end

    "#{core_atom(uncons_ce)}/1 =\n" <>
      "  fun (_S) ->\n" <>
      body
  end

  @doc false
  def core_atom(name) when is_binary(name) do
    escaped =
      name
      |> :binary.bin_to_list()
      |> Enum.map_join(&escape_atom_byte/1)

    "'" <> escaped <> "'"
  end

  defp escape_atom_byte(?\\), do: "\\\\"
  defp escape_atom_byte(?'), do: "\\'"
  defp escape_atom_byte(?\n), do: "\\n"
  defp escape_atom_byte(?\r), do: "\\r"
  defp escape_atom_byte(?\t), do: "\\t"

  defp escape_atom_byte(b) when b >= 32 and b <= 126 do
    <<b>>
  end

  defp escape_atom_byte(b) do
    oct = Integer.to_string(b, 8) |> String.pad_leading(3, "0")
    "\\" <> oct
  end

  defp indent(text, spaces) do
    pad = String.duplicate(" ", spaces)

    text
    |> String.split("\n")
    |> Enum.map_join("\n", fn line ->
      if line == "", do: "", else: pad <> line
    end)
  end
end
