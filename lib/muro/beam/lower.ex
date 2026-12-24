defmodule Muro.Beam.Lower do
  @moduledoc """
  Lower a validated Core Erlang `gen_server` / `GenServer` module
  (`Muro.Beam.Reader`) into Muro terms (`Muro.Ast`), verify the resulting book
  with `Muro.Check.check_sig/2`, evaluate lowered transitions with
  `Muro.Check.normalize/3`, and print the lowered book as `.muro` source.
  """

  alias Muro.{Ast, Check, Parser, Print, Word}
  alias Muro.Beam.Reader

  @external_resource Path.join(__DIR__, "runtime.muro")
  @runtime_source File.read!(Path.join(__DIR__, "runtime.muro"))
  @runtime_key {__MODULE__, :runtime_book}

  @i64_half 9_223_372_036_854_775_808
  @i64_mod 18_446_744_073_709_551_616

  @bval_ctors [
    {"b_int", 1},
    {"b_atom", 1},
    {"b_nil", 0},
    {"b_cons", 2},
    {"b_tuple", 1},
    {"b_map", 1},
    {"b_kv", 3},
    {"b_err", 1}
  ]

  @bval_ty {:def, "BVal"}
  @bstep_ty {:def, "BStep"}
  @unit_ty :unit

  @doc "Default fuel for checking and normalizing lowered BEAM transitions."
  def default_fuel, do: 20_000

  @doc "The embedded Muro runtime source for BEAM values."
  def runtime_source, do: @runtime_source

  @doc "The parsed Muro runtime book (cached in `:persistent_term`)."
  def runtime_book do
    case :persistent_term.get(@runtime_key, :none) do
      :none ->
        case Parser.parse(@runtime_source) do
          {:ok, book} ->
            :persistent_term.put(@runtime_key, book)
            book

          {:error, msg} ->
            raise "beam runtime.muro parse failed: #{msg}"
        end

      book ->
        book
    end
  end

  @doc """
  Lower a validated Core Erlang module map (from `Muro.Beam.Reader`) into a
  checked Muro book and clause-location table.

  Options:
  - `:fuel` - fuel bound for `Muro.Check.check_sig/2` (default `#{20_000}`).
  - `:upgrade_target` - when `true`, lowers `default_code_change` if no
    user-defined `code_change/3` is present and refuses modules that do not
    export `code_change/3`.
  """
  def lower(mod_ir, opts \\ []) when is_map(mod_ir) do
    fuel = Keyword.get(opts, :fuel, default_fuel())
    upgrade_target? = Keyword.get(opts, :upgrade_target, false)

    cc_ir =
      Map.get(mod_ir, :code_change) ||
        if(upgrade_target?, do: Map.get(mod_ir, :default_code_change), else: nil)

    if upgrade_target? and (is_nil(cc_ir) or not Map.get(mod_ir, :code_change_exported?, false)) do
      {:error,
       "#{mod_ir.file}:1: #{Reader.format_module(mod_ir.module)}: upgrade target must export code_change/3"}
    else
      helper_defs = Enum.map(mod_ir.helpers, &lower_helper/1)
      init_def = lower_callback(mod_ir.init, "beam_init", 1)
      call_def = lower_callback(mod_ir.handle_call, "beam_handle_call", 2)
      cast_def = lower_callback(mod_ir.handle_cast, "beam_handle_cast", 2)

      cc_defs =
        if is_nil(cc_ir) do
          []
        else
          [lower_callback(cc_ir, "beam_code_change", 3)]
        end

      user_defs = helper_defs ++ [init_def, call_def, cast_def] ++ cc_defs
      named_book = runtime_book() ++ user_defs

      with :ok <- check_lowered_book(mod_ir, named_book, fuel),
           {:ok, db_book} <- Ast.book_to_db(named_book) do
        {:ok,
         %{
           module: mod_ir.module,
           file: mod_ir.file,
           input_format: Map.get(mod_ir, :input_format, :core_v1),
           input_ast: Map.get(mod_ir, :input_ast, :c_module),
           has_code_change?: not is_nil(cc_ir),
           code_change_exported?: Map.get(mod_ir, :code_change_exported?, false),
           named_book: named_book,
           user_defs: user_defs,
           db_book: db_book,
           clauses: build_clause_map(mod_ir, cc_ir)
         }}
      end
    end
  end

  @doc """
  Evaluate `beam_init(init_arg)` through `Muro.Check.normalize/3`.
  """
  def eval_init(lowered, init_arg, fuel \\ default_fuel()) do
    with {:ok, arg_db} <- encode_val(init_arg) do
      term = {:app, {:def, "beam_init"}, arg_db}
      eval_step(lowered, :init, term, fuel)
    end
  end

  @doc """
  Evaluate `beam_handle_call(req, state)` through `Muro.Check.normalize/3`.
  """
  def eval_call(lowered, req, state, fuel \\ default_fuel()) do
    with {:ok, req_db} <- encode_val(req),
         {:ok, state_db} <- encode_val(state) do
      term = {:app, {:app, {:def, "beam_handle_call"}, req_db}, state_db}
      eval_step(lowered, :handle_call, term, fuel)
    end
  end

  @doc """
  Evaluate `beam_handle_cast(msg, state)` through `Muro.Check.normalize/3`.
  """
  def eval_cast(lowered, msg, state, fuel \\ default_fuel()) do
    with {:ok, msg_db} <- encode_val(msg),
         {:ok, state_db} <- encode_val(state) do
      term = {:app, {:app, {:def, "beam_handle_cast"}, msg_db}, state_db}
      eval_step(lowered, :handle_cast, term, fuel)
    end
  end

  @doc """
  Evaluate `beam_code_change(old_vsn, state, extra)` through `Muro.Check.normalize/3`.
  """
  def eval_code_change(lowered, old_vsn, state, extra, fuel \\ default_fuel()) do
    if not Map.get(lowered, :has_code_change?, false) do
      {:error,
       "#{lowered.file}:1: #{Reader.format_module(lowered.module)}: upgrade target must export code_change/3"}
    else
      with {:ok, vsn_db} <- encode_val(old_vsn),
           {:ok, state_db} <- encode_val(state),
           {:ok, extra_db} <- encode_val(extra) do
        term =
          {:app, {:app, {:app, {:def, "beam_code_change"}, vsn_db}, state_db}, extra_db}

        eval_step(lowered, :code_change, term, fuel)
      end
    end
  end

  @doc """
  Format a lowered BEAM module as valid `.muro` source text.
  """
  def format_muro(lowered) when is_map(lowered) do
    header =
      [
        "-- Lowered from BEAM module #{Reader.format_module(lowered.module)} (#{lowered.file}) via Core Erlang (core_v1)",
        format_clause_comments(lowered.clauses),
        ""
      ]
      |> Enum.reject(&(&1 == nil))
      |> Enum.join("\n")

    defs_text = Enum.map_join(lowered.user_defs, "\n\n", &format_def/1)

    header <> "\n" <> String.trim_trailing(@runtime_source) <> "\n\n" <> defs_text <> "\n"
  end

  @doc """
  Encode a BEAM/Elixir data value in the supported subset into a de Bruijn
  `BVal` term for `Muro.Check.normalize/3`.
  """
  def encode_val(n) when is_integer(n) do
    if n >= -@i64_half and n < @i64_half do
      {:ok, {:app, {:def, "b_int"}, {:word, {:lit, :i64, Word.residue(:i64, n)}, []}}}
    else
      {:error, "integer #{n} is outside signed 64-bit range"}
    end
  end

  def encode_val(a) when is_atom(a) do
    {:ok, {:app, {:def, "b_atom"}, {:slit, Atom.to_string(a)}}}
  end

  def encode_val([]), do: {:ok, {:def, "b_nil"}}

  def encode_val([h | t]) do
    with {:ok, h_db} <- encode_val(h),
         {:ok, t_db} <- encode_val(t) do
      {:ok, {:app, {:app, {:def, "b_cons"}, h_db}, t_db}}
    end
  end

  def encode_val(tup) when is_tuple(tup) do
    with {:ok, list_db} <- encode_val(Tuple.to_list(tup)) do
      {:ok, {:app, {:def, "b_tuple"}, list_db}}
    end
  end

  def encode_val(map) when is_map(map) do
    entries =
      map
      |> Map.to_list()
      |> Enum.sort_by(fn {k, _v} -> k end, &erlang_term_le?/2)

    with {:ok, kv_db} <- encode_kv_list(entries) do
      {:ok, {:app, {:def, "b_map"}, kv_db}}
    end
  end

  def encode_val(other) do
    {:error, "unsupported BEAM value #{inspect(other)}"}
  end

  @doc """
  Decode a normalized de Bruijn `BVal` term back into an Elixir/BEAM value
  (or `{:beam_error, reason}` when the term reduced to `b_err`).
  """
  def decode_val({:app, {:def, "b_int"}, {:word, {:lit, :i64, r}, []}}) do
    {:ok, decode_i64(r)}
  end

  def decode_val({:app, {:def, "b_atom"}, {:slit, s}}) when is_binary(s) do
    {:ok, String.to_atom(s)}
  end

  def decode_val({:def, "b_nil"}), do: {:ok, []}

  def decode_val({:app, {:app, {:def, "b_cons"}, h}, t}) do
    with {:ok, hv} <- decode_val(h),
         {:ok, tv} <- decode_val(t) do
      {:ok, [hv | tv]}
    end
  end

  def decode_val({:app, {:def, "b_tuple"}, xs}) do
    with {:ok, list} <- decode_val(xs),
         true <- is_list(list) do
      {:ok, List.to_tuple(list)}
    else
      _ -> {:error, "malformed b_tuple value"}
    end
  end

  def decode_val({:app, {:def, "b_map"}, es}) do
    with {:ok, pairs} <- decode_kv(es) do
      {:ok, Map.new(pairs)}
    end
  end

  def decode_val({:app, {:def, "b_err"}, {:slit, msg}}) when is_binary(msg) do
    {:ok, {:beam_error, msg}}
  end

  def decode_val(other) do
    {:error, "unreduced or unexpected BVal term: #{Print.term(other)}"}
  end

  # -- Private: evaluation ----------------------------------------------------

  defp eval_step(lowered, callback, term, fuel) do
    case Check.normalize(lowered.db_book, term, fuel) do
      {:ok, {:app, {:app, {:def, "b_step"}, clause_nat}, val_db}} ->
        with {:ok, clause_idx} <- decode_nat(clause_nat),
             {:ok, val} <- decode_val(val_db) do
          clause_info = Map.get(lowered.clauses, {callback, clause_idx})
          {:ok, %{clause_index: clause_idx, clause: clause_info, value: val, raw_val: val_db}}
        end

      {:ok, other} ->
        {:error, "callback #{callback} did not normalize to a BStep: #{Print.term(other)}"}

      {:error, msg} ->
        {:error, "callback #{callback} evaluation failed: #{msg}"}
    end
  end

  defp decode_nat(:ze), do: {:ok, 0}
  defp decode_nat({:nat, n}) when is_integer(n) and n >= 0, do: {:ok, n}

  defp decode_nat({:su, t}) do
    with {:ok, n} <- decode_nat(t), do: {:ok, n + 1}
  end

  defp decode_nat(other), do: {:error, "expected Nat clause id, got #{Print.term(other)}"}

  defp decode_i64(r) when r < @i64_half, do: r
  defp decode_i64(r), do: r - @i64_mod

  defp encode_kv_list([]), do: {:ok, {:def, "b_nil"}}

  defp encode_kv_list([{k, v} | rest]) do
    with {:ok, k_db} <- encode_val(k),
         {:ok, v_db} <- encode_val(v),
         {:ok, r_db} <- encode_kv_list(rest) do
      {:ok, {:app, {:app, {:app, {:def, "b_kv"}, k_db}, v_db}, r_db}}
    end
  end

  defp decode_kv({:def, "b_nil"}), do: {:ok, []}

  defp decode_kv({:app, {:app, {:app, {:def, "b_kv"}, k}, v}, r}) do
    with {:ok, kv} <- decode_val(k),
         {:ok, vv} <- decode_val(v),
         {:ok, rv} <- decode_kv(r) do
      {:ok, [{kv, vv} | rv]}
    end
  end

  defp decode_kv(other), do: {:error, "malformed b_kv chain: #{Print.term(other)}"}

  defp erlang_term_le?(a, b), do: a <= b

  # -- Private: checking & clause table ---------------------------------------

  defp check_lowered_book(mod_ir, named_book, fuel) do
    case Check.check_sig(named_book, fuel: fuel) do
      :ok ->
        :ok

      {:error, msg} ->
        {:error,
         "#{mod_ir.file}:1: #{Reader.format_module(mod_ir.module)}: lowered Muro book failed type-check: #{msg}"}
    end
  end

  defp build_clause_map(mod_ir, cc_ir) do
    callbacks =
      [
        {:init, mod_ir.init},
        {:handle_call, mod_ir.handle_call},
        {:handle_cast, mod_ir.handle_cast}
      ] ++ if(is_nil(cc_ir), do: [], else: [{:code_change, cc_ir}])

    entries =
      for {cb, fn_ir} <- callbacks,
          clause <- fn_ir.clauses do
        {{cb, clause.index},
         %{
           module: mod_ir.module,
           callback: cb,
           arity: fn_ir.arity,
           clause_index: clause.index,
           file: clause.file,
           line: clause.line,
           col: clause.col
         }}
      end

    Map.new(entries)
  end

  # -- Private: lowering functions & callbacks --------------------------------

  defp lower_helper(fn_ir) do
    name = helper_def_name(fn_ir.name, fn_ir.arity)
    arg_vars = for i <- 0..(fn_ir.arity - 1)//1, do: "arg#{i}"
    init_env = Map.new(Enum.zip(fn_ir.params, arg_vars))

    {body, _ctr} =
      compile_clauses(
        fn_ir.clauses,
        arg_vars,
        init_env,
        @bval_ty,
        :helper,
        "function_clause",
        0
      )

    %{
      name: name,
      mode: :run,
      type: fun_type(arg_vars, @bval_ty),
      body: wrap_lams(arg_vars, body)
    }
  end

  defp lower_callback(fn_ir, def_name, lowered_arity) do
    arg_vars = for i <- 0..(lowered_arity - 1)//1, do: "arg#{i}"
    init_env = Map.new(Enum.zip(fn_ir.params, arg_vars))

    {body, _ctr} =
      compile_clauses(
        fn_ir.clauses,
        arg_vars,
        init_env,
        @bstep_ty,
        :callback,
        "function_clause",
        0
      )

    %{
      name: def_name,
      mode: :run,
      type: fun_type(arg_vars, @bstep_ty),
      body: wrap_lams(arg_vars, body)
    }
  end

  defp fun_type([], ret_ty), do: ret_ty

  defp fun_type([a | rest], ret_ty) do
    {:pi, :reuse, @bval_ty, a, fun_type(rest, ret_ty)}
  end

  defp wrap_lams([], body), do: body

  defp wrap_lams([a | rest], body) do
    {:lam, :reuse, @bval_ty, a, wrap_lams(rest, body)}
  end

  defp helper_def_name(name, arity) do
    "fn_" <> mangle_ident(Atom.to_string(name)) <> "_" <> Integer.to_string(arity)
  end

  defp mangle_ident(str) do
    str
    |> String.to_charlist()
    |> Enum.map_join(fn
      c when (c >= ?a and c <= ?z) or (c >= ?A and c <= ?Z) or (c >= ?0 and c <= ?9) or c == ?_ ->
        <<c>>

      c ->
        "_x" <> Integer.to_string(c, 16) <> "_"
    end)
  end

  # -- Private: clauses, patterns, guards -------------------------------------

  defp compile_clauses([], _arg_vars, _env, @bstep_ty, :callback, default_err, ctr) do
    {step_term(0, err_term(default_err)), ctr}
  end

  defp compile_clauses([], _arg_vars, _env, @bval_ty, _kind, default_err, ctr) do
    {err_term(default_err), ctr}
  end

  defp compile_clauses([clause | rest], arg_vars, env, ret_ty, kind, default_err, ctr) do
    if rest == [] and unconditional_var_clause?(clause) do
      env1 =
        Enum.zip(clause.patterns, arg_vars)
        |> Enum.reduce(env, fn {{:var, _, name}, scrut}, acc -> Map.put(acc, name, scrut) end)

      {body_tm, ctr1} = lower_expr(clause.body, env1, ctr)

      case kind do
        :callback -> {step_term(clause.index, body_tm), ctr1}
        _ -> {body_tm, ctr1}
      end
    else
      {fallback, ctr} =
        compile_clauses(rest, arg_vars, env, ret_ty, kind, default_err, ctr)

      {next_var, ctr} = fresh("next", ctr)
      next_ty = {:pi, :affine, @unit_ty, "_", ret_ty}
      try_fn = if ret_ty == @bstep_ty, do: "b_try_step", else: "b_try_val"

      {attempt, ctr} =
        compile_pat_list(
          clause.patterns,
          arg_vars,
          env,
          next_var,
          ret_ty,
          ctr,
          fn env1, ctr1 ->
            compile_guard(
              clause.guard,
              env1,
              next_var,
              ret_ty,
              ctr1,
              fn ctr2 ->
                {body_tm, ctr3} = lower_expr(clause.body, env1, ctr2)

                case kind do
                  :callback -> {step_term(clause.index, body_tm), ctr3}
                  _ -> {body_tm, ctr3}
                end
              end,
              fn err_tm ->
                case kind do
                  :callback -> step_term(clause.index, err_tm)
                  _ -> err_tm
                end
              end
            )
          end
        )

      term =
        app2(
          {:def, try_fn},
          {:lam, :affine, @unit_ty, "_u", fallback},
          {:lam, :reuse, next_ty, next_var, attempt}
        )

      {term, ctr}
    end
  end

  defp unconditional_var_clause?(%{patterns: pats, guard: {:atom, _, true}}) do
    Enum.all?(pats, &match?({:var, _, _}, &1))
  end

  defp unconditional_var_clause?(_), do: false

  defp compile_pat_list([], [], env, _next_var, _ret_ty, ctr, on_ok) do
    on_ok.(env, ctr)
  end

  defp compile_pat_list([p | ps], [v | vs], env, next_var, ret_ty, ctr, on_ok) do
    compile_pat(p, v, env, next_var, ret_ty, ctr, fn env1, ctr1 ->
      compile_pat_list(ps, vs, env1, next_var, ret_ty, ctr1, on_ok)
    end)
  end

  # In Core Erlang, every pattern variable introduces a fresh binding (shadowing
  # any outer binding); non-linear and pinned matches are already compiled into
  # `call 'erlang':'=:='` guards.
  defp compile_pat({:var, _, name}, scrut, env, _next_var, _ret_ty, ctr, on_ok) do
    on_ok.(Map.put(env, name, scrut), ctr)
  end

  defp compile_pat({:alias, _, v_pat, inner_pat}, scrut, env, next_var, ret_ty, ctr, on_ok) do
    compile_pat(v_pat, scrut, env, next_var, ret_ty, ctr, fn env1, ctr1 ->
      compile_pat(inner_pat, scrut, env1, next_var, ret_ty, ctr1, on_ok)
    end)
  end

  defp compile_pat({:integer, _, n}, scrut, env, next_var, ret_ty, ctr, on_ok) do
    {ok_tm, ctr1} = on_ok.(env, ctr)
    cond_tm = app2({:def, "b_eq"}, {:var, scrut}, int_term(n))
    {match_wbool(cond_tm, ret_ty, ok_tm, call_next(next_var)), ctr1}
  end

  defp compile_pat({:atom, _, a}, scrut, env, next_var, ret_ty, ctr, on_ok) do
    {ok_tm, ctr1} = on_ok.(env, ctr)
    cond_tm = app2({:def, "b_eq"}, {:var, scrut}, atom_term(a))
    {match_wbool(cond_tm, ret_ty, ok_tm, call_next(next_var)), ctr1}
  end

  defp compile_pat({nil, _}, scrut, env, next_var, ret_ty, ctr, on_ok) do
    {ok_tm, ctr1} = on_ok.(env, ctr)
    {match_bval_one({:var, scrut}, ret_ty, "b_nil", [], ok_tm, call_next(next_var)), ctr1}
  end

  defp compile_pat({:cons, _, hd_pat, tl_pat}, scrut, env, next_var, ret_ty, ctr, on_ok) do
    {h_var, ctr} = fresh("h", ctr)
    {t_var, ctr} = fresh("t", ctr)

    {inner, ctr} =
      compile_pat(hd_pat, h_var, env, next_var, ret_ty, ctr, fn env1, ctr1 ->
        compile_pat(tl_pat, t_var, env1, next_var, ret_ty, ctr1, on_ok)
      end)

    {match_bval_one({:var, scrut}, ret_ty, "b_cons", [h_var, t_var], inner, call_next(next_var)),
     ctr}
  end

  defp compile_pat({:tuple, _, elem_pats}, scrut, env, next_var, ret_ty, ctr, on_ok) do
    {xs_var, ctr} = fresh("xs", ctr)

    {inner, ctr} =
      compile_tuple_elems(elem_pats, xs_var, env, next_var, ret_ty, ctr, on_ok)

    {match_bval_one({:var, scrut}, ret_ty, "b_tuple", [xs_var], inner, call_next(next_var)), ctr}
  end

  defp compile_pat({:map, _, fields}, scrut, env, next_var, ret_ty, ctr, on_ok) do
    {es_var, ctr} = fresh("es", ctr)

    {inner, ctr} =
      compile_map_fields(fields, es_var, env, next_var, ret_ty, ctr, on_ok)

    {match_bval_one({:var, scrut}, ret_ty, "b_map", [es_var], inner, call_next(next_var)), ctr}
  end

  defp compile_tuple_elems([], xs_var, env, next_var, ret_ty, ctr, on_ok) do
    {ok_tm, ctr1} = on_ok.(env, ctr)
    {match_bval_one({:var, xs_var}, ret_ty, "b_nil", [], ok_tm, call_next(next_var)), ctr1}
  end

  defp compile_tuple_elems([p | ps], xs_var, env, next_var, ret_ty, ctr, on_ok) do
    {e_var, ctr} = fresh("e", ctr)
    {r_var, ctr} = fresh("r", ctr)

    {inner, ctr} =
      compile_pat(p, e_var, env, next_var, ret_ty, ctr, fn env1, ctr1 ->
        compile_tuple_elems(ps, r_var, env1, next_var, ret_ty, ctr1, on_ok)
      end)

    {match_bval_one(
       {:var, xs_var},
       ret_ty,
       "b_cons",
       [e_var, r_var],
       inner,
       call_next(next_var)
     ), ctr}
  end

  defp compile_map_fields([], _es_var, env, _next_var, _ret_ty, ctr, on_ok) do
    on_ok.(env, ctr)
  end

  defp compile_map_fields(
         [{:map_field_exact, _, key_lit, val_pat} | rest],
         es_var,
         env,
         next_var,
         ret_ty,
         ctr,
         on_ok
       ) do
    {key_tm, ctr} = lower_expr(key_lit, env, ctr)
    {v_var, ctr} = fresh("mv", ctr)

    {inner, ctr} =
      compile_pat(val_pat, v_var, env, next_var, ret_ty, ctr, fn env1, ctr1 ->
        compile_map_fields(rest, es_var, env1, next_var, ret_ty, ctr1, on_ok)
      end)

    lookup = app2({:def, "b_kv_find"}, {:var, es_var}, key_tm)

    term =
      {:mdata, lookup, "_", ret_ty,
       [
         {"b_none", [], call_next(next_var)},
         {"b_some", [v_var], inner}
       ]}

    {term, ctr}
  end

  defp compile_guard({:atom, _, true}, _env, _next_var, _ret_ty, ctr, on_ok, _on_err) do
    on_ok.(ctr)
  end

  # `b_is_true` yields `b_pass`, `b_fail`, or `b_abort` of an overflow message.
  # The match result has `ret_ty` (BVal or BStep). It is not wrapped in `b_bind`,
  # which can only return BVal.
  defp compile_guard(guard, env, next_var, ret_ty, ctr, on_ok, on_err) do
    {guard_val, ctr} = lower_expr(guard, env, ctr)
    classified = app1({:def, "b_is_true"}, guard_val)
    {e_var, ctr} = fresh("ge", ctr)
    {ok_tm, ctr} = on_ok.(ctr)
    err_val = app1({:def, "b_err"}, {:var, e_var})

    decision =
      {:mdata, classified, "_", ret_ty,
       [
         {"b_pass", [], ok_tm},
         {"b_fail", [], call_next(next_var)},
         {"b_abort", [e_var], on_err.(err_val)}
       ]}

    {decision, ctr}
  end

  # -- Private: Core Erlang expressions ---------------------------------------

  defp lower_expr({:var, _, name}, env, ctr) do
    case Map.fetch(env, name) do
      {:ok, mvar} -> {{:var, mvar}, ctr}
      :error -> {err_term("unbound_var_#{name}"), ctr}
    end
  end

  defp lower_expr({:integer, _, n}, _env, ctr), do: {int_term(n), ctr}
  defp lower_expr({:atom, _, a}, _env, ctr), do: {atom_term(a), ctr}
  defp lower_expr({nil, _}, _env, ctr), do: {{:def, "b_nil"}, ctr}
  defp lower_expr({:runtime_err, _, msg}, _env, ctr), do: {err_term(msg), ctr}

  defp lower_expr({:values, _, []}, _env, ctr), do: {{:def, "b_nil"}, ctr}
  defp lower_expr({:values, _, [single]}, env, ctr), do: lower_expr(single, env, ctr)

  defp lower_expr({:values, _, elems}, env, ctr) do
    {list_tm, ctr} = lower_list_spine(elems, env, ctr)
    {app1({:def, "b_mk_tuple"}, list_tm), ctr}
  end

  defp lower_expr({:cons, _, h, t}, env, ctr) do
    {h_tm, ctr} = lower_expr(h, env, ctr)
    {t_tm, ctr} = lower_expr(t, env, ctr)
    {app2({:def, "b_mk_cons"}, h_tm, t_tm), ctr}
  end

  defp lower_expr({:tuple, _, elems}, env, ctr) do
    {list_tm, ctr} = lower_list_spine(elems, env, ctr)
    {app1({:def, "b_mk_tuple"}, list_tm), ctr}
  end

  defp lower_expr({:map, _, fields}, env, ctr) do
    lower_map_updates(app1({:def, "b_map"}, {:def, "b_nil"}), fields, env, ctr)
  end

  defp lower_expr({:map, _, base, fields}, env, ctr) do
    {base_tm, ctr} = lower_expr(base, env, ctr)
    lower_map_updates(base_tm, fields, env, ctr)
  end

  defp lower_expr({:let, _, [v], {:var, _, src}, body}, env, ctr) do
    case Map.fetch(env, src) do
      {:ok, mvar} ->
        lower_expr(body, Map.put(env, v, mvar), ctr)

      :error ->
        {arg_tm, ctr} = {err_term("unbound_var_#{src}"), ctr}
        {mvar, ctr} = fresh("let", ctr)
        {body_tm, ctr} = lower_expr(body, Map.put(env, v, mvar), ctr)
        {bind_val(arg_tm, mvar, body_tm), ctr}
    end
  end

  defp lower_expr({:let, _, [v], arg, body}, env, ctr) do
    {arg_tm, ctr} = lower_expr(arg, env, ctr)
    {mvar, ctr} = fresh("let", ctr)
    {body_tm, ctr} = lower_expr(body, Map.put(env, v, mvar), ctr)
    {bind_val(arg_tm, mvar, body_tm), ctr}
  end

  defp lower_expr({:let, _, [], arg, body}, env, ctr) do
    {arg_tm, ctr} = lower_expr(arg, env, ctr)
    {unused, ctr} = fresh("let0", ctr)
    {body_tm, ctr} = lower_expr(body, env, ctr)
    {bind_val(arg_tm, unused, body_tm), ctr}
  end

  defp lower_expr({:let, loc, vars, arg, body}, env, ctr) when length(vars) >= 2 do
    {arg_tm, ctr} = lower_expr(arg, env, ctr)
    {pack_var, ctr} = fresh("mv", ctr)
    {fail_k, ctr} = fresh("mvf", ctr)
    fail_ty = {:pi, :affine, @unit_ty, "_", @bval_ty}

    tuple_pat = {:tuple, loc, Enum.map(vars, &{:var, loc, &1})}

    {cont_tm, ctr} =
      compile_pat(tuple_pat, pack_var, env, fail_k, @bval_ty, ctr, fn env1, ctr1 ->
        lower_expr(body, env1, ctr1)
      end)

    wrapped =
      app2(
        {:def, "b_try_val"},
        {:lam, :affine, @unit_ty, "_u", err_term("badmatch")},
        {:lam, :reuse, fail_ty, fail_k, cont_tm}
      )

    {bind_val(arg_tm, pack_var, wrapped), ctr}
  end

  defp lower_expr({:seq, _, e1, e2}, env, ctr) do
    {e1_tm, ctr} = lower_expr(e1, env, ctr)
    {unused, ctr} = fresh("seq", ctr)
    {e2_tm, ctr} = lower_expr(e2, env, ctr)
    {bind_val(e1_tm, unused, e2_tm), ctr}
  end

  defp lower_expr({:try_guard, _, inner}, env, ctr) do
    {inner_tm, ctr} = lower_expr(inner, env, ctr)
    {app1({:def, "b_catch_false"}, inner_tm), ctr}
  end

  defp lower_expr({:case, _, scruts, clauses}, env, ctr) do
    default_err = if scruts == [], do: "if_clause", else: "case_clause"

    bind_scruts(scruts, env, [], ctr, fn scrut_vars, ctr1 ->
      compile_clauses(clauses, scrut_vars, env, @bval_ty, :expr, default_err, ctr1)
    end)
  end

  defp lower_expr({:local_call, _, name, args}, env, ctr) do
    {arg_tms, ctr} = lower_expr_list(args, env, ctr)
    call_strict(helper_def_name(name, length(args)), arg_tms, ctr)
  end

  defp lower_expr({:bif_call, _, :erlang, fun, args}, env, ctr) do
    lower_erlang_bif(fun, args, env, ctr)
  end

  defp lower_expr({:bif_call, _, :maps, fun, args}, env, ctr) do
    lower_maps_bif(fun, args, env, ctr)
  end

  defp lower_expr({:bif_call, _, Map, fun, args}, env, ctr) do
    lower_elixir_map_bif(fun, args, env, ctr)
  end

  defp bind_scruts([], _env, acc, ctr, finish) do
    finish.(Enum.reverse(acc), ctr)
  end

  defp bind_scruts([{:var, _, name} | rest], env, acc, ctr, finish) do
    case Map.fetch(env, name) do
      {:ok, mvar} ->
        bind_scruts(rest, env, [mvar | acc], ctr, finish)

      :error ->
        {s_var, ctr} = fresh("cs", ctr)
        {body, ctr} = bind_scruts(rest, env, [s_var | acc], ctr, finish)
        {bind_val(err_term("unbound_var_#{name}"), s_var, body), ctr}
    end
  end

  defp bind_scruts([scrut | rest], env, acc, ctr, finish) do
    {scrut_tm, ctr} = lower_expr(scrut, env, ctr)
    {s_var, ctr} = fresh("cs", ctr)
    {body, ctr} = bind_scruts(rest, env, [s_var | acc], ctr, finish)
    {bind_val(scrut_tm, s_var, body), ctr}
  end

  defp lower_erlang_bif(:+, [a], env, ctr), do: lower_unop("b_pos", a, env, ctr)
  defp lower_erlang_bif(:-, [a], env, ctr), do: lower_unop("b_neg", a, env, ctr)
  defp lower_erlang_bif(:not, [a], env, ctr), do: lower_unop("b_not", a, env, ctr)
  defp lower_erlang_bif(:abs, [a], env, ctr), do: lower_unop("b_abs", a, env, ctr)
  defp lower_erlang_bif(:+, [a, b], env, ctr), do: lower_binop("b_add", a, b, env, ctr)
  defp lower_erlang_bif(:-, [a, b], env, ctr), do: lower_binop("b_sub", a, b, env, ctr)
  defp lower_erlang_bif(:*, [a, b], env, ctr), do: lower_binop("b_mul", a, b, env, ctr)
  defp lower_erlang_bif(:div, [a, b], env, ctr), do: lower_binop("b_div", a, b, env, ctr)
  defp lower_erlang_bif(:rem, [a, b], env, ctr), do: lower_binop("b_rem", a, b, env, ctr)
  defp lower_erlang_bif(:min, [a, b], env, ctr), do: lower_binop("b_min", a, b, env, ctr)
  defp lower_erlang_bif(:max, [a, b], env, ctr), do: lower_binop("b_max", a, b, env, ctr)
  defp lower_erlang_bif(:and, [a, b], env, ctr), do: lower_binop("b_and", a, b, env, ctr)
  defp lower_erlang_bif(:or, [a, b], env, ctr), do: lower_binop("b_or", a, b, env, ctr)
  defp lower_erlang_bif(:xor, [a, b], env, ctr), do: lower_binop("b_xor", a, b, env, ctr)
  defp lower_erlang_bif(:==, [a, b], env, ctr), do: lower_binop("b_op_eq", a, b, env, ctr)
  defp lower_erlang_bif(:"=:=", [a, b], env, ctr), do: lower_binop("b_op_eq", a, b, env, ctr)
  defp lower_erlang_bif(:"/=", [a, b], env, ctr), do: lower_binop("b_op_neq", a, b, env, ctr)
  defp lower_erlang_bif(:"=/=", [a, b], env, ctr), do: lower_binop("b_op_neq", a, b, env, ctr)
  defp lower_erlang_bif(:<, [a, b], env, ctr), do: lower_binop("b_op_lt", a, b, env, ctr)
  defp lower_erlang_bif(:"=<", [a, b], env, ctr), do: lower_binop("b_op_le", a, b, env, ctr)
  defp lower_erlang_bif(:>, [a, b], env, ctr), do: lower_binop("b_op_gt", a, b, env, ctr)
  defp lower_erlang_bif(:>=, [a, b], env, ctr), do: lower_binop("b_op_ge", a, b, env, ctr)
  defp lower_erlang_bif(:is_integer, [a], env, ctr), do: lower_unop("b_is_int", a, env, ctr)
  defp lower_erlang_bif(:is_number, [a], env, ctr), do: lower_unop("b_is_int", a, env, ctr)
  defp lower_erlang_bif(:is_atom, [a], env, ctr), do: lower_unop("b_is_atom", a, env, ctr)
  defp lower_erlang_bif(:is_boolean, [a], env, ctr), do: lower_unop("b_is_bool", a, env, ctr)
  defp lower_erlang_bif(:is_tuple, [a], env, ctr), do: lower_unop("b_is_tuple", a, env, ctr)

  defp lower_erlang_bif(:is_record, [t, tag], env, ctr),
    do: lower_binop("b_is_record2", t, tag, env, ctr)

  defp lower_erlang_bif(:is_record, [t, tag, size], env, ctr),
    do: lower_triop("b_is_record3", t, tag, size, env, ctr)

  defp lower_erlang_bif(:is_list, [a], env, ctr), do: lower_unop("b_is_list", a, env, ctr)
  defp lower_erlang_bif(:is_map, [a], env, ctr), do: lower_unop("b_is_map", a, env, ctr)
  defp lower_erlang_bif(:tuple_size, [a], env, ctr), do: lower_unop("b_tuple_size", a, env, ctr)
  defp lower_erlang_bif(:length, [a], env, ctr), do: lower_unop("b_length", a, env, ctr)
  defp lower_erlang_bif(:hd, [a], env, ctr), do: lower_unop("b_hd", a, env, ctr)
  defp lower_erlang_bif(:tl, [a], env, ctr), do: lower_unop("b_tl", a, env, ctr)
  defp lower_erlang_bif(:map_size, [a], env, ctr), do: lower_unop("b_map_size", a, env, ctr)
  defp lower_erlang_bif(:element, [i, t], env, ctr), do: lower_binop("b_element", i, t, env, ctr)

  defp lower_erlang_bif(:setelement, [i, t, v], env, ctr) do
    lower_triop("b_setelement", i, t, v, env, ctr)
  end

  defp lower_erlang_bif(:is_map_key, [k, m], env, ctr),
    do: lower_binop("b_map_is_key", k, m, env, ctr)

  defp lower_erlang_bif(:map_get, [k, m], env, ctr),
    do: lower_binop("b_map_get2", k, m, env, ctr)

  defp lower_maps_bif(:get, [k, m], env, ctr), do: lower_binop("b_map_get2", k, m, env, ctr)
  defp lower_maps_bif(:get, [k, m, d], env, ctr), do: lower_triop("b_map_get3", k, m, d, env, ctr)
  defp lower_maps_bif(:put, [k, v, m], env, ctr), do: lower_triop("b_map_put", k, v, m, env, ctr)
  defp lower_maps_bif(:is_key, [k, m], env, ctr), do: lower_binop("b_map_is_key", k, m, env, ctr)
  defp lower_maps_bif(:remove, [k, m], env, ctr), do: lower_binop("b_map_remove", k, m, env, ctr)
  defp lower_maps_bif(:size, [m], env, ctr), do: lower_unop("b_map_size", m, env, ctr)

  # Elixir Map module takes map as its first argument.
  defp lower_elixir_map_bif(:get, [m, k], env, ctr) do
    lower_triop("b_map_get3", k, m, {:atom, 0, nil}, env, ctr)
  end

  defp lower_elixir_map_bif(:get, [m, k, d], env, ctr) do
    lower_triop("b_map_get3", k, m, d, env, ctr)
  end

  defp lower_elixir_map_bif(:put, [m, k, v], env, ctr) do
    lower_triop("b_map_put", k, v, m, env, ctr)
  end

  defp lower_elixir_map_bif(:has_key?, [m, k], env, ctr) do
    lower_binop("b_map_is_key", k, m, env, ctr)
  end

  defp lower_elixir_map_bif(:delete, [m, k], env, ctr) do
    lower_binop("b_map_remove", k, m, env, ctr)
  end

  defp lower_unop(fn_name, a, env, ctr) do
    {a_tm, ctr} = lower_expr(a, env, ctr)
    {app1({:def, fn_name}, a_tm), ctr}
  end

  defp lower_binop(fn_name, a, b, env, ctr) do
    {a_tm, ctr} = lower_expr(a, env, ctr)
    {b_tm, ctr} = lower_expr(b, env, ctr)
    {app2({:def, fn_name}, a_tm, b_tm), ctr}
  end

  defp lower_triop(fn_name, a, b, c, env, ctr) do
    {a_tm, ctr} = lower_expr(a, env, ctr)
    {b_tm, ctr} = lower_expr(b, env, ctr)
    {c_tm, ctr} = lower_expr(c, env, ctr)
    {app3({:def, fn_name}, a_tm, b_tm, c_tm), ctr}
  end

  defp lower_expr_list(exprs, env, ctr) do
    Enum.map_reduce(exprs, ctr, fn e, c -> lower_expr(e, env, c) end)
  end

  defp lower_list_spine([], _env, ctr), do: {{:def, "b_nil"}, ctr}

  defp lower_list_spine([e | rest], env, ctr) do
    {h_tm, ctr} = lower_expr(e, env, ctr)
    {t_tm, ctr} = lower_list_spine(rest, env, ctr)
    {app2({:def, "b_mk_cons"}, h_tm, t_tm), ctr}
  end

  defp lower_map_updates(map_tm, [], _env, ctr), do: {map_tm, ctr}

  defp lower_map_updates(map_tm, [{tag, _, k, v} | rest], env, ctr) do
    {k_tm, ctr} = lower_expr(k, env, ctr)
    {v_tm, ctr} = lower_expr(v, env, ctr)
    helper = if tag == :map_field_exact, do: "b_map_update_exact", else: "b_map_put"
    updated = app3({:def, helper}, k_tm, v_tm, map_tm)
    lower_map_updates(updated, rest, env, ctr)
  end

  # For local calls, pass arguments that are already variables directly (so Muro's
  # structural recursion checker sees smaller variables), and strictly evaluate
  # non-variable arguments via b_bind to propagate b_err left-to-right.
  defp call_strict(def_name, arg_tms, ctr) do
    bind_non_var_args(arg_tms, [], ctr, fn final_args ->
      Enum.reduce(final_args, {:def, def_name}, fn a, f -> {:app, f, a} end)
    end)
  end

  defp bind_non_var_args([], acc, ctr, finish) do
    {finish.(Enum.reverse(acc)), ctr}
  end

  defp bind_non_var_args([{:var, _} = v | rest], acc, ctr, finish) do
    bind_non_var_args(rest, [v | acc], ctr, finish)
  end

  defp bind_non_var_args([arg | rest], acc, ctr, finish) do
    {av, ctr} = fresh("ca", ctr)
    {inner, ctr} = bind_non_var_args(rest, [{:var, av} | acc], ctr, finish)
    {bind_val(arg, av, inner), ctr}
  end

  # -- Private: Muro AST builders ---------------------------------------------

  defp int_term(n) do
    res = Word.residue(:i64, n)
    app1({:def, "b_int"}, {:word, {:of, :i64}, [{:nat, res}]})
  end

  defp atom_term(a), do: app1({:def, "b_atom"}, {:slit, Atom.to_string(a)})
  defp err_term(msg), do: app1({:def, "b_err"}, {:slit, msg})
  defp step_term(idx, val), do: app2({:def, "b_step"}, {:nat, idx}, val)
  defp call_next(next_var), do: {:app, {:var, next_var}, :one}

  defp bind_val(val_tm, var_name, body_tm) do
    app2({:def, "b_bind"}, val_tm, {:lam, :reuse, @bval_ty, var_name, body_tm})
  end

  defp match_wbool(cond_tm, ret_ty, true_tm, false_tm) do
    {:mwbool, cond_tm, "_", ret_ty, [{"wtrue", [], true_tm}, {"wfalse", [], false_tm}]}
  end

  defp match_bval_one(scrut_tm, ret_ty, hit_ctor, hit_binders, hit_tm, miss_tm) do
    branches =
      Enum.map(@bval_ctors, fn {cname, ar} ->
        if cname == hit_ctor do
          {cname, hit_binders, hit_tm}
        else
          {cname, List.duplicate("_", ar), miss_tm}
        end
      end)

    {:mdata, scrut_tm, "_", ret_ty, branches}
  end

  defp app1(f, a), do: {:app, f, a}
  defp app2(f, a, b), do: {:app, {:app, f, a}, b}
  defp app3(f, a, b, c), do: {:app, {:app, {:app, f, a}, b}, c}

  defp fresh(prefix, ctr), do: {"v_#{prefix}_#{ctr}", ctr + 1}

  # -- Private: surface Muro formatter for --print-muro -----------------------

  defp format_clause_comments(clauses) do
    clauses
    |> Enum.sort_by(fn {{cb, idx}, _} -> {cb_order(cb), idx} end)
    |> Enum.map_join("\n", fn {{cb, idx}, info} ->
      "-- #{cb}/#{info.arity} clause #{idx}: #{info.file}:#{info.line}"
    end)
  end

  defp cb_order(:init), do: 0
  defp cb_order(:handle_call), do: 1
  defp cb_order(:handle_cast), do: 2
  defp cb_order(:code_change), do: 3

  defp format_def(%{name: name, mode: mode, type: ty, body: body}) do
    "def #{name} : #{mode} #{fmt_named(ty, :none)} :=\n  #{fmt_named(body, :none)}"
  end

  defp fmt_named(:typ, _), do: "Type"
  defp fmt_named(:nat, _), do: "Nat"
  defp fmt_named(:ze, _), do: "0"
  defp fmt_named({:nat, n}, _), do: Integer.to_string(n)
  defp fmt_named(:unit, _), do: "Unit"
  defp fmt_named(:one, _), do: "tt"
  defp fmt_named(:empty, _), do: "Empty"
  defp fmt_named(:string, _), do: "String"
  defp fmt_named({:slit, bin}, _), do: Print.quote_string(bin)
  defp fmt_named(:i64, _), do: "I64"
  defp fmt_named({:var, x}, _), do: x
  defp fmt_named({:def, n}, _), do: n

  defp fmt_named({:word, :bool, []}, _), do: "WBool"
  defp fmt_named({:word, true, []}, _), do: "wtrue"
  defp fmt_named({:word, false, []}, _), do: "wfalse"

  defp fmt_named({:word, {:of, :i64}, [arg]}, prec) do
    wrap(prec, :app, "toI64 #{fmt_named(arg, :app)}")
  end

  defp fmt_named({:pi, q, a, x, b}, prec) do
    wrap(
      prec,
      :arrow,
      "Π (#{qty_mark(q)}#{x} : #{fmt_named(a, :none)}) → #{fmt_named(b, :arrow)}"
    )
  end

  defp fmt_named({:lam, q, a, x, body}, prec) do
    wrap(
      prec,
      :arrow,
      "λ (#{qty_mark(q)}#{x} : #{fmt_named(a, :none)}) → #{fmt_named(body, :arrow)}"
    )
  end

  defp fmt_named({:app, f, a}, prec) do
    {h, args} = spine_named(f, [a])
    printed = Enum.map_join([h | args], " ", &fmt_named(&1, :app))
    wrap(prec, :app, printed)
  end

  defp fmt_named({tag, e, x, p, bs}, prec) when tag in [:mdata, :mwbool, :mopt] do
    arms =
      Enum.map_join(bs, " ", fn {cname, binders, body} ->
        bstr = if binders == [], do: "", else: " " <> Enum.join(binders, " ")
        "| #{cname}#{bstr} => #{fmt_named(body, :arm)}"
      end)

    motive = "(λ #{x} → #{fmt_named(p, :none)})"
    text = "match #{fmt_named(e, :app)} motive #{motive} #{arms}"
    wrap(prec, :match, text)
  end

  defp spine_named({:app, f, a}, acc), do: spine_named(f, [a | acc])
  defp spine_named(h, acc), do: {h, acc}

  defp qty_mark(:reuse), do: "+ "
  defp qty_mark(:erased), do: "- "
  defp qty_mark(:linear), do: "%1 "
  defp qty_mark(_), do: ""

  defp wrap(:none, _, s), do: s
  defp wrap(:arm, :match, s), do: "(#{s})"
  defp wrap(:arm, _, s), do: s
  defp wrap(:arrow, :arrow, s), do: s
  defp wrap(:arrow, :app, s), do: s
  defp wrap(:arrow, :match, s), do: "(#{s})"
  defp wrap(:app, _, s), do: "(#{s})"
  defp wrap(_, _, s), do: "(#{s})"
end
