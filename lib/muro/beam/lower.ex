defmodule Muro.Beam.Lower do
  @moduledoc """
  Lower a validated BEAM `gen_server` / `GenServer` module (`Muro.Beam.Reader`)
  into Muro terms (`Muro.Ast`), verify the resulting book with
  `Muro.Check.check_sig/2`, evaluate lowered transitions with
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
  Lower a validated BEAM module map (from `Muro.Beam.Reader`) into a checked
  Muro book and clause-location table.

  Options:
  - `:fuel` - fuel bound for `Muro.Check.check_sig/2` (default `#{20_000}`).
  """
  def lower(mod_ir, opts \\ []) when is_map(mod_ir) do
    fuel = Keyword.get(opts, :fuel, default_fuel())

    helper_defs = Enum.map(mod_ir.helpers, &lower_helper/1)
    init_def = lower_callback(mod_ir.init, "beam_init", 1)
    call_def = lower_callback(mod_ir.handle_call, "beam_handle_call", 2)
    cast_def = lower_callback(mod_ir.handle_cast, "beam_handle_cast", 2)

    user_defs = helper_defs ++ [init_def, call_def, cast_def]
    named_book = runtime_book() ++ user_defs

    with :ok <- check_lowered_book(mod_ir, named_book, fuel),
         {:ok, db_book} <- Ast.book_to_db(named_book) do
      {:ok,
       %{
         module: mod_ir.module,
         file: mod_ir.file,
         named_book: named_book,
         user_defs: user_defs,
         db_book: db_book,
         clauses: build_clause_map(mod_ir)
       }}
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
  Format a lowered BEAM module as valid `.muro` source text.
  """
  def format_muro(lowered) when is_map(lowered) do
    header =
      [
        "-- Lowered from BEAM module #{Reader.format_module(lowered.module)} (#{lowered.file})",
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

  defp build_clause_map(mod_ir) do
    entries =
      for {cb, fn_ir} <- [
            {:init, mod_ir.init},
            {:handle_call, mod_ir.handle_call},
            {:handle_cast, mod_ir.handle_cast}
          ],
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

    {body, _ctr} =
      compile_clauses(
        fn_ir.clauses,
        arg_vars,
        %{},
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

    {body, _ctr} =
      compile_clauses(
        fn_ir.clauses,
        arg_vars,
        %{},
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
          compile_guard_seq(clause.guards, env1, next_var, ret_ty, ctr1, fn ctr2 ->
            {body_tm, ctr3} = lower_seq(clause.body, env1, ctr2)

            case kind do
              :callback -> {step_term(clause.index, body_tm), ctr3}
              _ -> {body_tm, ctr3}
            end
          end)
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

  defp compile_pat_list([], [], env, _next_var, _ret_ty, ctr, on_ok) do
    on_ok.(env, ctr)
  end

  defp compile_pat_list([p | ps], [v | vs], env, next_var, ret_ty, ctr, on_ok) do
    compile_pat(p, v, env, next_var, ret_ty, ctr, fn env1, ctr1 ->
      compile_pat_list(ps, vs, env1, next_var, ret_ty, ctr1, on_ok)
    end)
  end

  defp compile_pat({:var, _, :_}, _scrut, env, _next_var, _ret_ty, ctr, on_ok) do
    on_ok.(env, ctr)
  end

  defp compile_pat({:var, _, name}, scrut, env, next_var, ret_ty, ctr, on_ok) do
    case Map.fetch(env, name) do
      {:ok, existing} ->
        {ok_tm, ctr1} = on_ok.(env, ctr)
        cond_tm = app2({:def, "b_eq"}, {:var, scrut}, {:var, existing})
        {match_wbool(cond_tm, ret_ty, ok_tm, call_next(next_var)), ctr1}

      :error ->
        on_ok.(Map.put(env, name, scrut), ctr)
    end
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

  defp compile_pat({:match, _, p1, p2}, scrut, env, next_var, ret_ty, ctr, on_ok) do
    compile_pat(p1, scrut, env, next_var, ret_ty, ctr, fn env1, ctr1 ->
      compile_pat(p2, scrut, env1, next_var, ret_ty, ctr1, on_ok)
    end)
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

  defp compile_guard_seq([], _env, _next_var, _ret_ty, ctr, on_ok) do
    on_ok.(ctr)
  end

  defp compile_guard_seq(guards, env, next_var, ret_ty, ctr, on_ok) do
    {guard_wbool, ctr} = lower_guard_seq(guards, env, ctr)
    {ok_tm, ctr} = on_ok.(ctr)
    {match_wbool(guard_wbool, ret_ty, ok_tm, call_next(next_var)), ctr}
  end

  defp lower_guard_seq([], _env, ctr), do: {{:word, false, []}, ctr}

  defp lower_guard_seq([conj | rest], env, ctr) do
    {c_tm, ctr} = lower_guard_conj(conj, env, ctr)

    case rest do
      [] ->
        {c_tm, ctr}

      _ ->
        {r_tm, ctr} = lower_guard_seq(rest, env, ctr)
        {match_wbool(c_tm, {:word, :bool, []}, {:word, true, []}, r_tm), ctr}
    end
  end

  defp lower_guard_conj([], _env, ctr), do: {{:word, true, []}, ctr}

  defp lower_guard_conj([g | rest], env, ctr) do
    {g_val, ctr} = lower_expr(g, env, ctr)
    g_bool = app1({:def, "b_is_true"}, g_val)

    case rest do
      [] ->
        {g_bool, ctr}

      _ ->
        {r_tm, ctr} = lower_guard_conj(rest, env, ctr)
        {match_wbool(g_bool, {:word, :bool, []}, r_tm, {:word, false, []}), ctr}
    end
  end

  # -- Private: expressions & sequences ---------------------------------------

  defp lower_seq([last], env, ctr) do
    lower_expr(last, env, ctr)
  end

  defp lower_seq([{:block, _, inner} | rest], env, ctr) do
    lower_seq(inner ++ rest, env, ctr)
  end

  defp lower_seq([{:match, _, pat, rhs} | rest], env, ctr) do
    {rhs_tm, ctr} = lower_expr(rhs, env, ctr)
    {tmp, ctr} = fresh("m", ctr)
    {fail_k, ctr} = fresh("bm", ctr)
    fail_ty = {:pi, :affine, @unit_ty, "_", @bval_ty}

    {body_tm, ctr} =
      compile_pat(pat, tmp, env, fail_k, @bval_ty, ctr, fn env1, ctr1 ->
        lower_seq(rest, env1, ctr1)
      end)

    wrapped =
      app2(
        {:def, "b_try_val"},
        {:lam, :affine, @unit_ty, "_u", err_term("badmatch")},
        {:lam, :reuse, fail_ty, fail_k, body_tm}
      )

    {bind_val(rhs_tm, tmp, wrapped), ctr}
  end

  defp lower_seq([expr | rest], env, ctr) do
    exported = exported_new_vars(expr, env, rest)

    if exported == [] do
      {e_tm, ctr} = lower_expr(expr, env, ctr)
      {unused, ctr} = fresh("seq", ctr)
      {r_tm, ctr} = lower_seq(rest, env, ctr)
      {bind_val(e_tm, unused, r_tm), ctr}
    else
      # Erlang case/if exporting newly bound variables into subsequent statements.
      {packed_tm, ctr} = lower_exporting_expr(expr, exported, env, ctr)
      {pack_var, ctr} = fresh("exp", ctr)
      {fail_k, ctr} = fresh("exf", ctr)
      fail_ty = {:pi, :affine, @unit_ty, "_", @bval_ty}

      pats = [{:var, 0, :_} | Enum.map(exported, &{:var, 0, &1})]

      {cont_tm, ctr} =
        compile_pat({:tuple, 0, pats}, pack_var, env, fail_k, @bval_ty, ctr, fn env1, ctr1 ->
          lower_seq(rest, env1, ctr1)
        end)

      wrapped =
        app2(
          {:def, "b_try_val"},
          {:lam, :affine, @unit_ty, "_u", err_term("badmatch")},
          {:lam, :reuse, fail_ty, fail_k, cont_tm}
        )

      {bind_val(packed_tm, pack_var, wrapped), ctr}
    end
  end

  defp lower_exporting_expr({:case, _, scrut, clauses}, exported, env, ctr) do
    {scrut_tm, ctr} = lower_expr(scrut, env, ctr)
    {s_var, ctr} = fresh("cs", ctr)

    packed_clauses =
      Enum.map(clauses, fn c ->
        %{c | body: pack_clause_body(c.body, exported)}
      end)

    {case_tm, ctr} =
      compile_clauses(packed_clauses, [s_var], env, @bval_ty, :expr, "case_clause", ctr)

    {bind_val(scrut_tm, s_var, case_tm), ctr}
  end

  defp lower_exporting_expr({:if, _, clauses}, exported, env, ctr) do
    packed_clauses =
      Enum.map(clauses, fn c ->
        %{c | body: pack_clause_body(c.body, exported)}
      end)

    compile_clauses(packed_clauses, [], env, @bval_ty, :expr, "if_clause", ctr)
  end

  defp pack_clause_body(body, exported) do
    {init, [last]} = Enum.split(body, length(body) - 1)
    tuple_expr = {:tuple, 0, [last | Enum.map(exported, &{:var, 0, &1})]}
    init ++ [tuple_expr]
  end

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

  defp lower_expr({:block, _, exprs}, env, ctr) do
    lower_seq(exprs, env, ctr)
  end

  defp lower_expr({:match, _, pat, rhs}, env, ctr) do
    {rhs_tm, ctr} = lower_expr(rhs, env, ctr)
    {tmp, ctr} = fresh("m", ctr)
    {fail_k, ctr} = fresh("bm", ctr)
    fail_ty = {:pi, :affine, @unit_ty, "_", @bval_ty}

    {body_tm, ctr} =
      compile_pat(pat, tmp, env, fail_k, @bval_ty, ctr, fn _env1, ctr1 ->
        {{:var, tmp}, ctr1}
      end)

    wrapped =
      app2(
        {:def, "b_try_val"},
        {:lam, :affine, @unit_ty, "_u", err_term("badmatch")},
        {:lam, :reuse, fail_ty, fail_k, body_tm}
      )

    {bind_val(rhs_tm, tmp, wrapped), ctr}
  end

  defp lower_expr({:op, _, :+, a}, env, ctr), do: lower_unop("b_pos", a, env, ctr)
  defp lower_expr({:op, _, :-, a}, env, ctr), do: lower_unop("b_neg", a, env, ctr)
  defp lower_expr({:op, _, :not, a}, env, ctr), do: lower_unop("b_not", a, env, ctr)

  defp lower_expr({:op, _, :andalso, a, b}, env, ctr) do
    {a_tm, ctr} = lower_expr(a, env, ctr)
    {b_tm, ctr} = lower_expr(b, env, ctr)
    {app2({:def, "b_andalso"}, a_tm, {:lam, :affine, @unit_ty, "_u", b_tm}), ctr}
  end

  defp lower_expr({:op, _, :orelse, a, b}, env, ctr) do
    {a_tm, ctr} = lower_expr(a, env, ctr)
    {b_tm, ctr} = lower_expr(b, env, ctr)
    {app2({:def, "b_orelse"}, a_tm, {:lam, :affine, @unit_ty, "_u", b_tm}), ctr}
  end

  defp lower_expr({:op, _, op, a, b}, env, ctr) do
    helper =
      case op do
        :+ -> "b_add"
        :- -> "b_sub"
        :* -> "b_mul"
        :div -> "b_div"
        :rem -> "b_rem"
        :== -> "b_op_eq"
        :"=:=" -> "b_op_eq"
        :"/=" -> "b_op_neq"
        :"=/=" -> "b_op_neq"
        :< -> "b_op_lt"
        :"=<" -> "b_op_le"
        :> -> "b_op_gt"
        :>= -> "b_op_ge"
        :and -> "b_and"
        :or -> "b_or"
        :xor -> "b_xor"
      end

    lower_binop(helper, a, b, env, ctr)
  end

  defp lower_expr({:case, _, scrut, clauses}, env, ctr) do
    {scrut_tm, ctr} = lower_expr(scrut, env, ctr)
    {s_var, ctr} = fresh("cs", ctr)

    {case_tm, ctr} =
      compile_clauses(clauses, [s_var], env, @bval_ty, :expr, "case_clause", ctr)

    {bind_val(scrut_tm, s_var, case_tm), ctr}
  end

  defp lower_expr({:if, _, clauses}, env, ctr) do
    compile_clauses(clauses, [], env, @bval_ty, :expr, "if_clause", ctr)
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

  # -- Private: exported variable analysis for Erlang case/if -----------------

  defp exported_new_vars({tag, _, _scrut, clauses}, env, rest) when tag == :case do
    exported_from_clauses(clauses, env, rest)
  end

  defp exported_new_vars({:if, _, clauses}, env, rest) do
    exported_from_clauses(clauses, env, rest)
  end

  defp exported_new_vars(_, _env, _rest), do: []

  defp exported_from_clauses([], _env, _rest), do: []

  defp exported_from_clauses(clauses, env, rest) do
    bound_in_all =
      clauses
      |> Enum.map(fn c -> seq_bound_vars(c.body) end)
      |> Enum.reduce(&MapSet.intersection/2)

    used_in_rest = expr_vars(rest)

    bound_in_all
    |> MapSet.intersection(used_in_rest)
    |> Enum.reject(&Map.has_key?(env, &1))
    |> Enum.sort()
  end

  defp seq_bound_vars(exprs) do
    Enum.reduce(exprs, MapSet.new(), fn
      {:match, _, pat, _rhs}, acc -> MapSet.union(acc, pat_vars(pat))
      {:block, _, inner}, acc -> MapSet.union(acc, seq_bound_vars(inner))
      _, acc -> acc
    end)
  end

  defp pat_vars({:var, _, :_}), do: MapSet.new()
  defp pat_vars({:var, _, name}), do: MapSet.new([name])
  defp pat_vars({:cons, _, h, t}), do: MapSet.union(pat_vars(h), pat_vars(t))

  defp pat_vars({:tuple, _, elems}),
    do: Enum.reduce(elems, MapSet.new(), &MapSet.union(&2, pat_vars(&1)))

  defp pat_vars({:map, _, fields}),
    do:
      Enum.reduce(fields, MapSet.new(), fn {:map_field_exact, _, _, v}, acc ->
        MapSet.union(acc, pat_vars(v))
      end)

  defp pat_vars({:match, _, p1, p2}), do: MapSet.union(pat_vars(p1), pat_vars(p2))
  defp pat_vars(_), do: MapSet.new()

  defp expr_vars({:var, _, :_}), do: MapSet.new()
  defp expr_vars({:var, _, name}), do: MapSet.new([name])

  defp expr_vars(list) when is_list(list),
    do: Enum.reduce(list, MapSet.new(), &MapSet.union(&2, expr_vars(&1)))

  defp expr_vars(map) when is_map(map) do
    map |> Map.values() |> expr_vars()
  end

  defp expr_vars(tuple) when is_tuple(tuple) do
    tuple |> Tuple.to_list() |> expr_vars()
  end

  defp expr_vars(_), do: MapSet.new()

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
