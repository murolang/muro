defmodule Muro.Emit.Core.Cert do
  @moduledoc """
  Certificate generation and trusted anti-spoofing boundary audit for
  `muro emit <book> --backend core --validate` and `muro check --certificate`.

  Architecture:

    1. **Trusted deterministic reifier:** Re-elaborates the checked Muro book to
       produce canonical Muro ASTs for `cert_data : DataEnv` and
       `cert_ir : IRProg`, and re-parses the emitted `.core` text via OTP's
       `:core_scan` / `:core_parse` (`Muro.Emit.Core.Parser`) to produce the
       canonical Muro AST for `cert_ce : CMod`.
    2. **Untrusted hint generator:** Computes per-function call cones and
       `CertHint` terms (`hint_<idx>_<name>`) and applies `check_fun_sim_sound`
       (or `check_fun_sim_assuming_sound` for `validated_conditional` runs) to
       `refl`. It never emits axioms or holes.
    3. **Trusted anti-spoofing audit (`verify/4`):** Verifies SHA-256 provenance
       headers (`source-sha256`, `book-sha256`, `target-sha256`), enforces the
       exact `import "core-erlang:validate.muro"` whitelist and forbids axioms,
       holes, data declarations, or shadowed definitions, checks exact
       structural AST equality of `cert_data`, `cert_ir`, and `cert_ce` against
       freshly re-quoted and re-parsed terms, verifies that every `:validated`
       and `:validated_conditional` run has an `evidence` theorem of exact
       `FunCorrect` / `FunCorrectAssuming` type, and runs `Muro.Check` on the
       certificate book.
  """

  alias Muro.{Check, CoreErlang, Hash, Load, Manifest, Parser, Std}
  alias Muro.Emit.Core.Scope

  @cert_schema "-- muro-cert/v1"

  @doc """
  Generate and verify in memory a `<target>.cert.muro` sidecar certificate for
  `(book_path, core_source)`.

  Fails closed: if any `:validated` or `:validated_conditional` function fails
  hint generation, reflection checking, or anti-spoofing verification, returns
  `{:error, message}` so the caller writes no output files.
  """
  def build_and_verify(book_path, core_path, core_source, opts \\ [])
      when is_binary(book_path) and is_binary(core_path) and is_binary(core_source) do
    fuel = Keyword.get(opts, :fuel, Check.default_fuel())
    root = Keyword.get(opts, :root)
    version = Keyword.get(opts, :version, running_version())
    cert_path = core_path <> ".cert.muro"

    with {:ok, book_bytes} <- read_bytes(book_path),
         {:ok, raw_book} <- load_or_reuse_book(book_path, opts),
         analysis = Scope.analyze(raw_book),
         {:ok, %{cmod: cmod_term, exports: actual_exports}} <-
           Muro.Emit.Core.Parser.parse_module(core_source),
         :ok <- check_module_exports(actual_exports, analysis.expected_exports),
         {:ok, cert_source} <-
           render_certificate(
             book_path,
             book_bytes,
             core_path,
             core_source,
             analysis,
             cmod_term,
             version,
             root
           ),
         :ok <-
           verify_bytes(
             book_path,
             book_bytes,
             core_path,
             core_source,
             cert_path,
             cert_source,
             fuel: fuel,
             root: root,
             raw_book: raw_book
           ) do
      {:ok, cert_source, analysis.coverage}
    else
      {:error, reason} ->
        {:error, format_validation_failure(reason)}
    end
  end

  @doc """
  Verify an on-disk sidecar certificate `<cert_path>` against `<book_path>` and
  `<core_path>`.

  Returns `{:ok, summary}` or `{:error, message}`.
  """
  def verify(book_path, core_path, cert_path, opts \\ [])
      when is_binary(book_path) and is_binary(core_path) and is_binary(cert_path) do
    with {:ok, book_bytes} <- read_bytes(book_path),
         {:ok, core_bytes} <- read_bytes(core_path),
         {:ok, cert_bytes} <- read_bytes(cert_path),
         {:ok, analysis} <-
           verify_bytes_with_analysis(
             book_path,
             book_bytes,
             core_path,
             core_bytes,
             cert_path,
             cert_bytes,
             opts
           ) do
      counts = count_coverage(analysis.coverage)

      {:ok,
       %{
         coverage: analysis.coverage,
         validated: counts.validated,
         validated_conditional: counts.validated_conditional,
         tested_only: counts.tested_only
       }}
    end
  end

  defp verify_bytes(
         book_path,
         book_bytes,
         core_path,
         core_bytes,
         cert_path,
         cert_bytes,
         opts
       ) do
    with {:ok, _analysis} <-
           verify_bytes_with_analysis(
             book_path,
             book_bytes,
             core_path,
             core_bytes,
             cert_path,
             cert_bytes,
             opts
           ) do
      :ok
    end
  end

  defp verify_bytes_with_analysis(
         book_path,
         book_bytes,
         _core_path,
         core_bytes,
         cert_path,
         cert_bytes,
         opts
       ) do
    fuel = Keyword.get(opts, :fuel, Check.default_fuel())

    with {:ok, header} <- parse_cert_header(cert_bytes),
         :ok <- check_hashes(header, book_path, book_bytes, core_bytes, opts),
         {:ok, raw_book} <- load_or_reuse_book(book_path, opts),
         analysis = Scope.analyze(raw_book),
         :ok <- check_coverage_header(header, analysis),
         {:ok, %{cmod: cmod_term, exports: actual_exports}} <-
           Muro.Emit.Core.Parser.parse_module(core_bytes),
         :ok <- check_module_exports(actual_exports, analysis.expected_exports),
         {:ok, cert_decls} <- parse_cert_muro(cert_bytes, cert_path),
         :ok <- audit_cert_ast(cert_decls, analysis, cmod_term),
         :ok <- check_cert_with_kernel(cert_path, cert_bytes, fuel, opts) do
      {:ok, analysis}
    end
  end

  # -- Certificate rendering ---------------------------------------------------

  defp render_certificate(
         book_path,
         book_bytes,
         core_path,
         core_bytes,
         analysis,
         cmod_term,
         version,
         root
       ) do
    source_sha = Hash.sha256(book_bytes)
    book_sha = transitive_book_sha256(book_path, root: root)
    target_sha = Hash.sha256(core_bytes)

    source_label = clean_label(book_path, root)
    target_label = clean_label(core_path, root)

    coverage_headers =
      Enum.map(analysis.coverage, fn entry ->
        "-- coverage: " <> Scope.format_coverage_entry(entry)
      end)

    header_lines =
      [
        @cert_schema,
        "-- muro: #{version}",
        "-- source: #{source_label}",
        "-- source-sha256: #{source_sha}",
        "-- book-sha256: #{book_sha}",
        "-- target: #{target_label}",
        "-- target-sha256: #{target_sha}",
        "-- backend: core"
      ] ++ coverage_headers

    cert_data_code = render_data_env(analysis.data_decls)
    cert_ir_code = render_ir_prog(analysis.funs)
    cert_ce_code = render_cmod(cmod_term)

    with {:ok, theorem_blocks} <- render_function_theorems(analysis) do
      sections =
        [
          Enum.join(header_lines, "\n"),
          "import \"core-erlang:validate.muro\"",
          "def cert_data : run DataEnv :=\n  " <> cert_data_code,
          "def cert_ir : run IRProg :=\n  " <> cert_ir_code,
          "def cert_ce : run CMod :=\n  " <> cert_ce_code
        ] ++ theorem_blocks

      {:ok, Enum.join(sections, "\n\n") <> "\n"}
    end
  end

  defp clean_label(path, root) do
    cond do
      is_binary(root) and root != "" ->
        rel = Path.relative_to(Path.expand(path), Path.expand(root))

        if String.starts_with?(rel, "/") do
          Path.basename(path)
        else
          rel
        end

      true ->
        Path.basename(path)
    end
  end

  # -- Reification to Muro surface syntax (and AST comparison) -----------------

  defp render_data_env(data_decls) do
    List.foldr(data_decls, "de_nil", fn d, acc ->
      ctors_code =
        List.foldr(d.ctors, "cds_nil", fn c, c_acc ->
          fields_code = render_lay_list(c.fields)

          "(cds_cons (cd_ctor #{muro_str(c.cname)} #{muro_str(c.ce_tag)} #{fields_code}) #{c_acc})"
        end)

      "(de_cons (dd_decl #{muro_str(d.name)} #{d.nparams} #{ctors_code}) #{acc})"
    end)
  end

  defp render_ir_prog(funs) do
    funs_code =
      List.foldr(funs, "irfs_nil", fn f, acc ->
        params_code =
          f.params
          |> Enum.map(fn {_pname, lay} -> lay end)
          |> render_lay_list()

        ret_code = render_lay(f.ret)

        body_code =
          case f.scope do
            :in_scope ->
              param_names = Enum.map(f.params, &elem(&1, 0))
              env = Enum.reduce(param_names, [], fn nm, st -> [nm | st] end)
              render_ir_term(f.ir_fun.body, env)

            {:out_of_scope, _} ->
              "(irt_ext #{muro_str(f.name)})"
          end

        fn_code =
          "(irf_fun #{muro_str(f.name)} #{muro_str(f.ce_name)} #{f.ntparams} #{params_code} #{ret_code} #{body_code})"

        "(irfs_cons #{fn_code} #{acc})"
      end)

    "(irp_prog #{funs_code})"
  end

  defp render_lay(:nat), do: "irl_nat"
  defp render_lay(:unit), do: "irl_unit"
  defp render_lay(:wbool), do: "irl_wbool"
  defp render_lay(:empty), do: "irl_empty"
  defp render_lay(:erased), do: "irl_erased"
  defp render_lay(:opaque), do: "irl_opaque"
  defp render_lay({:tparam, idx}), do: "(irl_tparam #{idx})"
  defp render_lay({:pair, a, b}), do: "(irl_pair #{render_lay(a)} #{render_lay(b)})"
  defp render_lay({:opt, a}), do: "(irl_opt #{render_lay(a)})"

  defp render_lay({:data, d_idx, targs}),
    do: "(irl_data #{d_idx} #{render_lay_list(targs)})"

  defp render_lay({:other, tag}), do: "(irl_other #{muro_str(tag)})"

  defp render_lay_list(lays) when is_list(lays) do
    List.foldr(lays, "irl_nil", fn l, acc ->
      "(irl_cons #{render_lay(l)} #{acc})"
    end)
  end

  defp render_ir_term({:var, x}, env) do
    idx = find_idx!(env, x)
    "(irt_var #{idx})"
  end

  defp render_ir_term(:ze, _env), do: "(irt_nat 0)"
  defp render_ir_term({:nat, n}, _env), do: "(irt_nat #{n})"
  defp render_ir_term({:su, e}, env), do: "(irt_su #{render_ir_term(e, env)})"
  defp render_ir_term(:tt, _env), do: "irt_tt"
  defp render_ir_term({:wrd, _, true, []}, _env), do: "irt_wtrue"
  defp render_ir_term({:wrd, _, false, []}, _env), do: "irt_wfalse"
  defp render_ir_term({:wrd, _, :none, []}, _env), do: "irt_wnone"
  defp render_ir_term({:wrd, _, :some, [e]}, env), do: "(irt_wsome #{render_ir_term(e, env)})"

  defp render_ir_term({:pair, a, b}, env),
    do: "(irt_pair #{render_ir_term(a, env)} #{render_ir_term(b, env)})"

  defp render_ir_term(:abort, _env), do: "irt_abort"

  defp render_ir_term({:let, x, :erased, _g, _rhs, body}, env) do
    "(irt_let_erased #{render_ir_term(body, [x | env])})"
  end

  defp render_ir_term({:let, x, _lay, _g, rhs, body}, env) do
    "(irt_let #{render_ir_term(rhs, env)} #{render_ir_term(body, [x | env])})"
  end

  defp render_ir_term({:letp, a, b, rhs, body}, env) do
    "(irt_letp #{render_ir_term(rhs, env)} #{render_ir_term(body, [b, a | env])})"
  end

  defp render_ir_term({:con, dname, cname, args}, env) do
    "(irt_con #{muro_str(dname)} #{muro_str(cname)} #{render_ir_terms(args, env)})"
  end

  defp render_ir_term({:call, fname, args}, env) do
    "(irt_call #{muro_str(fname)} #{render_ir_terms(args, env)})"
  end

  defp render_ir_term({:match, scrut, arms}, env) do
    case arms do
      [{:arm, "zero", [], z_b}, {:arm, "suc", [y], s_b}] ->
        "(irt_match_nat #{render_ir_term(scrut, env)} #{render_ir_term(z_b, env)} #{render_ir_term(s_b, [y | env])})"

      [{:arm, "wtrue", [], t_b}, {:arm, "wfalse", [], f_b}] ->
        "(irt_match_wbool #{render_ir_term(scrut, env)} #{render_ir_term(t_b, env)} #{render_ir_term(f_b, env)})"

      [{:arm, "wsome", [y], s_b}, {:arm, "wnone", [], n_b}] ->
        "(irt_match_opt #{render_ir_term(scrut, env)} #{render_ir_term(s_b, [y | env])} #{render_ir_term(n_b, env)})"

      _ ->
        arms_code =
          List.foldr(arms, "iras_nil", fn {:arm, cname, fnames, body}, acc ->
            env1 = Enum.reduce(fnames, env, fn nm, st -> [nm | st] end)

            "(iras_cons (ir_arm #{muro_str(cname)} #{length(fnames)} #{render_ir_term(body, env1)}) #{acc})"
          end)

        "(irt_match_data #{render_ir_term(scrut, env)} #{arms_code})"
    end
  end

  defp render_ir_terms(ts, env) do
    List.foldr(ts, "irts_nil", fn t, acc ->
      "(irts_cons #{render_ir_term(t, env)} #{acc})"
    end)
  end

  # -- Core Erlang CMod rendering ----------------------------------------------

  defp render_cmod({:c_mod, mod_name, funs}) do
    funs_code =
      List.foldr(funs, "cfs_nil", fn {:c_fun, fname, arity, body}, acc ->
        "(cfs_cons (c_fun #{muro_str(fname)} #{arity} #{render_cexpr(body)}) #{acc})"
      end)

    "(c_mod #{muro_str(mod_name)} #{funs_code})"
  end

  defp render_cint({:ci_pos, n}), do: "(ci_pos #{n})"
  defp render_cint({:ci_neg1, m}), do: "(ci_neg1 #{m})"

  defp render_cexpr({:ce_int, ci}), do: "(ce_int #{render_cint(ci)})"
  defp render_cexpr({:ce_atom, s}), do: "(ce_atom #{muro_str(s)})"
  defp render_cexpr(:ce_nil), do: "ce_nil"
  defp render_cexpr({:ce_var, idx}), do: "(ce_var #{idx})"
  defp render_cexpr({:ce_cons, h, t}), do: "(ce_cons #{render_cexpr(h)} #{render_cexpr(t)})"
  defp render_cexpr({:ce_tuple, es}), do: "(ce_tuple #{render_cexprs(es)})"
  defp render_cexpr(:ce_map_empty), do: "ce_map_empty"

  defp render_cexpr({:ce_map, base, entries}) do
    entries_code =
      List.foldr(entries, "cmes_nil", fn {op, k, v}, acc ->
        op_str = if op == :cm_assoc, do: "cm_assoc", else: "cm_exact"
        "(cmes_cons #{op_str} #{render_cexpr(k)} #{render_cexpr(v)} #{acc})"
      end)

    "(ce_map #{render_cexpr(base)} #{entries_code})"
  end

  defp render_cexpr({:ce_values, es}), do: "(ce_values #{render_cexprs(es)})"

  defp render_cexpr({:ce_let, rhs, body}),
    do: "(ce_let #{render_cexpr(rhs)} #{render_cexpr(body)})"

  defp render_cexpr({:ce_letn, arity, rhs, body}),
    do: "(ce_letn #{arity} #{render_cexpr(rhs)} #{render_cexpr(body)})"

  defp render_cexpr({:ce_seq, a, b}), do: "(ce_seq #{render_cexpr(a)} #{render_cexpr(b)})"

  defp render_cexpr({:ce_case, scrut, clauses}),
    do: "(ce_case #{render_cexpr(scrut)} #{render_cclauses(clauses)})"

  defp render_cexpr({:ce_mcase, scruts, clauses}),
    do: "(ce_mcase #{render_cexprs(scruts)} #{render_cclauses(clauses)})"

  defp render_cexpr({:ce_if, clauses}), do: "(ce_if #{render_cclauses(clauses)})"

  defp render_cexpr({:ce_apply, name, arity, args}),
    do: "(ce_apply #{muro_str(name)} #{arity} #{render_cexprs(args)})"

  defp render_cexpr({:ce_call, mod_name, fun_name, args}),
    do: "(ce_call #{muro_str(mod_name)} #{muro_str(fun_name)} #{render_cexprs(args)})"

  defp render_cexpr({:ce_try_guard, body}), do: "(ce_try_guard #{render_cexpr(body)})"
  defp render_cexpr({:ce_fail, reason}), do: "(ce_fail #{muro_str(reason)})"

  defp render_cexprs(es) do
    List.foldr(es, "ces_nil", fn e, acc ->
      "(ces_cons #{render_cexpr(e)} #{acc})"
    end)
  end

  defp render_cclauses(clauses) do
    List.foldr(clauses, "ccs_nil", fn {:c_clause, pats, guard, body}, acc ->
      "(ccs_cons (c_clause #{render_cpats(pats)} #{render_cexpr(guard)} #{render_cexpr(body)}) #{acc})"
    end)
  end

  defp render_cpats(pats) do
    List.foldr(pats, "cps_nil", fn p, acc ->
      "(cps_cons #{render_cpat(p)} #{acc})"
    end)
  end

  defp render_cpat(:cp_wild), do: "cp_wild"
  defp render_cpat(:cp_var), do: "cp_var"
  defp render_cpat({:cp_alias, p}), do: "(cp_alias #{render_cpat(p)})"
  defp render_cpat({:cp_int, ci}), do: "(cp_int #{render_cint(ci)})"
  defp render_cpat({:cp_atom, s}), do: "(cp_atom #{muro_str(s)})"
  defp render_cpat(:cp_nil), do: "cp_nil"
  defp render_cpat({:cp_cons, h, t}), do: "(cp_cons #{render_cpat(h)} #{render_cpat(t)})"
  defp render_cpat({:cp_tuple, ps}), do: "(cp_tuple #{render_cpats(ps)})"

  # -- Untrusted hint generator ------------------------------------------------

  defp render_function_theorems(analysis) do
    in_scope_funs =
      Enum.filter(analysis.funs, &(&1.status in [:validated, :validated_conditional]))

    blocks =
      Enum.reduce_while(in_scope_funs, {:ok, []}, fn f, {:ok, acc} ->
        case build_cert_hint(f, analysis) do
          {:ok, hint_code} ->
            safe = safe_ident(f.ir_idx, f.name)
            hint_def = "def hint_#{safe} : run CertHint :=\n  #{hint_code}"

            valid_def =
              case f.status do
                :validated ->
                  "def valid_#{safe} : evidence FunCorrect cert_data cert_ir cert_ce #{muro_str(f.name)} :=\n" <>
                    "  check_fun_sim_sound cert_data cert_ir cert_ce #{muro_str(f.name)} hint_#{safe} refl"

                :validated_conditional ->
                  assumed = render_string_list(f.tested_callees)

                  "def valid_#{safe} : evidence FunCorrectAssuming cert_data cert_ir cert_ce #{assumed} #{muro_str(f.name)} :=\n" <>
                    "  check_fun_sim_assuming_sound cert_data cert_ir cert_ce #{assumed} #{muro_str(f.name)} hint_#{safe} refl"
              end

            {:cont, {:ok, acc ++ [hint_def, valid_def]}}

          {:error, _} = err ->
            {:halt, err}
        end
      end)

    blocks
  end

  defp build_cert_hint(root_fun, analysis) do
    try do
      cone_names = cone_function_names(root_fun, analysis)
      cone_pos_map = cone_names |> Enum.with_index() |> Map.new()
      root_pos = Map.fetch!(cone_pos_map, root_fun.name)

      fun_hints =
        Enum.map(cone_names, fn fname ->
          f = Map.fetch!(analysis.fun_index, fname)
          build_fun_hint!(f, cone_pos_map, analysis)
        end)

      cone_code =
        List.foldr(fun_hints, "ch_nil", fn fh_code, acc ->
          "(ch_cons #{fh_code} #{acc})"
        end)

      {:ok, "(cert_hint #{root_pos} #{cone_code})"}
    catch
      {:hint_error, msg} -> {:error, msg}
    end
  end

  # Order the cone in book order so `cone_assumed_names` matches `f.tested_callees`
  # in exact book order!
  defp cone_function_names(root_fun, analysis) do
    reachable = collect_cone(MapSet.new([root_fun.name]), [root_fun.name], analysis.fun_index)

    analysis.funs
    |> Enum.map(& &1.name)
    |> Enum.filter(&MapSet.member?(reachable, &1))
  end

  defp collect_cone(seen, [], _fun_index), do: seen

  defp collect_cone(seen, [name | rest], fun_index) do
    f = Map.fetch!(fun_index, name)

    callees =
      case f.scope do
        :in_scope -> f.direct_callees
        {:out_of_scope, _} -> []
      end

    new_callees = Enum.reject(callees, &MapSet.member?(seen, &1))
    seen1 = Enum.reduce(new_callees, seen, &MapSet.put(&2, &1))
    collect_cone(seen1, rest ++ new_callees, fun_index)
  end

  defp build_fun_hint!(%{scope: {:out_of_scope, _}} = f, _cone_pos_map, _analysis) do
    "(fh_assumed #{f.ir_idx})"
  end

  defp build_fun_hint!(%{nat_prim: np} = f, _cone_pos_map, _analysis) when np != nil do
    npk_code =
      case np.op do
        :pred -> "npk_pred"
        :plus -> "npk_plus"
        :max -> "npk_max"
        :min -> "npk_min"
        :minus -> "npk_minus"
        :compare -> "(npk_compare #{np.ord_d_idx})"
        :times -> "(npk_times #{muro_str(np.helper)})"
        :quot -> "(npk_quot #{muro_str(np.helper)})"
        :rem -> "(npk_rem #{muro_str(np.helper)})"
      end

    "(fh_nat_prim #{f.ir_idx} #{npk_code})"
  end

  defp build_fun_hint!(f, cone_pos_map, analysis) do
    # Build initial de Bruijn context and binder map matching bind_lay_list and id_bmap:
    # pushing params left-to-right onto nil puts the last parameter at index 0.
    ctx =
      Enum.reduce(f.params, [], fn {pname, play}, acc ->
        [{pname, play} | acc]
      end)

    bmap =
      case length(f.params) do
        0 -> []
        n -> Enum.to_list(0..(n - 1))
      end

    {eh_code, _actual_lay} =
      build_expr_hint!(f.ir_fun.body, ctx, bmap, f.ret, cone_pos_map, analysis)

    "(fh_expr #{f.ir_idx} #{eh_code})"
  end

  defp build_expr_hint!({:var, x}, ctx, bmap, expected_lay, _cone_pos_map, _analysis) do
    ir_idx = find_ctx_idx!(ctx, x)
    {_nm, var_lay} = Enum.at(ctx, ir_idx)
    ce_idx = Enum.at(bmap, ir_idx)

    unless lay_compat?(var_lay, expected_lay) do
      throw(
        {:hint_error,
         "layout mismatch at variable #{x}: #{inspect(var_lay)} vs #{inspect(expected_lay)}"}
      )
    end

    {"(eh_var #{ir_idx} #{ce_idx})", var_lay}
  end

  defp build_expr_hint!(:ze, _ctx, _bmap, _exp, _cone_pos_map, _analysis),
    do: {"(eh_nat 0)", :nat}

  defp build_expr_hint!({:nat, n}, _ctx, _bmap, _exp, _cone_pos_map, _analysis),
    do: {"(eh_nat #{n})", :nat}

  defp build_expr_hint!({:su, e}, ctx, bmap, _exp, cone_pos_map, analysis) do
    {eh, _} = build_expr_hint!(e, ctx, bmap, :nat, cone_pos_map, analysis)
    {"(eh_su #{eh})", :nat}
  end

  defp build_expr_hint!(:tt, _ctx, _bmap, _exp, _cone_pos_map, _analysis),
    do: {"eh_tt", :unit}

  defp build_expr_hint!({:wrd, _, true, []}, _ctx, _bmap, _exp, _cone_pos_map, _analysis),
    do: {"eh_wtrue", :wbool}

  defp build_expr_hint!({:wrd, _, false, []}, _ctx, _bmap, _exp, _cone_pos_map, _analysis),
    do: {"eh_wfalse", :wbool}

  defp build_expr_hint!({:wrd, _, :none, []}, _ctx, _bmap, expected_lay, _cone_pos_map, _analysis) do
    pay_lay =
      case expected_lay do
        {:opt, p} -> p
        _ -> :opaque
      end

    {"(eh_wnone #{render_lay(pay_lay)})", {:opt, pay_lay}}
  end

  defp build_expr_hint!({:wrd, _, :some, [e]}, ctx, bmap, expected_lay, cone_pos_map, analysis) do
    exp_pay =
      case expected_lay do
        {:opt, p} -> p
        _ -> :opaque
      end

    {eh, synth_pay} = build_expr_hint!(e, ctx, bmap, exp_pay, cone_pos_map, analysis)
    pay_lay = if exp_pay != :opaque, do: exp_pay, else: synth_pay
    {"(eh_wsome #{render_lay(pay_lay)} #{eh})", {:opt, pay_lay}}
  end

  defp build_expr_hint!({:pair, ea, eb}, ctx, bmap, expected_lay, cone_pos_map, analysis) do
    {exp_a, exp_b} =
      case expected_lay do
        {:pair, a, b} -> {a, b}
        _ -> {:opaque, :opaque}
      end

    {ha, sa} = build_expr_hint!(ea, ctx, bmap, exp_a, cone_pos_map, analysis)
    {hb, sb} = build_expr_hint!(eb, ctx, bmap, exp_b, cone_pos_map, analysis)
    la = if exp_a != :opaque, do: exp_a, else: sa
    lb = if exp_b != :opaque, do: exp_b, else: sb
    {"(eh_pair #{render_lay(la)} #{render_lay(lb)} #{ha} #{hb})", {:pair, la, lb}}
  end

  defp build_expr_hint!(:abort, _ctx, _bmap, expected_lay, _cone_pos_map, _analysis) do
    {"eh_abort", expected_lay}
  end

  defp build_expr_hint!(
         {:let, x, :erased, _g, _rhs, body},
         ctx,
         bmap,
         expected_lay,
         cone_pos_map,
         analysis
       ) do
    {hb, lb} =
      build_expr_hint!(
        body,
        [{x, :erased} | ctx],
        [0 | bmap],
        expected_lay,
        cone_pos_map,
        analysis
      )

    {"(eh_let_erased #{hb})", lb}
  end

  defp build_expr_hint!(
         {:let, x, _ir_lay, _g, rhs, body},
         ctx,
         bmap,
         expected_lay,
         cone_pos_map,
         analysis
       ) do
    rhs_guess0 = infer_expr_lay(rhs, ctx, :opaque, analysis)
    rhs_guess = refine_var_lay_in_term(x, rhs_guess0, body, ctx, expected_lay, analysis)
    {hrhs, rhs_lay} = build_expr_hint!(rhs, ctx, bmap, rhs_guess, cone_pos_map, analysis)
    bmap1 = [0 | Enum.map(bmap, &(&1 + 1))]

    {hbody, body_lay} =
      build_expr_hint!(
        body,
        [{x, rhs_lay} | ctx],
        bmap1,
        expected_lay,
        cone_pos_map,
        analysis
      )

    {"(eh_let #{render_lay(rhs_lay)} #{hrhs} #{hbody})", body_lay}
  end

  defp build_expr_hint!(
         {:letp, a, b, rhs, body},
         ctx,
         bmap,
         expected_lay,
         cone_pos_map,
         analysis
       ) do
    pair_guess0 = infer_expr_lay(rhs, ctx, :opaque, analysis)

    {la0, lb0} =
      case pair_guess0 do
        {:pair, pa, pb} -> {pa, pb}
        _ -> {:opaque, :opaque}
      end

    {la_ref, lb_ref} =
      if contains_opaque?(la0) or contains_opaque?(lb0) do
        tracked = refine_in_term(body, %{a => la0, b => lb0}, ctx, expected_lay, analysis)
        {Map.fetch!(tracked, a), Map.fetch!(tracked, b)}
      else
        {la0, lb0}
      end

    pair_guess = {:pair, la_ref, lb_ref}
    {hrhs, rhs_lay} = build_expr_hint!(rhs, ctx, bmap, pair_guess, cone_pos_map, analysis)

    {la, lb} =
      case rhs_lay do
        {:pair, pa, pb} -> {pa, pb}
        _ -> {:opaque, :opaque}
      end

    bmap1 = push_n_bmap_el(2, bmap)

    {hbody, body_lay} =
      build_expr_hint!(
        body,
        [{b, lb}, {a, la} | ctx],
        bmap1,
        expected_lay,
        cone_pos_map,
        analysis
      )

    {"(eh_letp #{render_lay(la)} #{render_lay(lb)} #{hrhs} #{hbody})", body_lay}
  end

  defp build_expr_hint!(
         {:con, dname, cname, args},
         ctx,
         bmap,
         expected_lay,
         cone_pos_map,
         analysis
       ) do
    data_info = Map.fetch!(analysis.data_index, dname)
    ctor_info = Enum.find(data_info.ctors, &(&1.cname == cname))

    subst0 =
      case expected_lay do
        {:data, d_idx, exp_targs} when d_idx == data_info.d_idx ->
          exp_targs
          |> Enum.with_index()
          |> Map.new(fn {l, i} -> {i, l} end)

        _ ->
          %{}
      end

    subst1 =
      Enum.zip(ctor_info.fields, args)
      |> Enum.reduce(subst0, fn {param_fl, arg_tm}, acc ->
        arg_lay = infer_expr_lay(arg_tm, ctx, partial_subst(param_fl, acc), analysis)
        unify_lay(param_fl, arg_lay, acc)
      end)

    targs =
      if data_info.nparams == 0 do
        []
      else
        Enum.map(0..(data_info.nparams - 1), fn i -> Map.get(subst1, i, :opaque) end)
      end

    inst_fields = Enum.map(ctor_info.fields, &subst_lay_el(&1, targs))

    args_code =
      build_expr_list_hint!(args, inst_fields, ctx, bmap, cone_pos_map, analysis)

    res_lay = {:data, data_info.d_idx, targs}

    {"(eh_con #{data_info.d_idx} #{ctor_info.c_idx} #{render_lay_list(targs)} #{args_code})",
     res_lay}
  end

  defp build_expr_hint!(
         {:call, fname, args},
         ctx,
         bmap,
         expected_lay,
         cone_pos_map,
         analysis
       ) do
    callee = Map.fetch!(analysis.fun_index, fname)
    cone_pos = Map.fetch!(cone_pos_map, fname)

    subst0 =
      if expected_lay != :opaque do
        unify_lay(callee.ret, expected_lay, %{})
      else
        %{}
      end

    callee_param_lays = Enum.map(callee.params, &elem(&1, 1))

    subst1 =
      Enum.zip(callee_param_lays, args)
      |> Enum.reduce(subst0, fn {param_fl, arg_tm}, acc ->
        arg_lay = infer_expr_lay(arg_tm, ctx, partial_subst(param_fl, acc), analysis)
        unify_lay(param_fl, arg_lay, acc)
      end)

    call_targs =
      if callee.ntparams == 0 do
        []
      else
        Enum.map(0..(callee.ntparams - 1), fn i -> Map.get(subst1, i, :opaque) end)
      end

    inst_params = Enum.map(callee_param_lays, &subst_lay_el(&1, call_targs))
    inst_ret = subst_lay_el(callee.ret, call_targs)

    args_code =
      build_expr_list_hint!(args, inst_params, ctx, bmap, cone_pos_map, analysis)

    {"(eh_call #{cone_pos} #{callee.ir_idx} #{render_lay_list(call_targs)} #{args_code})",
     inst_ret}
  end

  defp build_expr_hint!(
         {:match, scrut, arms},
         ctx,
         bmap,
         expected_lay,
         cone_pos_map,
         analysis
       ) do
    scrut_guess0 = infer_scrut_lay(scrut, arms, ctx, analysis)
    scrut_guess = refine_scrut_lay_from_arms(scrut_guess0, arms, ctx, expected_lay, analysis)

    case {scrut_guess, arms} do
      {:nat, [{:arm, "zero", [], z_b}, {:arm, "suc", [y], s_b}]} ->
        {hscrut, _} = build_expr_hint!(scrut, ctx, bmap, :nat, cone_pos_map, analysis)
        {hz, _} = build_expr_hint!(z_b, ctx, bmap, expected_lay, cone_pos_map, analysis)
        bmap_suc = [0 | Enum.map(bmap, &(&1 + 2))]

        {hs, _} =
          build_expr_hint!(
            s_b,
            [{y, :nat} | ctx],
            bmap_suc,
            expected_lay,
            cone_pos_map,
            analysis
          )

        {"(eh_match_nat #{hscrut} #{hz} #{hs})", expected_lay}

      {:wbool, [{:arm, "wtrue", [], t_b}, {:arm, "wfalse", [], f_b}]} ->
        {hscrut, _} = build_expr_hint!(scrut, ctx, bmap, :wbool, cone_pos_map, analysis)
        {ht, _} = build_expr_hint!(t_b, ctx, bmap, expected_lay, cone_pos_map, analysis)
        {hf, _} = build_expr_hint!(f_b, ctx, bmap, expected_lay, cone_pos_map, analysis)
        {"(eh_match_wbool #{hscrut} #{ht} #{hf})", expected_lay}

      {{:opt, pay_lay}, [{:arm, "wsome", [y], s_b}, {:arm, "wnone", [], n_b}]} ->
        {hscrut, _} =
          build_expr_hint!(scrut, ctx, bmap, {:opt, pay_lay}, cone_pos_map, analysis)

        bmap_some = [0 | Enum.map(bmap, &(&1 + 1))]

        {hsome, _} =
          build_expr_hint!(
            s_b,
            [{y, pay_lay} | ctx],
            bmap_some,
            expected_lay,
            cone_pos_map,
            analysis
          )

        {hnone, _} = build_expr_hint!(n_b, ctx, bmap, expected_lay, cone_pos_map, analysis)
        {"(eh_match_opt #{render_lay(pay_lay)} #{hscrut} #{hsome} #{hnone})", expected_lay}

      {{:data, d_idx, targs}, _} ->
        data_info = Enum.at(analysis.data_decls, d_idx)

        {hscrut, _} =
          build_expr_hint!(
            scrut,
            ctx,
            bmap,
            {:data, d_idx, targs},
            cone_pos_map,
            analysis
          )

        arms_code =
          Enum.zip(arms, data_info.ctors)
          |> List.foldr("eh_nil", fn {{:arm, _cname, fnames, arm_body}, cinfo}, acc ->
            inst_fields = Enum.map(cinfo.fields, &subst_lay_el(&1, targs))

            ctx_arm =
              Enum.zip(fnames, inst_fields)
              |> Enum.reduce(ctx, fn {fnm, fl}, c -> [{fnm, fl} | c] end)

            bmap_arm = push_n_bmap_el(length(inst_fields), bmap)

            {harm, _} =
              build_expr_hint!(
                arm_body,
                ctx_arm,
                bmap_arm,
                expected_lay,
                cone_pos_map,
                analysis
              )

            "(eh_cons #{harm} #{acc})"
          end)

        {"(eh_match_data #{d_idx} #{render_lay_list(targs)} #{hscrut} #{arms_code})",
         expected_lay}

      other ->
        throw({:hint_error, "cannot classify match scrutinee: #{inspect(other)}"})
    end
  end

  defp build_expr_list_hint!([], [], _ctx, _bmap, _cone_pos_map, _analysis), do: "eh_nil"

  defp build_expr_list_hint!([t | ts], [l | ls], ctx, bmap, cone_pos_map, analysis) do
    {ht, _} = build_expr_hint!(t, ctx, bmap, l, cone_pos_map, analysis)
    rest = build_expr_list_hint!(ts, ls, ctx, bmap, cone_pos_map, analysis)
    "(eh_cons #{ht} #{rest})"
  end

  defp infer_scrut_lay(scrut, arms, ctx, analysis) do
    lay = infer_expr_lay(scrut, ctx, :opaque, analysis)

    case {lay, arms} do
      {:nat, _} ->
        :nat

      {:wbool, _} ->
        :wbool

      {{:opt, _} = o, _} ->
        o

      {{:data, _, _} = d, _} ->
        d

      {_, [{:arm, "zero", [], _}, {:arm, "suc", [_], _}]} ->
        :nat

      {_, [{:arm, "wtrue", [], _}, {:arm, "wfalse", [], _}]} ->
        :wbool

      {_, [{:arm, "wsome", [_], _}, {:arm, "wnone", [], _}]} ->
        {:opt, :opaque}

      {_, [{:arm, first_c, _, _} | _]} ->
        case Enum.find(analysis.data_decls, fn d ->
               Enum.any?(d.ctors, &(&1.cname == first_c))
             end) do
          nil -> :opaque
          d -> {:data, d.d_idx, List.duplicate(:opaque, d.nparams)}
        end
    end
  end

  defp infer_expr_lay({:var, x}, ctx, _exp, _analysis) do
    idx = find_ctx_idx!(ctx, x)
    elem(Enum.at(ctx, idx), 1)
  end

  defp infer_expr_lay(:ze, _ctx, _exp, _analysis), do: :nat
  defp infer_expr_lay({:nat, _}, _ctx, _exp, _analysis), do: :nat
  defp infer_expr_lay({:su, _}, _ctx, _exp, _analysis), do: :nat
  defp infer_expr_lay(:tt, _ctx, _exp, _analysis), do: :unit
  defp infer_expr_lay({:wrd, _, b, []}, _ctx, _exp, _analysis) when b in [true, false], do: :wbool

  defp infer_expr_lay({:wrd, _, :none, []}, _ctx, exp, _analysis) do
    case exp do
      {:opt, p} -> {:opt, p}
      _ -> {:opt, :opaque}
    end
  end

  defp infer_expr_lay({:wrd, _, :some, [e]}, ctx, exp, analysis) do
    exp_p =
      case exp do
        {:opt, p} -> p
        _ -> :opaque
      end

    {:opt, infer_expr_lay(e, ctx, exp_p, analysis)}
  end

  defp infer_expr_lay({:pair, a, b}, ctx, exp, analysis) do
    {ea, eb} =
      case exp do
        {:pair, x, y} -> {x, y}
        _ -> {:opaque, :opaque}
      end

    {:pair, infer_expr_lay(a, ctx, ea, analysis), infer_expr_lay(b, ctx, eb, analysis)}
  end

  defp infer_expr_lay(:abort, _ctx, exp, _analysis), do: exp

  defp infer_expr_lay({:let, x, :erased, _g, _rhs, body}, ctx, exp, analysis) do
    infer_expr_lay(body, [{x, :erased} | ctx], exp, analysis)
  end

  defp infer_expr_lay({:let, x, _l, _g, rhs, body}, ctx, exp, analysis) do
    rl = infer_expr_lay(rhs, ctx, :opaque, analysis)
    infer_expr_lay(body, [{x, rl} | ctx], exp, analysis)
  end

  defp infer_expr_lay({:letp, a, b, rhs, body}, ctx, exp, analysis) do
    {la, lb} =
      case infer_expr_lay(rhs, ctx, :opaque, analysis) do
        {:pair, pa, pb} -> {pa, pb}
        _ -> {:opaque, :opaque}
      end

    infer_expr_lay(body, [{b, lb}, {a, la} | ctx], exp, analysis)
  end

  defp infer_expr_lay({:con, dname, cname, args}, ctx, exp, analysis) do
    data_info = Map.fetch!(analysis.data_index, dname)
    ctor_info = Enum.find(data_info.ctors, &(&1.cname == cname))

    subst0 =
      case exp do
        {:data, d_idx, exp_targs} when d_idx == data_info.d_idx ->
          exp_targs |> Enum.with_index() |> Map.new(fn {l, i} -> {i, l} end)

        _ ->
          %{}
      end

    subst1 =
      Enum.zip(ctor_info.fields, args)
      |> Enum.reduce(subst0, fn {pf, arg}, acc ->
        al = infer_expr_lay(arg, ctx, partial_subst(pf, acc), analysis)
        unify_lay(pf, al, acc)
      end)

    targs =
      if data_info.nparams == 0 do
        []
      else
        Enum.map(0..(data_info.nparams - 1), &Map.get(subst1, &1, :opaque))
      end

    {:data, data_info.d_idx, targs}
  end

  defp infer_expr_lay({:call, fname, args}, ctx, exp, analysis) do
    callee = Map.fetch!(analysis.fun_index, fname)

    subst0 =
      if exp != :opaque do
        unify_lay(callee.ret, exp, %{})
      else
        %{}
      end

    p_lays = Enum.map(callee.params, &elem(&1, 1))

    subst1 =
      Enum.zip(p_lays, args)
      |> Enum.reduce(subst0, fn {pf, arg}, acc ->
        al = infer_expr_lay(arg, ctx, partial_subst(pf, acc), analysis)
        unify_lay(pf, al, acc)
      end)

    targs =
      if callee.ntparams == 0 do
        []
      else
        Enum.map(0..(callee.ntparams - 1), &Map.get(subst1, &1, :opaque))
      end

    subst_lay_el(callee.ret, targs)
  end

  defp infer_expr_lay({:match, scrut, arms}, ctx, exp, analysis) do
    if exp != :opaque do
      exp
    else
      scrut_lay = infer_scrut_lay(scrut, arms, ctx, analysis)

      case {scrut_lay, arms} do
        {:nat, [{:arm, "zero", [], z_b}, {:arm, "suc", [y], s_b}]} ->
          merge_opaque_lay(
            infer_expr_lay(z_b, ctx, :opaque, analysis),
            infer_expr_lay(s_b, [{y, :nat} | ctx], :opaque, analysis)
          )

        {:wbool, [{:arm, "wtrue", [], t_b}, {:arm, "wfalse", [], f_b}]} ->
          merge_opaque_lay(
            infer_expr_lay(t_b, ctx, :opaque, analysis),
            infer_expr_lay(f_b, ctx, :opaque, analysis)
          )

        {{:opt, pay}, [{:arm, "wsome", [y], s_b}, {:arm, "wnone", [], n_b}]} ->
          merge_opaque_lay(
            infer_expr_lay(s_b, [{y, pay} | ctx], :opaque, analysis),
            infer_expr_lay(n_b, ctx, :opaque, analysis)
          )

        {{:data, d_idx, targs}, _} ->
          data_info = Enum.at(analysis.data_decls, d_idx)

          Enum.zip(arms, data_info.ctors)
          |> Enum.reduce(:opaque, fn {{:arm, _, fnames, body}, cinfo}, best ->
            inst = Enum.map(cinfo.fields, &subst_lay_el(&1, targs))

            ctx1 =
              Enum.zip(fnames, inst)
              |> Enum.reduce(ctx, fn {fnm, fl}, c -> [{fnm, fl} | c] end)

            merge_opaque_lay(best, infer_expr_lay(body, ctx1, :opaque, analysis))
          end)

        _ ->
          :opaque
      end
    end
  end

  defp contains_opaque?(:opaque), do: true
  defp contains_opaque?({:opt, a}), do: contains_opaque?(a)
  defp contains_opaque?({:pair, a, b}), do: contains_opaque?(a) or contains_opaque?(b)

  defp contains_opaque?({:data, _d, args}) when is_list(args),
    do: Enum.any?(args, &contains_opaque?/1)

  defp contains_opaque?(_), do: false

  defp merge_opaque_lay(:opaque, b), do: b
  defp merge_opaque_lay(a, :opaque), do: a
  defp merge_opaque_lay({:opt, a}, {:opt, b}), do: {:opt, merge_opaque_lay(a, b)}

  defp merge_opaque_lay({:pair, a1, a2}, {:pair, b1, b2}),
    do: {:pair, merge_opaque_lay(a1, b1), merge_opaque_lay(a2, b2)}

  defp merge_opaque_lay({:data, d, as}, {:data, d, bs}) when length(as) == length(bs),
    do: {:data, d, Enum.zip_with(as, bs, &merge_opaque_lay/2)}

  defp merge_opaque_lay(a, _b), do: a

  defp refine_var_lay_in_term(var_name, cand_lay, term, ctx, exp_lay, analysis) do
    if contains_opaque?(cand_lay) do
      tracked = refine_in_term(term, %{var_name => cand_lay}, ctx, exp_lay, analysis)
      Map.fetch!(tracked, var_name)
    else
      cand_lay
    end
  end

  defp refine_scrut_lay_from_arms(
         {:opt, pay} = lay,
         [{:arm, "wsome", [y], s_b}, {:arm, "wnone", [], _n_b}],
         ctx,
         exp_lay,
         analysis
       ) do
    if contains_opaque?(pay) do
      tracked = refine_in_term(s_b, %{y => pay}, ctx, exp_lay, analysis)
      {:opt, Map.fetch!(tracked, y)}
    else
      lay
    end
  end

  defp refine_scrut_lay_from_arms({:data, d_idx, targs} = lay, arms, ctx, exp_lay, analysis) do
    if contains_opaque?(lay) do
      data_info = Enum.at(analysis.data_decls, d_idx)

      subst0 =
        targs
        |> Enum.with_index()
        |> Enum.reject(fn {l, _i} -> l == :opaque end)
        |> Map.new(fn {l, i} -> {i, l} end)

      subst1 =
        Enum.zip(arms, data_info.ctors)
        |> Enum.reduce(subst0, fn {{:arm, _c, fnames, arm_body}, cinfo}, acc ->
          cur_targs =
            if data_info.nparams == 0 do
              []
            else
              Enum.map(0..(data_info.nparams - 1), &Map.get(acc, &1, :opaque))
            end

          inst_fields = Enum.map(cinfo.fields, &subst_lay_el(&1, cur_targs))
          arm_tracked = Map.new(Enum.zip(fnames, inst_fields))
          refined_arm = refine_in_term(arm_body, arm_tracked, ctx, exp_lay, analysis)

          Enum.zip(cinfo.fields, fnames)
          |> Enum.reduce(acc, fn {pf, fnm}, sub ->
            unify_lay(pf, Map.fetch!(refined_arm, fnm), sub)
          end)
        end)

      new_targs =
        if data_info.nparams == 0 do
          []
        else
          Enum.map(0..(data_info.nparams - 1), &Map.get(subst1, &1, :opaque))
        end

      {:data, d_idx, new_targs}
    else
      lay
    end
  end

  defp refine_scrut_lay_from_arms(lay, _arms, _ctx, _exp_lay, _analysis), do: lay

  defp overlay_ctx(ctx, tracked) do
    existing = Map.new(ctx)

    extra =
      tracked
      |> Enum.reject(fn {k, _v} -> Map.has_key?(existing, k) end)

    extra ++
      Enum.map(ctx, fn {nm, l} ->
        case Map.fetch(tracked, nm) do
          {:ok, tl} -> {nm, tl}
          :error -> {nm, l}
        end
      end)
  end

  defp with_shadowed(tracked, names, fun) do
    saved = Map.take(tracked, names)
    inner = Map.drop(tracked, names)
    res = fun.(inner)
    Map.merge(res, saved)
  end

  defp refine_in_term(tm, tracked, _ctx, _exp_lay, _analysis) when map_size(tracked) == 0 do
    _ = tm
    tracked
  end

  defp refine_in_term({:var, x}, tracked, _ctx, exp_lay, _analysis) do
    if Map.has_key?(tracked, x) and exp_lay != :opaque do
      Map.update!(tracked, x, &merge_opaque_lay(&1, exp_lay))
    else
      tracked
    end
  end

  defp refine_in_term({:su, e}, tracked, ctx, _exp_lay, analysis),
    do: refine_in_term(e, tracked, ctx, :nat, analysis)

  defp refine_in_term({:wrd, _, :some, [e]}, tracked, ctx, exp_lay, analysis) do
    p =
      case exp_lay do
        {:opt, q} -> q
        _ -> :opaque
      end

    refine_in_term(e, tracked, ctx, p, analysis)
  end

  defp refine_in_term({:pair, a, b}, tracked, ctx, exp_lay, analysis) do
    {ea, eb} =
      case exp_lay do
        {:pair, x, y} -> {x, y}
        _ -> {:opaque, :opaque}
      end

    tracked
    |> then(&refine_in_term(a, &1, ctx, ea, analysis))
    |> then(&refine_in_term(b, &1, ctx, eb, analysis))
  end

  defp refine_in_term({:con, dname, cname, args}, tracked, ctx, exp_lay, analysis) do
    data_info = Map.fetch!(analysis.data_index, dname)
    ctor_info = Enum.find(data_info.ctors, &(&1.cname == cname))
    ctx_ov = overlay_ctx(ctx, tracked)

    subst0 =
      case exp_lay do
        {:data, d_idx, exp_targs} when d_idx == data_info.d_idx ->
          exp_targs |> Enum.with_index() |> Map.new(fn {l, i} -> {i, l} end)

        _ ->
          %{}
      end

    subst1 =
      Enum.zip(ctor_info.fields, args)
      |> Enum.reduce(subst0, fn {pf, arg}, acc ->
        al = infer_expr_lay(arg, ctx_ov, partial_subst(pf, acc), analysis)
        unify_lay(pf, al, acc)
      end)

    targs =
      if data_info.nparams == 0 do
        []
      else
        Enum.map(0..(data_info.nparams - 1), &Map.get(subst1, &1, :opaque))
      end

    inst_fields = Enum.map(ctor_info.fields, &subst_lay_el(&1, targs))

    Enum.zip(args, inst_fields)
    |> Enum.reduce(tracked, fn {arg, fl}, acc ->
      refine_in_term(arg, acc, ctx, fl, analysis)
    end)
  end

  defp refine_in_term({:call, fname, args}, tracked, ctx, exp_lay, analysis) do
    callee = Map.fetch!(analysis.fun_index, fname)
    ctx_ov = overlay_ctx(ctx, tracked)

    subst0 =
      if exp_lay != :opaque do
        unify_lay(callee.ret, exp_lay, %{})
      else
        %{}
      end

    p_lays = Enum.map(callee.params, &elem(&1, 1))

    subst1 =
      Enum.zip(p_lays, args)
      |> Enum.reduce(subst0, fn {pf, arg}, acc ->
        al = infer_expr_lay(arg, ctx_ov, partial_subst(pf, acc), analysis)
        unify_lay(pf, al, acc)
      end)

    targs =
      if callee.ntparams == 0 do
        []
      else
        Enum.map(0..(callee.ntparams - 1), &Map.get(subst1, &1, :opaque))
      end

    inst_params = Enum.map(p_lays, &subst_lay_el(&1, targs))

    Enum.zip(args, inst_params)
    |> Enum.reduce(tracked, fn {arg, pl}, acc ->
      refine_in_term(arg, acc, ctx, pl, analysis)
    end)
  end

  defp refine_in_term({:let, x, :erased, _g, _rhs, body}, tracked, ctx, exp_lay, analysis) do
    with_shadowed(tracked, [x], fn tr ->
      refine_in_term(body, tr, [{x, :erased} | ctx], exp_lay, analysis)
    end)
  end

  defp refine_in_term({:let, x, _l, _g, rhs, body}, tracked, ctx, exp_lay, analysis) do
    tracked1 = refine_in_term(rhs, tracked, ctx, :opaque, analysis)
    rl = infer_expr_lay(rhs, overlay_ctx(ctx, tracked1), :opaque, analysis)

    with_shadowed(tracked1, [x], fn tr ->
      refine_in_term(body, tr, [{x, rl} | ctx], exp_lay, analysis)
    end)
  end

  defp refine_in_term({:letp, a, b, rhs, body}, tracked, ctx, exp_lay, analysis) do
    tracked1 = refine_in_term(rhs, tracked, ctx, :opaque, analysis)

    {la, lb} =
      case infer_expr_lay(rhs, overlay_ctx(ctx, tracked1), :opaque, analysis) do
        {:pair, pa, pb} -> {pa, pb}
        _ -> {:opaque, :opaque}
      end

    with_shadowed(tracked1, [a, b], fn tr ->
      refine_in_term(body, tr, [{b, lb}, {a, la} | ctx], exp_lay, analysis)
    end)
  end

  defp refine_in_term({:match, scrut, arms}, tracked, ctx, exp_lay, analysis) do
    ctx_ov = overlay_ctx(ctx, tracked)
    scrut_lay0 = infer_scrut_lay(scrut, arms, ctx_ov, analysis)
    scrut_lay = refine_scrut_lay_from_arms(scrut_lay0, arms, ctx_ov, exp_lay, analysis)
    tracked1 = refine_in_term(scrut, tracked, ctx, scrut_lay, analysis)

    case {scrut_lay, arms} do
      {:nat, [{:arm, "zero", [], z_b}, {:arm, "suc", [y], s_b}]} ->
        tracked2 = refine_in_term(z_b, tracked1, ctx, exp_lay, analysis)

        with_shadowed(tracked2, [y], fn tr ->
          refine_in_term(s_b, tr, [{y, :nat} | ctx], exp_lay, analysis)
        end)

      {:wbool, [{:arm, "wtrue", [], t_b}, {:arm, "wfalse", [], f_b}]} ->
        tracked1
        |> then(&refine_in_term(t_b, &1, ctx, exp_lay, analysis))
        |> then(&refine_in_term(f_b, &1, ctx, exp_lay, analysis))

      {{:opt, pay}, [{:arm, "wsome", [y], s_b}, {:arm, "wnone", [], n_b}]} ->
        tracked2 =
          with_shadowed(tracked1, [y], fn tr ->
            refine_in_term(s_b, tr, [{y, pay} | ctx], exp_lay, analysis)
          end)

        refine_in_term(n_b, tracked2, ctx, exp_lay, analysis)

      {{:data, d_idx, targs}, _} ->
        data_info = Enum.at(analysis.data_decls, d_idx)

        Enum.zip(arms, data_info.ctors)
        |> Enum.reduce(tracked1, fn {{:arm, _c, fnames, arm_body}, cinfo}, acc ->
          inst = Enum.map(cinfo.fields, &subst_lay_el(&1, targs))

          ctx_arm =
            Enum.zip(fnames, inst)
            |> Enum.reduce(ctx, fn {fnm, fl}, c -> [{fnm, fl} | c] end)

          with_shadowed(acc, fnames, fn tr ->
            refine_in_term(arm_body, tr, ctx_arm, exp_lay, analysis)
          end)
        end)

      _ ->
        tracked1
    end
  end

  defp refine_in_term(_other, tracked, _ctx, _exp_lay, _analysis), do: tracked

  defp partial_subst({:tparam, idx}, map), do: Map.get(map, idx, :opaque)

  defp partial_subst({:pair, a, b}, map),
    do: {:pair, partial_subst(a, map), partial_subst(b, map)}

  defp partial_subst({:opt, a}, map), do: {:opt, partial_subst(a, map)}

  defp partial_subst({:data, d_idx, args}, map),
    do: {:data, d_idx, Enum.map(args, &partial_subst(&1, map))}

  defp partial_subst(other, _map), do: other

  defp unify_lay({:tparam, idx}, actual, acc) do
    if actual != :opaque and Scope.lay_live?(actual) do
      Map.put_new(acc, idx, actual)
    else
      acc
    end
  end

  defp unify_lay({:pair, pa, pb}, {:pair, aa, ab}, acc) do
    acc = unify_lay(pa, aa, acc)
    unify_lay(pb, ab, acc)
  end

  defp unify_lay({:opt, pa}, {:opt, aa}, acc), do: unify_lay(pa, aa, acc)

  defp unify_lay({:data, d, pargs}, {:data, d, aargs}, acc) when length(pargs) == length(aargs) do
    Enum.zip(pargs, aargs)
    |> Enum.reduce(acc, fn {p, a}, m -> unify_lay(p, a, m) end)
  end

  defp unify_lay(_, _, acc), do: acc

  defp subst_lay_el({:tparam, idx}, targs), do: Enum.at(targs, idx, :opaque)

  defp subst_lay_el({:pair, a, b}, targs),
    do: {:pair, subst_lay_el(a, targs), subst_lay_el(b, targs)}

  defp subst_lay_el({:opt, a}, targs), do: {:opt, subst_lay_el(a, targs)}

  defp subst_lay_el({:data, d_idx, args}, targs),
    do: {:data, d_idx, Enum.map(args, &subst_lay_el(&1, targs))}

  defp subst_lay_el(other, _targs), do: other

  defp lay_compat?(actual, :opaque), do: Scope.lay_live?(actual)
  defp lay_compat?(actual, expected), do: actual == expected

  defp push_n_bmap_el(0, bmap), do: bmap

  defp push_n_bmap_el(n, bmap) when n > 0 do
    push_n_bmap_el(n - 1, [0 | Enum.map(bmap, &(&1 + 1))])
  end

  # -- Trusted anti-spoofing audit ---------------------------------------------

  defp parse_cert_header(cert_bytes) do
    lines = String.split(cert_bytes, "\n")

    case lines do
      [@cert_schema | rest] ->
        {comment_lines, after_header} = Enum.split_while(rest, &String.starts_with?(&1, "--"))

        stray_coverage? =
          Enum.any?(after_header, fn line ->
            String.starts_with?(String.trim_leading(line), "-- coverage")
          end)

        parsed_fields =
          Enum.reduce_while(comment_lines, {:ok, %{coverage: []}}, fn line, {:ok, acc} ->
            if String.starts_with?(line, "-- ") do
              case String.replace_prefix(line, "-- ", "") |> String.split(": ", parts: 2) do
                ["coverage", val] ->
                  {:cont, {:ok, Map.update!(acc, :coverage, &(&1 ++ [val]))}}

                [k, v] when k != "" ->
                  {:cont, {:ok, Map.put(acc, k, String.trim(v))}}

                _ ->
                  {:halt, {:error, "malformed certificate header line: #{line}"}}
              end
            else
              {:halt, {:error, "malformed certificate header line: #{line}"}}
            end
          end)

        case parsed_fields do
          {:error, _} = err ->
            err

          {:ok, fields} ->
            cond do
              stray_coverage? ->
                {:error, "certificate contains coverage comment outside header block"}

              not is_binary(fields["source-sha256"]) ->
                {:error, "certificate header missing source-sha256"}

              not is_binary(fields["book-sha256"]) ->
                {:error, "certificate header missing book-sha256"}

              not is_binary(fields["target-sha256"]) ->
                {:error, "certificate header missing target-sha256"}

              fields["backend"] != "core" ->
                {:error,
                 "certificate header backend must be core, got #{inspect(fields["backend"])}"}

              true ->
                {:ok, fields}
            end
        end

      _ ->
        {:error, "certificate must begin with #{@cert_schema}"}
    end
  end

  defp check_coverage_header(header, analysis) do
    expected = Enum.map(analysis.coverage, &Scope.format_coverage_entry/1)
    actual = Map.get(header, :coverage, [])

    if actual == expected do
      :ok
    else
      {:error,
       "certificate coverage header mismatch (header #{inspect(actual)}, actual #{inspect(expected)})"}
    end
  end

  defp check_module_exports(actual_exports, expected_exports) do
    actual_set = MapSet.new(actual_exports)
    expected_set = MapSet.new(expected_exports)

    missing =
      Enum.find(expected_exports, fn sig -> not MapSet.member?(actual_set, sig) end)

    extra =
      Enum.find(actual_exports, fn sig -> not MapSet.member?(expected_set, sig) end)

    cond do
      missing != nil ->
        {nm, ar} = missing
        {:error, "Core Erlang module is missing expected export #{nm}/#{ar}"}

      extra != nil ->
        {nm, ar} = extra
        {:error, "Core Erlang module has unexpected export #{nm}/#{ar}"}

      true ->
        :ok
    end
  end

  defp check_hashes(header, book_path, book_bytes, core_bytes, opts) do
    actual_source_sha = Hash.sha256(book_bytes)
    actual_book_sha = transitive_book_sha256(book_path, opts)
    actual_target_sha = Hash.sha256(core_bytes)

    cond do
      header["source-sha256"] != actual_source_sha ->
        {:error,
         "certificate source-sha256 mismatch (header #{header["source-sha256"]}, actual #{actual_source_sha})"}

      header["book-sha256"] != actual_book_sha ->
        {:error,
         "certificate book-sha256 mismatch (header #{header["book-sha256"]}, actual #{actual_book_sha})"}

      header["target-sha256"] != actual_target_sha ->
        {:error,
         "certificate target-sha256 mismatch (header #{header["target-sha256"]}, actual #{actual_target_sha})"}

      true ->
        :ok
    end
  end

  defp parse_cert_muro(cert_bytes, cert_path) do
    case Parser.parse(cert_bytes) do
      {:ok, decls} -> {:ok, decls}
      {:error, msg} -> {:error, "#{cert_path}: #{msg}"}
    end
  end

  defp audit_cert_ast(cert_decls, analysis, cmod_term) do
    {imports, non_imports} = Enum.split_with(cert_decls, &(Map.get(&1, :kind) == :import))

    with :ok <- check_cert_import_first(cert_decls, imports),
         :ok <- check_no_axioms_holes_or_forbidden_decls(non_imports),
         :ok <-
           check_quoted_ast(
             non_imports,
             "cert_data",
             "DataEnv",
             render_data_env(analysis.data_decls)
           ),
         :ok <- check_quoted_ast(non_imports, "cert_ir", "IRProg", render_ir_prog(analysis.funs)),
         :ok <- check_quoted_ast(non_imports, "cert_ce", "CMod", render_cmod(cmod_term)),
         :ok <- check_required_theorems(non_imports, analysis) do
      :ok
    end
  end

  defp check_cert_import_first(
         [%{kind: :import, path: "core-erlang:validate.muro"} | _],
         [%{kind: :import, path: "core-erlang:validate.muro"}]
       ),
       do: :ok

  defp check_cert_import_first(_all, imports) do
    {:error,
     "certificate must begin with a single import \"core-erlang:validate.muro\", got #{length(imports)} import(s)"}
  end

  defp check_no_axioms_holes_or_forbidden_decls(decls) do
    reserved = reserved_validate_names()

    Enum.reduce_while(decls, :ok, fn d, :ok ->
      kind = Map.get(d, :kind, :def)
      name = Map.get(d, :name)

      cond do
        kind == :axiom or (Map.get(d, :mode) != nil and not Map.has_key?(d, :body)) ->
          {:halt, {:error, "certificate declares an axiom: #{name}"}}

        kind == :doc ->
          {:cont, :ok}

        kind != :def ->
          {:halt, {:error, "certificate contains forbidden declaration kind #{inspect(kind)}"}}

        contains_hole?(Map.get(d, :type)) or contains_hole?(Map.get(d, :body)) ->
          {:halt, {:error, "certificate contains a ? hole in #{name}"}}

        MapSet.member?(reserved, name) ->
          {:halt, {:error, "certificate shadows reserved validation identifier #{name}"}}

        name in ["cert_data", "cert_ir", "cert_ce"] ->
          {:cont, :ok}

        String.starts_with?(name, "hint_") and Map.get(d, :mode) == :run ->
          {:cont, :ok}

        String.starts_with?(name, "valid_") and Map.get(d, :mode) == :evidence ->
          {:cont, :ok}

        true ->
          {:halt, {:error, "certificate contains unexpected declaration #{name}"}}
      end
    end)
  end

  defp check_quoted_ast(decls, def_name, expected_type_name, expected_body_src) do
    expected_decl_src = "def #{def_name} : run #{expected_type_name} := #{expected_body_src}\n"
    {:ok, [expected_decl]} = Parser.parse(expected_decl_src)

    case Enum.filter(decls, &(Map.get(&1, :name) == def_name)) do
      [actual_decl] ->
        cond do
          Map.get(actual_decl, :mode) != :run ->
            {:error, "certificate #{def_name} must be a run definition"}

          strip_locs(actual_decl.type) != strip_locs(expected_decl.type) ->
            {:error, "certificate #{def_name} type does not match #{expected_type_name}"}

          strip_locs(actual_decl.body) != strip_locs(expected_decl.body) ->
            {:error, "certificate #{def_name} does not match re-quoted AST"}

          true ->
            :ok
        end

      [] ->
        {:error, "certificate is missing #{def_name}"}

      _ ->
        {:error, "certificate defines #{def_name} more than once"}
    end
  end

  defp check_required_theorems(decls, analysis) do
    evid_types =
      decls
      |> Enum.filter(&(Map.get(&1, :mode) == :evidence))
      |> Enum.map(&strip_locs(&1.type))
      |> MapSet.new()

    in_scope_funs =
      Enum.filter(analysis.funs, &(&1.status in [:validated, :validated_conditional]))

    Enum.reduce_while(in_scope_funs, :ok, fn f, :ok ->
      expected_ty_src =
        case f.status do
          :validated ->
            "FunCorrect cert_data cert_ir cert_ce #{muro_str(f.name)}"

          :validated_conditional ->
            assumed = render_string_list(f.tested_callees)
            "FunCorrectAssuming cert_data cert_ir cert_ce #{assumed} #{muro_str(f.name)}"
        end

      {:ok, [parsed_ty]} = Parser.parse("def _t : spec Type := #{expected_ty_src}\n")
      target_ast = strip_locs(parsed_ty.body)

      if MapSet.member?(evid_types, target_ast) do
        {:cont, :ok}
      else
        {:halt,
         {:error,
          "certificate is missing required evidence theorem for #{f.name}: #{expected_ty_src}"}}
      end
    end)
  end

  defp check_cert_with_kernel(cert_path, cert_bytes, fuel, opts) do
    expanded = Path.expand(cert_path)
    root = Keyword.get(opts, :root)

    load_options =
      [fuel: fuel, sources: %{expanded => cert_bytes}] ++
        if(is_binary(root), do: [root: root], else: [])

    case Load.file(expanded, load_options) do
      {:ok, _flat} ->
        case Check.axiom_lines() do
          [] -> :ok
          lines -> {:error, "certificate depends on axiom(s): #{Enum.join(lines, "; ")}"}
        end

      {:error, msg} ->
        {:error, msg}
    end
  end

  defp reserved_validate_names do
    key = {__MODULE__, :reserved_names}

    case :persistent_term.get(key, nil) do
      nil ->
        {:ok, k_bytes} = CoreErlang.source("kernel.muro")
        {:ok, v_bytes} = CoreErlang.source("validate.muro")
        {:ok, k_decls} = Parser.parse(k_bytes)
        {:ok, v_decls} = Parser.parse(v_bytes)
        p_decls = Muro.Prelude.book()

        names =
          (p_decls ++ k_decls ++ v_decls)
          |> Enum.flat_map(fn
            %{kind: :data, name: n, ctors: cs} -> [n | Enum.map(cs, & &1.name)]
            %{name: n} when is_binary(n) -> [n]
            _ -> []
          end)
          |> MapSet.new()

        :persistent_term.put(key, names)
        names

      names ->
        names
    end
  end

  # -- Helpers -----------------------------------------------------------------

  @doc false
  def transitive_book_sha256(book_path, opts \\ []) do
    abs_book = Path.expand(book_path)
    root = effective_book_root(abs_book, Keyword.get(opts, :root))
    {files, _seen} = walk_book_sources(abs_book, MapSet.new(), [], root)

    files
    |> Enum.reverse()
    |> Enum.map(fn
      "std:" <> name ->
        {:ok, bytes} = Std.source(name)
        {"std/" <> name, bytes}

      "core-erlang:" <> name ->
        {:ok, bytes} = CoreErlang.source(name)
        {"core-erlang/" <> name, bytes}

      file ->
        {Muro.Gen.relative_path(root, file), File.read!(file)}
    end)
    |> Hash.files()
  end

  defp effective_book_root(abs_book, root) when is_binary(root) and root != "" do
    abs_root = Path.expand(root)
    rel = Muro.Gen.relative_path(abs_root, abs_book)

    if String.starts_with?(rel, "..") do
      Manifest.find_root(abs_book) || Path.dirname(abs_book)
    else
      abs_root
    end
  end

  defp effective_book_root(abs_book, _root) do
    Manifest.find_root(abs_book) || Path.dirname(abs_book)
  end

  defp walk_book_sources("std:" <> name = id, seen, acc, root) do
    if MapSet.member?(seen, id) do
      {acc, seen}
    else
      case Std.source(name) do
        {:ok, bytes} ->
          follow_parsed(id, bytes, MapSet.put(seen, id), [id | acc], root)

        :error ->
          {acc, seen}
      end
    end
  end

  defp walk_book_sources("core-erlang:" <> name = id, seen, acc, root) do
    if MapSet.member?(seen, id) do
      {acc, seen}
    else
      case CoreErlang.source(name) do
        {:ok, bytes} ->
          follow_parsed(id, bytes, MapSet.put(seen, id), [id | acc], root)

        :error ->
          {acc, seen}
      end
    end
  end

  defp walk_book_sources(path, seen, acc, root) do
    cond do
      MapSet.member?(seen, path) ->
        {acc, seen}

      not File.regular?(path) ->
        {acc, seen}

      true ->
        case File.read(path) do
          {:ok, bytes} ->
            follow_parsed(path, bytes, MapSet.put(seen, path), [path | acc], root)

          {:error, _} ->
            {acc, seen}
        end
    end
  end

  defp follow_parsed(id_or_path, bytes, seen, acc, root) do
    case Parser.parse(bytes) do
      {:ok, decls} ->
        targets =
          Enum.flat_map(decls, fn
            %{kind: :import, path: rel} when is_binary(rel) ->
              resolve_walk_import(id_or_path, rel, root)

            _ ->
              []
          end)

        Enum.reduce(targets, {acc, seen}, fn next, {a, s} ->
          walk_book_sources(next, s, a, root)
        end)

      {:error, _} ->
        {acc, seen}
    end
  end

  defp resolve_walk_import(from, rel, root) do
    case Load.classify_import(rel) do
      {:std, name} ->
        [Std.id(name)]

      {:core_erlang, name} ->
        [CoreErlang.id(name)]

      {:pkg, name, pkg_rel} when is_binary(root) ->
        [Path.join([root, "muro_deps", name | String.split(pkg_rel, "/")])]

      :relative ->
        cond do
          Std.std_id?(from) ->
            case Std.relative(from, rel) do
              {:ok, name} -> [Std.id(name)]
              :escape -> []
            end

          CoreErlang.id?(from) ->
            case CoreErlang.relative(from, rel) do
              {:ok, name} -> [CoreErlang.id(name)]
              :escape -> []
            end

          true ->
            [Path.expand(rel, Path.dirname(from))]
        end

      _ ->
        []
    end
  end

  defp contains_hole?(:hole), do: true
  defp contains_hole?({:hole, _}), do: true

  defp contains_hole?(t) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.any?(&contains_hole?/1)
  end

  defp contains_hole?(l) when is_list(l), do: Enum.any?(l, &contains_hole?/1)

  defp contains_hole?(m) when is_map(m) do
    m |> Map.values() |> Enum.any?(&contains_hole?/1)
  end

  defp contains_hole?(_), do: false

  defp strip_locs(m) when is_map(m) do
    m
    |> Map.drop([:loc, :extent, :file])
    |> Map.new(fn {k, v} -> {k, strip_locs(v)} end)
  end

  defp strip_locs(t) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.map(&strip_locs/1) |> List.to_tuple()
  end

  defp strip_locs(l) when is_list(l), do: Enum.map(l, &strip_locs/1)
  defp strip_locs(other), do: other

  defp render_string_list(strs) when is_list(strs) do
    List.foldr(strs, "sl_nil", fn s, acc ->
      "(sl_cons #{muro_str(s)} #{acc})"
    end)
  end

  defp muro_str(s) when is_binary(s) do
    escaped =
      s
      |> String.graphemes()
      |> Enum.map_join(fn
        "\\" -> "\\\\"
        "\"" -> "\\\""
        "\n" -> "\\n"
        "\r" -> "\\r"
        "\t" -> "\\t"
        g -> g
      end)

    "\"" <> escaped <> "\""
  end

  defp safe_ident(idx, name) do
    clean =
      name
      |> String.replace(~r/[^A-Za-z0-9_]/, "_")
      |> String.trim("_")

    if clean == "", do: Integer.to_string(idx), else: "#{idx}_#{clean}"
  end

  defp find_idx!(env, x) do
    case Enum.find_index(env, &(&1 == x)) do
      nil -> throw({:hint_error, "unbound IR variable #{x}"})
      idx -> idx
    end
  end

  defp find_ctx_idx!(ctx, x) do
    case Enum.find_index(ctx, fn {nm, _} -> nm == x end) do
      nil -> throw({:hint_error, "unbound IR context variable #{x}"})
      idx -> idx
    end
  end

  defp count_coverage(coverage) do
    Enum.reduce(
      coverage,
      %{validated: 0, validated_conditional: 0, tested_only: 0},
      fn %{status: status}, acc -> Map.update!(acc, status, &(&1 + 1)) end
    )
  end

  defp read_bytes(path) do
    case File.read(path) do
      {:ok, bytes} -> {:ok, bytes}
      {:error, reason} -> {:error, "cannot read #{path}: #{inspect(reason)}"}
    end
  end

  defp load_or_reuse_book(book_path, opts) do
    case Keyword.fetch(opts, :raw_book) do
      {:ok, raw_book} when is_list(raw_book) -> {:ok, raw_book}
      _ -> Load.file(book_path, load_opts(opts))
    end
  end

  defp load_opts(opts) do
    fuel = Keyword.get(opts, :fuel, Check.default_fuel())
    root = Keyword.get(opts, :root)
    [fuel: fuel] ++ if(is_binary(root), do: [root: root], else: [])
  end

  defp running_version do
    case Application.spec(:muro, :vsn) do
      vsn when is_list(vsn) -> List.to_string(vsn)
      _ -> Mix.Tasks.Muro.version()
    end
  end

  defp format_validation_failure(msg) when is_binary(msg) do
    if String.starts_with?(msg, "core:validate:") do
      msg
    else
      "core:validate: emitter validation failed: " <> msg
    end
  end
end
