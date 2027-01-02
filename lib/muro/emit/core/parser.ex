defmodule Muro.Emit.Core.Parser do
  @moduledoc """
  Trusted Core Erlang parser for certificate generation and anti-spoofing audits.

  Scans and parses a `.core` file using OTP's `:core_scan` and `:core_parse`,
  then translates the `:cerl` module into the exact de Bruijn `CMod` AST data
  representation of `core-erlang/kernel.muro`.

  Binder ordering matches `kernel.muro` (`cenv_bind_list`, `cenv_bind_cvals`,
  and `pmatch` / `pmatch_pats`): left-to-right variables are pushed onto the
  head of `cenv`, so in `fun (_A, _B)` or `<{_A, _B}>`, `_A` is pushed first
  and `_B` is pushed second (`_B` is de Bruijn index `0`, `_A` is index `1`).
  """

  @doc """
  Parse Core Erlang source text into `{:ok, %{cmod: cmod_term, exports: exports}}`
  or `{:error, message}`.

  `cmod_term` is an Elixir term mirroring `core-erlang/kernel.muro` constructors:
  `{:c_mod, mod_name, [{:c_fun, name, arity, cexpr}, ...]}`.
  `exports` is a list of `{name, arity}` pairs from the module header.
  """
  def parse_module(core_source) when is_binary(core_source) do
    case :core_scan.string(String.to_charlist(core_source)) do
      {:ok, tokens, _end_line} ->
        case :core_parse.parse(tokens) do
          {:ok, cerl_mod} ->
            translate_module(cerl_mod)

          {:error, {line, mod, err}} ->
            {:error, "core:parse:#{line}: #{IO.iodata_to_binary(mod.format_error(err))}"}
        end

      {:error, {line, mod, err}, _loc} ->
        {:error, "core:scan:#{line}: #{IO.iodata_to_binary(mod.format_error(err))}"}
    end
  end

  @doc """
  Parse Core Erlang source text into `{:ok, cmod_term}` or `{:error, message}`.

  `cmod_term` is an Elixir term mirroring `core-erlang/kernel.muro` constructors:
  `{:c_mod, mod_name, [{:c_fun, name, arity, cexpr}, ...]}`.
  """
  def parse_string(core_source) when is_binary(core_source) do
    with {:ok, %{cmod: cmod}} <- parse_module(core_source) do
      {:ok, cmod}
    end
  end

  @doc """
  Parse a `.core` file from disk into `{:ok, cmod_term}` or `{:error, message}`.
  """
  def parse_file(path) when is_binary(path) do
    case File.read(path) do
      {:ok, bytes} -> parse_string(bytes)
      {:error, reason} -> {:error, "cannot read #{path}: #{inspect(reason)}"}
    end
  end

  defp translate_module(cerl_mod) do
    try do
      unless :cerl.is_c_module(cerl_mod) do
        throw({:core_translate, "input is not a Core Erlang module"})
      end

      mod_name = atom_str!(:cerl.module_name(cerl_mod))

      {funs, defined_set} =
        cerl_mod
        |> :cerl.module_defs()
        |> Enum.map_reduce(MapSet.new(), fn {fname_node, fun_node}, seen ->
          fname = Atom.to_string(:cerl.fname_id(fname_node))
          arity = :cerl.fname_arity(fname_node)
          sig = {fname, arity}

          if MapSet.member?(seen, sig) do
            throw(
              {:core_translate, "duplicate Core Erlang function definition #{fname}/#{arity}"}
            )
          end

          vars = Enum.map(:cerl.fun_vars(fun_node), &:cerl.var_name/1)

          if length(vars) != arity do
            throw({:core_translate, "arity mismatch on #{fname}/#{arity}"})
          end

          check_distinct_binders!(vars, "Core Erlang function #{fname}/#{arity} parameter list")

          # Push left-to-right onto empty stack so the last parameter is index 0.
          env = Enum.reduce(vars, [], fn v, acc -> [v | acc] end)
          body = translate_expr(:cerl.fun_body(fun_node), env)
          {{:c_fun, fname, arity, body}, MapSet.put(seen, sig)}
        end)

      exports = translate_exports!(cerl_mod, defined_set)
      check_core_lint!(cerl_mod)

      {:ok, %{cmod: {:c_mod, mod_name, funs}, exports: exports}}
    catch
      {:core_translate, msg} -> {:error, msg}
    end
  end

  defp translate_exports!(cerl_mod, defined_set) do
    {exports, _seen} =
      cerl_mod
      |> :cerl.module_exports()
      |> Enum.map_reduce(MapSet.new(), fn exp_node, seen ->
        ename = Atom.to_string(:cerl.fname_id(exp_node))
        earity = :cerl.fname_arity(exp_node)
        sig = {ename, earity}

        if MapSet.member?(seen, sig) do
          throw({:core_translate, "duplicate Core Erlang export #{ename}/#{earity}"})
        end

        unless MapSet.member?(defined_set, sig) do
          throw(
            {:core_translate, "exported Core Erlang function #{ename}/#{earity} is not defined"}
          )
        end

        {sig, MapSet.put(seen, sig)}
      end)

    exports
  end

  defp check_core_lint!(cerl_mod) do
    case :core_lint.module(cerl_mod) do
      {:ok, _warns} ->
        :ok

      {:error, errs, _warns} ->
        detail =
          case errs do
            [{_mod, [{_loc, lint_mod, err} | _]} | _] ->
              IO.iodata_to_binary(lint_mod.format_error(err))

            other ->
              inspect(other)
          end

        throw({:core_translate, "core_lint: #{detail}"})
    end
  end

  defp check_distinct_binders!(vars, where) do
    if length(vars) != length(Enum.uniq(vars)) do
      throw({:core_translate, "duplicate binder variable in #{where}"})
    end
  end

  defp translate_expr(node, env) do
    case :cerl.type(node) do
      :literal ->
        translate_literal(:cerl.concrete(node))

      :var ->
        case :cerl.var_name(node) do
          {fname, arity} when is_atom(fname) and is_integer(arity) ->
            {:ce_call, "muro__unsupported_cerl", "funref", []}

          vname ->
            case find_de_bruijn(env, vname, 0) do
              {:ok, idx} -> {:ce_var, idx}
              :error -> throw({:core_translate, "unbound Core Erlang variable #{inspect(vname)}"})
            end
        end

      :cons ->
        h = translate_expr(:cerl.cons_hd(node), env)
        t = translate_expr(:cerl.cons_tl(node), env)
        {:ce_cons, h, t}

      :tuple ->
        es = Enum.map(:cerl.tuple_es(node), &translate_expr(&1, env))
        {:ce_tuple, es}

      :values ->
        es = Enum.map(:cerl.values_es(node), &translate_expr(&1, env))
        {:ce_values, es}

      :let ->
        vars = Enum.map(:cerl.let_vars(node), &:cerl.var_name/1)
        check_distinct_binders!(vars, "Core Erlang let binding")
        rhs = translate_expr(:cerl.let_arg(node), env)

        case vars do
          [v] ->
            body = translate_expr(:cerl.let_body(node), [v | env])
            {:ce_let, rhs, body}

          many ->
            env1 = Enum.reduce(many, env, fn v, acc -> [v | acc] end)
            body = translate_expr(:cerl.let_body(node), env1)
            {:ce_letn, length(many), rhs, body}
        end

      :seq ->
        a = translate_expr(:cerl.seq_arg(node), env)
        b = translate_expr(:cerl.seq_body(node), env)
        {:ce_seq, a, b}

      :case ->
        arg = :cerl.case_arg(node)
        clauses = Enum.map(:cerl.case_clauses(node), &translate_clause(&1, env))

        if :cerl.type(arg) == :values do
          scruts = Enum.map(:cerl.values_es(arg), &translate_expr(&1, env))
          {:ce_mcase, scruts, clauses}
        else
          scrut = translate_expr(arg, env)
          {:ce_case, scrut, clauses}
        end

      :apply ->
        op = :cerl.apply_op(node)
        args = Enum.map(:cerl.apply_args(node), &translate_expr(&1, env))

        if :cerl.type(op) == :var and
             match?({f, a} when is_atom(f) and is_integer(a), :cerl.var_name(op)) do
          {fname, arity} = :cerl.var_name(op)
          {:ce_apply, Atom.to_string(fname), arity, args}
        else
          # First-class closure application (used only by tested_only higher-order runs).
          {:ce_call, "muro__unsupported_cerl", "apply_fun", args}
        end

      :call ->
        mod_node = :cerl.call_module(node)
        fun_node = :cerl.call_name(node)
        args = Enum.map(:cerl.call_args(node), &translate_expr(&1, env))

        if :cerl.is_literal(mod_node) and is_atom(:cerl.concrete(mod_node)) and
             :cerl.is_literal(fun_node) and is_atom(:cerl.concrete(fun_node)) do
          {:ce_call, Atom.to_string(:cerl.concrete(mod_node)),
           Atom.to_string(:cerl.concrete(fun_node)), args}
        else
          {:ce_call, "muro__unsupported_cerl", "dynamic_call", args}
        end

      :primop ->
        name = atom_str!(:cerl.primop_name(node))
        {:ce_fail, name}

      :map ->
        arg = :cerl.map_arg(node)

        entries =
          Enum.map(:cerl.map_es(node), fn pair ->
            op =
              case :cerl.concrete(:cerl.map_pair_op(pair)) do
                :assoc -> :cm_assoc
                :exact -> :cm_exact
              end

            k = translate_expr(:cerl.map_pair_key(pair), env)
            v = translate_expr(:cerl.map_pair_val(pair), env)
            {op, k, v}
          end)

        if :cerl.is_literal(arg) and :cerl.concrete(arg) == %{} and entries == [] do
          :ce_map_empty
        else
          base =
            if :cerl.is_literal(arg) and :cerl.concrete(arg) == %{} do
              :ce_map_empty
            else
              translate_expr(arg, env)
            end

          {:ce_map, base, entries}
        end

      :fun ->
        fvars = Enum.map(:cerl.fun_vars(node), &:cerl.var_name/1)
        check_distinct_binders!(fvars, "Core Erlang fun parameter list")
        env1 = Enum.reduce(fvars, env, fn v, acc -> [v | acc] end)
        _ = translate_expr(:cerl.fun_body(node), env1)
        {:ce_call, "muro__unsupported_cerl", "fun", []}

      # Non-kernel Core Erlang nodes (e.g. `:binary` in tested_only runs)
      # translate deterministically to an unhandled external call tag that
      # `recon_ce` never produces, so any occurrence in an in-scope function
      # fails certificate checking immediately.
      other ->
        {:ce_call, "muro__unsupported_cerl", Atom.to_string(other), []}
    end
  end

  defp translate_clause(clause_node, env) do
    pat_nodes = :cerl.clause_pats(clause_node)
    check_distinct_pat_vars!(pat_nodes)
    {pats, env1} = translate_pats(pat_nodes, env)
    guard = translate_expr(:cerl.clause_guard(clause_node), env1)
    body = translate_expr(:cerl.clause_body(clause_node), env1)
    {:c_clause, pats, guard, body}
  end

  defp check_distinct_pat_vars!(pat_nodes) do
    vars = Enum.reduce(pat_nodes, [], &collect_pat_vars/2)

    if length(vars) != length(Enum.uniq(vars)) do
      throw({:core_translate, "duplicate pattern variable in Core Erlang clause"})
    end
  end

  defp collect_pat_vars(node, acc) do
    case :cerl.type(node) do
      :var ->
        [:cerl.var_name(node) | acc]

      :alias ->
        vname = :cerl.var_name(:cerl.alias_var(node))
        collect_pat_vars(:cerl.alias_pat(node), [vname | acc])

      :cons ->
        acc1 = collect_pat_vars(:cerl.cons_hd(node), acc)
        collect_pat_vars(:cerl.cons_tl(node), acc1)

      :tuple ->
        Enum.reduce(:cerl.tuple_es(node), acc, &collect_pat_vars/2)

      _ ->
        acc
    end
  end

  defp translate_pats(pat_nodes, env) do
    Enum.map_reduce(pat_nodes, env, &translate_pat/2)
  end

  defp translate_pat(node, env) do
    case :cerl.type(node) do
      :var ->
        # In Core Erlang, `_` is an ordinary bindable variable that shadows any
        # outer `_` and cannot appear twice in the same pattern list.
        vname = :cerl.var_name(node)
        {:cp_var, [vname | env]}

      :alias ->
        vname = :cerl.var_name(:cerl.alias_var(node))
        env1 = [vname | env]
        {inner, env2} = translate_pat(:cerl.alias_pat(node), env1)
        {{:cp_alias, inner}, env2}

      :literal ->
        {translate_pat_literal(:cerl.concrete(node)), env}

      :cons ->
        {h, env1} = translate_pat(:cerl.cons_hd(node), env)
        {t, env2} = translate_pat(:cerl.cons_tl(node), env1)
        {{:cp_cons, h, t}, env2}

      :tuple ->
        {ps, env1} = translate_pats(:cerl.tuple_es(node), env)
        {{:cp_tuple, ps}, env1}

      other ->
        throw({:core_translate, "unsupported Core Erlang pattern #{inspect(other)}"})
    end
  end

  defp translate_literal(n) when is_integer(n), do: {:ce_int, cint_of_integer(n)}
  defp translate_literal(a) when is_atom(a), do: {:ce_atom, Atom.to_string(a)}
  defp translate_literal([]), do: :ce_nil

  defp translate_literal([h | t]),
    do: {:ce_cons, translate_literal(h), translate_literal(t)}

  defp translate_literal(tuple) when is_tuple(tuple) do
    es = tuple |> Tuple.to_list() |> Enum.map(&translate_literal/1)
    {:ce_tuple, es}
  end

  defp translate_literal(map) when is_map(map) and map_size(map) == 0, do: :ce_map_empty

  defp translate_literal(map) when is_map(map) do
    entries =
      map
      |> Map.to_list()
      |> Enum.sort()
      |> Enum.map(fn {k, v} -> {:cm_assoc, translate_literal(k), translate_literal(v)} end)

    {:ce_map, :ce_map_empty, entries}
  end

  defp translate_literal(other) do
    {:ce_call, "muro__unsupported_cerl", "literal",
     [
       {:ce_atom, inspect(other)}
     ]}
  end

  defp translate_pat_literal(n) when is_integer(n), do: {:cp_int, cint_of_integer(n)}
  defp translate_pat_literal(a) when is_atom(a), do: {:cp_atom, Atom.to_string(a)}
  defp translate_pat_literal([]), do: :cp_nil

  defp translate_pat_literal([h | t]),
    do: {:cp_cons, translate_pat_literal(h), translate_pat_literal(t)}

  defp translate_pat_literal(tuple) when is_tuple(tuple) do
    ps = tuple |> Tuple.to_list() |> Enum.map(&translate_pat_literal/1)
    {:cp_tuple, ps}
  end

  defp translate_pat_literal(other) do
    throw({:core_translate, "unsupported Core Erlang pattern literal #{inspect(other)}"})
  end

  @doc false
  def cint_of_integer(n) when is_integer(n) and n >= 0, do: {:ci_pos, n}
  def cint_of_integer(n) when is_integer(n) and n < 0, do: {:ci_neg1, -n - 1}

  defp atom_str!(node) do
    if :cerl.is_literal(node) and is_atom(:cerl.concrete(node)) do
      Atom.to_string(:cerl.concrete(node))
    else
      throw({:core_translate, "expected Core Erlang literal atom, got #{inspect(node)}"})
    end
  end

  defp find_de_bruijn([], _target, _idx), do: :error
  defp find_de_bruijn([target | _rest], target, idx), do: {:ok, idx}
  defp find_de_bruijn([_other | rest], target, idx), do: find_de_bruijn(rest, target, idx + 1)
end
