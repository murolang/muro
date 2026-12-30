defmodule Muro.Lower.RustVerified do
  @moduledoc """
  Untrusted Elixir adapter and target-term printer around the verified Muro
  Rust-lowering core (`Muro.Lower.RustVerified.RustCore`, emitted from
  `examples/lower-rust-verified/rust-core.muro`).

  Trust boundary:
  - `Muro.Lower.Rust.Lexer` and `Muro.Lower.Rust.Parser` (Rust text -> syntax tree): untrusted.
  - `adapt_items/1` (parser syntax tree -> Muro `PProg` data value): untrusted.
  - `Muro.Lower.RustVerified.RustCore` (`resolve_pexpr`, `infer_rust`, `translate_expr`,
    `translate_fn`, `lower_pexpr`, `lower_pfn`, `lower_pprog`): emitted from Muro `run`
    definitions whose core translation `translate-expr` / `translate-fn` is proved
    semantics-preserving in `examples/lower-rust-verified/rust-core.muro`.
  - `print_tprog/3` (target `TProg` data value -> Muro `.muro` source text): untrusted.
  """

  alias Muro.Lower.Rust.{Names, Parser}
  alias Muro.Lower.RustVerified.RustCore

  @u8_max 255
  @u32_max 4_294_967_295
  @u64_max 18_446_744_073_709_551_615
  @u64_mod 18_446_744_073_709_551_616
  @i64_max 9_223_372_036_854_775_807
  @i64_min_abs 9_223_372_036_854_775_808
  @int_widths [:u8, :u32, :u64, :i64]
  @unsupported_int_suffixes MapSet.new(~w(i8 i16 i32 i128 isize u16 u128 usize))

  @wrapping_bin_ops %{
    "wrapping_add" => :rwAdd,
    "wrapping_sub" => :rwSub,
    "wrapping_mul" => :rwMul
  }

  @checked_bin_ops %{
    "checked_add" => :rcAdd,
    "checked_sub" => :rcSub,
    "checked_mul" => :rcMul,
    "checked_div" => :rcDiv,
    "checked_rem" => :rcRem
  }

  @bit_bin_ops %{
    bitand: :rbAnd,
    bitor: :rbOr,
    bitxor: :rbXor
  }

  @cmp_ops %{
    eq: :rcmpEq,
    ne: :rcmpNe,
    lt: :rcmpLt,
    le: :rcmpLe,
    gt: :rcmpGt,
    ge: :rcmpGe
  }

  @doc """
  Parse Rust source with the PR #544 parser, adapt first-slice items to Muro's
  `PProg`, run the emitted verified translator `RustCore.lower_pprog/1`, and
  print Muro `.muro` source text.
  """
  @spec lower(String.t(), keyword()) :: {:ok, String.t()} | {:error, String.t()}
  def lower(source, opts \\ []) when is_binary(source) do
    with {:ok, items} <- Parser.parse(source) do
      lower_items(items, opts)
    end
  end

  @doc """
  Lower already-parsed PR #544 syntax-tree items through `RustCore.lower_pprog/1`
  and print Muro `.muro` source text.
  """
  @spec lower_items([term()], keyword()) :: {:ok, String.t()} | {:error, String.t()}
  def lower_items(items, opts \\ []) when is_list(items) do
    with {:ok, {pprog, top_names}} <- adapt_items(items),
         {:ok, tprog} <- run_verified_lowerer(pprog) do
      {:ok, print_tprog(tprog, top_names, opts)}
    end
  end

  defp run_verified_lowerer(pprog) do
    case RustCore.lower_pprog(pprog) do
      {:someTProg, tprog} -> {:ok, tprog}
      :noTProg -> {:error, "verified Muro type-checker/elaborator rejected program"}
    end
  end

  # -- Untrusted Adapter: PR #544 Parser AST -> Muro PProg --------------------

  @doc """
  Convert first-slice PR #544 parser AST items (`:const` and `:fn`) into a Muro
  `PProg` data value and the set of claimed top-level Muro definition names.
  """
  @spec adapt_items([term()]) :: {:ok, {term(), MapSet.t(String.t())}} | {:error, String.t()}
  def adapt_items(items) when is_list(items) do
    with {:ok, raw} <- collect_first_slice_items(items),
         {const_names, fn_names, top_names} <- assign_top_names(raw),
         {:ok, const_pfns} <- adapt_consts(raw, const_names),
         {:ok, fn_pfns} <- adapt_fns(raw, fn_names) do
      pprog = list_to_pprog(const_pfns ++ fn_pfns)
      {:ok, {pprog, top_names}}
    end
  end

  defp collect_first_slice_items(items) do
    init = %{const_order: [], consts: %{}, fn_order: [], fns: %{}}

    Enum.reduce_while(items, {:ok, init}, fn item, {:ok, acc} ->
      case item do
        {:struct, %{name: name, span: span}} ->
          {:halt, err(span, "struct '#{name}' is outside the first verified slice")}

        {:enum, %{name: name, span: span}} ->
          {:halt, err(span, "enum '#{name}' is outside the first verified slice")}

        {:const, %{name: name, span: span} = decl} ->
          if Map.has_key?(acc.consts, name) or Map.has_key?(acc.fns, name) do
            {:halt, err(span, "duplicate declaration '#{name}'")}
          else
            {:cont,
             {:ok,
              %{
                acc
                | const_order: acc.const_order ++ [name],
                  consts: Map.put(acc.consts, name, decl)
              }}}
          end

        {:fn, %{name: name, span: span} = decl} ->
          if Map.has_key?(acc.consts, name) or Map.has_key?(acc.fns, name) do
            {:halt, err(span, "duplicate declaration '#{name}'")}
          else
            {:cont,
             {:ok,
              %{
                acc
                | fn_order: acc.fn_order ++ [name],
                  fns: Map.put(acc.fns, name, decl)
              }}}
          end

        other ->
          {:halt, err(ast_span(other), "unsupported top-level item in the first verified slice")}
      end
    end)
  end

  defp assign_top_names(raw) do
    taken = MapSet.new()

    {const_names, taken} =
      Enum.reduce(raw.const_order, {%{}, taken}, fn name, {map, tk} ->
        {mname, tk} = Names.claim(Names.def_base(name), tk)
        {Map.put(map, name, mname), tk}
      end)

    {fn_names, taken} =
      Enum.reduce(raw.fn_order, {%{}, taken}, fn name, {map, tk} ->
        {mname, tk} = Names.claim(Names.def_base(name), tk)
        {Map.put(map, name, mname), tk}
      end)

    {const_names, fn_names, taken}
  end

  defp adapt_consts(raw, const_names) do
    top_decls = MapSet.new(raw.const_order ++ raw.fn_order)

    Enum.reduce_while(raw.const_order, {:ok, []}, fn name, {:ok, acc} ->
      decl = Map.fetch!(raw.consts, name)
      mname = Map.fetch!(const_names, name)

      with {:ok, rty} <- adapt_type(decl.type),
           ret_ty = simple_ty(decl.type),
           env =
             %{
               stack: [],
               ty_env: :tyNil,
               tail?: false,
               ret_ty: ret_ty,
               expected_ty: nil,
               infer_arms: false,
               top_decls: top_decls
             }
             |> with_expected(ret_ty),
           :ok <- body_check(env, decl.value, ret_ty),
           {:ok, body_p} <- adapt_expr(env, decl.value) do
        pfn = {:mkPFn, true, mname, :paramNil, rty, body_p}
        {:cont, {:ok, [pfn | acc]}}
      else
        {:error, _} = e -> {:halt, e}
      end
    end)
    |> case do
      {:ok, rev} -> {:ok, Enum.reverse(rev)}
      err -> err
    end
  end

  defp adapt_fns(raw, fn_names) do
    top_decls = MapSet.new(raw.const_order ++ raw.fn_order)

    Enum.reduce_while(raw.fn_order, {:ok, []}, fn name, {:ok, acc} ->
      decl = Map.fetch!(raw.fns, name)
      mname = Map.fetch!(fn_names, name)

      with :ok <- check_unique_params(decl.params, name),
           {:ok, {rparams, stack}} <- adapt_params(decl.params),
           {:ok, ret_rty} <- adapt_type(decl.ret),
           param_list = list_to_param_list(rparams),
           ret_ty = simple_ty(decl.ret),
           env =
             %{
               stack: stack,
               ty_env: RustCore.params_to_ctx(param_list),
               tail?: true,
               ret_ty: ret_ty,
               expected_ty: nil,
               infer_arms: false,
               top_decls: top_decls
             }
             |> with_expected(ret_ty),
           :ok <- body_check(env, decl.body, ret_ty),
           {:ok, body_p} <- adapt_expr(env, decl.body) do
        pfn = {:mkPFn, false, mname, param_list, ret_rty, body_p}
        {:cont, {:ok, [pfn | acc]}}
      else
        {:error, _} = e -> {:halt, e}
      end
    end)
    |> case do
      {:ok, rev} -> {:ok, Enum.reverse(rev)}
      err -> err
    end
  end

  defp check_unique_params(params, fn_name) do
    Enum.reduce_while(params, MapSet.new(), fn %{name: pname, span: span}, seen ->
      cond do
        pname == "_" ->
          {:cont, seen}

        MapSet.member?(seen, pname) ->
          {:halt, err(span, "duplicate parameter '#{pname}' in function '#{fn_name}'")}

        true ->
          {:cont, MapSet.put(seen, pname)}
      end
    end)
    |> case do
      {:error, _} = e -> e
      _ -> :ok
    end
  end

  # Note: `params-to-ctx` pushes parameters left-to-right onto an accumulator,
  # so the last parameter is at de Bruijn index 0.
  defp adapt_params(params) do
    Enum.reduce_while(params, {:ok, {[], []}}, fn %{name: pname, type: pty},
                                                  {:ok, {acc_ps, stack}} ->
      case adapt_type(pty) do
        {:ok, rty} ->
          if pname == "_" do
            {:cont, {:ok, {[{:mkRParam, false, "_", rty} | acc_ps], [:anon | stack]}}}
          else
            {:cont,
             {:ok,
              {[{:mkRParam, true, pname, rty} | acc_ps], [{:var, pname, simple_ty(pty)} | stack]}}}
          end

        {:error, _} = e ->
          {:halt, e}
      end
    end)
    |> case do
      {:ok, {rev_ps, stack}} -> {:ok, {Enum.reverse(rev_ps), stack}}
      err -> err
    end
  end

  defp adapt_type({:u8, _}), do: {:ok, {:rtyInt, :wU8}}
  defp adapt_type({:u32, _}), do: {:ok, {:rtyInt, :wU32}}
  defp adapt_type({:u64, _}), do: {:ok, {:rtyInt, :wU64}}
  defp adapt_type({:i64, _}), do: {:ok, {:rtyInt, :wI64}}
  defp adapt_type({:bool, _}), do: {:ok, :rtyBool}
  defp adapt_type({:unit, _}), do: {:ok, :rtyUnit}

  defp adapt_type({:option, inner, span}) do
    case adapt_type(inner) do
      {:ok, {:rtyInt, w}} ->
        {:ok, {:rtyOpt, w}}

      {:ok, _} ->
        err(
          span,
          "only Option<u8>, Option<u32>, Option<u64>, and Option<i64> are in the first verified slice"
        )

      {:error, _} = e ->
        e
    end
  end

  defp adapt_type({:box, _, span}),
    do: err(span, "Box<T> is outside the first verified slice")

  defp adapt_type({:tuple, _, span}),
    do: err(span, "tuple types are outside the first verified slice")

  defp adapt_type({:named, name, span}),
    do: err(span, "user-defined type '#{name}' is outside the first verified slice")

  defp adapt_type(other),
    do: err(ast_span(other), "unsupported type in the first verified slice")

  defp simple_ty({:u8, _}), do: :u8
  defp simple_ty({:u32, _}), do: :u32
  defp simple_ty({:u64, _}), do: :u64
  defp simple_ty({:i64, _}), do: :i64
  defp simple_ty({:bool, _}), do: :bool
  defp simple_ty({:unit, _}), do: :unit
  defp simple_ty({:option, inner, _}), do: {:option, simple_ty(inner)}
  defp simple_ty(_), do: :unknown

  # An annotation wins. A bare `let y = x` copies `x`'s type (including bool
  # expressions such as comparisons, `!`, `&&`, and `||`) so downstream checks
  # see the same binding type as the #544 lowerer.
  defp let_binding_ty(_env, ast, _rhs) when not is_nil(ast), do: simple_ty(ast)

  defp let_binding_ty(env, nil, rhs) do
    case expr_ty(env, rhs) do
      :unknown -> if cond_is_bool?(env, rhs), do: :bool, else: :unknown
      ty -> ty
    end
  end

  defp with_expected(env, exp) do
    if known_slice_ty?(exp) do
      %{env | expected_ty: exp, infer_arms: false}
    else
      %{env | expected_ty: nil, infer_arms: true}
    end
  end

  defp rty_to_simple({:rtyInt, :wU8}), do: :u8
  defp rty_to_simple({:rtyInt, :wU32}), do: :u32
  defp rty_to_simple({:rtyInt, :wU64}), do: :u64
  defp rty_to_simple({:rtyInt, :wI64}), do: :i64
  defp rty_to_simple(:rtyBool), do: :bool
  defp rty_to_simple(:rtyUnit), do: :unit
  defp rty_to_simple({:rtyOpt, :wU8}), do: {:option, :u8}
  defp rty_to_simple({:rtyOpt, :wU32}), do: {:option, :u32}
  defp rty_to_simple({:rtyOpt, :wU64}), do: {:option, :u64}
  defp rty_to_simple({:rtyOpt, :wI64}), do: {:option, :i64}

  defp simple_to_rty(:u8), do: {:ok, {:rtyInt, :wU8}}
  defp simple_to_rty(:u32), do: {:ok, {:rtyInt, :wU32}}
  defp simple_to_rty(:u64), do: {:ok, {:rtyInt, :wU64}}
  defp simple_to_rty(:i64), do: {:ok, {:rtyInt, :wI64}}
  defp simple_to_rty(:bool), do: {:ok, :rtyBool}
  defp simple_to_rty(:unit), do: {:ok, :rtyUnit}
  defp simple_to_rty({:option, :u8}), do: {:ok, {:rtyOpt, :wU8}}
  defp simple_to_rty({:option, :u32}), do: {:ok, {:rtyOpt, :wU32}}
  defp simple_to_rty({:option, :u64}), do: {:ok, {:rtyOpt, :wU64}}
  defp simple_to_rty({:option, :i64}), do: {:ok, {:rtyOpt, :wI64}}
  defp simple_to_rty(_), do: :error

  defp push_ty_env(:invalid, _rty), do: :invalid
  defp push_ty_env(ty_env, rty), do: {:tyCons, rty, ty_env}

  defp push_var_env(env, name, sty) do
    ty_env2 =
      case simple_to_rty(sty) do
        {:ok, rty} -> push_ty_env(env.ty_env, rty)
        :error -> :invalid
      end

    %{env | stack: [{:var, name, sty} | env.stack], ty_env: ty_env2}
  end

  defp core_infer_ty(_p_expr, :invalid, _opt_ann), do: :error

  defp core_infer_ty(p_expr, ty_env, opt_ann) do
    case RustCore.resolve_pexpr(p_expr, ty_env, opt_ann) do
      {:someRExpr, r_expr} ->
        case RustCore.match_let_ann(opt_ann, RustCore.infer_rust(r_expr, ty_env)) do
          {:someRTy, rty} -> {:ok, rty}
          :noRTy -> :error
        end

      :noRExpr ->
        :error
    end
  end

  defp core_simple_ty(p_expr, ty_env, opt_ann) do
    case core_infer_ty(p_expr, ty_env, opt_ann) do
      {:ok, rty} -> rty_to_simple(rty)
      :error -> :unknown
    end
  end

  defp adapt_expr(env, {:paren, inner, _}), do: adapt_expr(env, inner)
  defp adapt_expr(_env, {:bool_lit, b, _}), do: {:ok, {:pBool, b}}
  defp adapt_expr(_env, {:unit_lit, _}), do: {:ok, :pUnit}

  defp adapt_expr(_env, {:int_lit, n, suf, span}) do
    with {:ok, opt_w} <- adapt_pos_suffix(suf, span) do
      if n >= 0 and n <= @u64_max do
        {:ok, {:pPosLit, opt_w, n}}
      else
        err(span, "integer literal '#{n}' exceeds 64-bit unsigned range")
      end
    end
  end

  defp adapt_expr(_env, {:neg_lit, n, suf, span}) do
    with {:ok, opt_w} <- adapt_neg_suffix(suf, span) do
      if n >= 0 and n <= @i64_min_abs do
        {:ok, {:pNegLit, opt_w, n}}
      else
        err(span, "integer literal '-#{n}' is out of range for i64")
      end
    end
  end

  defp adapt_expr(_env, {:path, "Option", "None", _}), do: {:ok, :pNone}

  defp adapt_expr(env, {:var, name, span}) do
    case lookup_de_bruijn(env.stack, name, 0) do
      {:ok, idx} ->
        {:ok, {:pVar, idx}}

      :none when name == "None" ->
        {:ok, :pNone}

      :none ->
        if MapSet.member?(env.top_decls, name) do
          err(
            span,
            "references/calls between top-level items ('#{name}') are outside the first verified slice"
          )
        else
          err(span, "unknown variable '#{name}'")
        end
    end
  end

  defp adapt_expr(env, {:call, "Some", args, span}) do
    arg_exp =
      case env.expected_ty do
        {:option, inner} -> inner
        _ -> nil
      end

    adapt_some_call(%{env | tail?: false} |> with_expected(arg_exp), args, span)
  end

  defp adapt_expr(env, {:path_call, "Option", "Some", args, span}) do
    arg_exp =
      case env.expected_ty do
        {:option, inner} -> inner
        _ -> nil
      end

    adapt_some_call(%{env | tail?: false} |> with_expected(arg_exp), args, span)
  end

  defp adapt_expr(_env, {:call, name, _args, span}) do
    err(span, "calls between functions ('#{name}(...)') are outside the first verified slice")
  end

  defp adapt_expr(_env, {:path_call, left, right, _args, span}) do
    err(span, "'#{left}::#{right}(...)' is outside the first verified slice")
  end

  defp adapt_expr(_env, {:path, left, right, span}) do
    err(span, "'#{left}::#{right}' is outside the first verified slice")
  end

  defp adapt_expr(env, {:not, inner, _}) do
    inner_exp =
      if env.expected_ty == :bool or env.expected_ty in @int_widths,
        do: env.expected_ty,
        else: nil

    with {:ok, p_inner} <- adapt_expr(%{env | tail?: false} |> with_expected(inner_exp), inner) do
      {:ok, {:pNot, p_inner}}
    end
  end

  defp adapt_expr(env, {:bin, op, lhs, rhs, _}) when op in [:and, :or] do
    arg_env = %{env | tail?: false} |> with_expected(:bool)
    rop = if op == :and, do: :rboolAnd, else: :rboolOr

    with {:ok, pl} <- adapt_expr(arg_env, lhs),
         {:ok, pr} <- adapt_expr(arg_env, rhs) do
      {:ok, {:pBoolBin, rop, pl, pr}}
    end
  end

  defp adapt_expr(env, {:bin, op, lhs, rhs, _}) when is_map_key(@bit_bin_ops, op) do
    hint = if env.expected_ty in @int_widths, do: env.expected_ty, else: nil
    rop = Map.fetch!(@bit_bin_ops, op)

    with {:ok, {pl, pr}} <- adapt_int_pair(%{env | tail?: false}, lhs, rhs, hint) do
      {:ok, {:pBitBin, rop, pl, pr}}
    end
  end

  defp adapt_expr(env, {:bin, op, lhs, rhs, _}) when is_map_key(@cmp_ops, op) do
    rop = Map.fetch!(@cmp_ops, op)

    with {:ok, {pl, pr}} <- adapt_cmp_pair(%{env | tail?: false}, lhs, rhs) do
      {:ok, {:pCmp, rop, pl, pr}}
    end
  end

  defp adapt_expr(_env, {:bin, op, _lhs, _rhs, span}) do
    err(span, "binary operator '#{op}' is outside the first verified slice")
  end

  defp adapt_expr(env, {:method_call, recv, mname, args, span}) do
    base_env = %{env | tail?: false}

    cond do
      mname == "wrapping_neg" ->
        if args != [] do
          err(span, "method 'wrapping_neg' expects 0 arguments, got #{length(args)}")
        else
          hint = if env.expected_ty in @int_widths, do: env.expected_ty, else: nil

          with {:ok, precv} <- adapt_expr(with_expected(base_env, hint), recv) do
            {:ok, {:pWrapNeg, precv}}
          end
        end

      Map.has_key?(@wrapping_bin_ops, mname) ->
        if length(args) != 1 do
          err(span, "method '#{mname}' expects 1 argument, got #{length(args)}")
        else
          [arg] = args
          rop = Map.fetch!(@wrapping_bin_ops, mname)
          hint = if env.expected_ty in @int_widths, do: env.expected_ty, else: nil

          with {:ok, {pl, pr}} <- adapt_int_pair(base_env, recv, arg, hint) do
            {:ok, {:pWrapBin, rop, pl, pr}}
          end
        end

      Map.has_key?(@checked_bin_ops, mname) ->
        if length(args) != 1 do
          err(span, "method '#{mname}' expects 1 argument, got #{length(args)}")
        else
          [arg] = args
          rop = Map.fetch!(@checked_bin_ops, mname)

          hint =
            case env.expected_ty do
              {:option, inner} -> inner
              _ -> nil
            end

          with {:ok, {pl, pr}} <- adapt_int_pair(base_env, recv, arg, hint) do
            {:ok, {:pCheckBin, rop, pl, pr}}
          end
        end

      true ->
        err(
          span,
          "method call '.#{mname}(...)' is not supported (only integer wrapping_{add,sub,mul,neg} and checked_{add,sub,mul,div,rem} are supported)"
        )
    end
  end

  defp adapt_expr(env, {:return, expr_or_nil, span}) do
    if not env.tail? do
      err(span, "non-tail 'return' is not supported")
    else
      case expr_or_nil do
        nil -> {:ok, :pUnit}
        expr -> adapt_expr(%{env | tail?: false} |> with_expected(env.ret_ty), expr)
      end
    end
  end

  defp adapt_expr(env, {:if, cond_e, then_b, else_b, _}) do
    with {:ok, pc} <- adapt_expr(%{env | tail?: false} |> with_expected(:bool), cond_e),
         {:ok, {pt, pe}} <- adapt_if_branches(env, then_b, else_b) do
      {:ok, {:pIf, pc, pt, pe}}
    end
  end

  defp adapt_expr(env, {:block, stmts, tail_expr, span}) do
    {stmts, tail_expr} = promote_trailing_return(stmts, tail_expr)
    adapt_block_stmts(env, stmts, tail_expr, span)
  end

  defp adapt_expr(env, {:match, scrut, arms, span}) do
    # A scrutinee is typed with no expected type. `infer_arms` stays on for
    # that nested match so its arm error is reported before the outer patterns.
    with {:ok, p_scrut} <- adapt_expr(%{env | tail?: false} |> with_expected(nil), scrut) do
      adapt_match(env, scrut, p_scrut, arms, span)
    end
  end

  defp adapt_expr(_env, {tag, _, span}) when tag in [:deref, :tuple_lit],
    do: err(span, "'#{tag}' is outside the first verified slice")

  defp adapt_expr(_env, {tag, _, _, span}) when tag in [:field, :tuple_index],
    do: err(span, "'#{tag}' is outside the first verified slice")

  defp adapt_expr(_env, {tag, _, _, _, span}) when tag in [:struct_lit, :variant_struct_lit],
    do: err(span, "'#{tag}' is outside the first verified slice")

  defp adapt_expr(_env, other),
    do: err(ast_span(other), "unsupported expression in the first verified slice")

  defp adapt_some_call(env, [arg], _span) do
    with {:ok, p_arg} <- adapt_expr(env, arg) do
      {:ok, {:pSome, p_arg}}
    end
  end

  defp adapt_some_call(_env, args, span) do
    err(span, "Some expects 1 argument, got #{length(args)}")
  end

  defp adapt_int_pair(env, lhs, rhs, hint) when hint in @int_widths do
    arg_env = with_expected(env, hint)

    with {:ok, pl} <- adapt_expr(arg_env, lhs),
         {:ok, pr} <- adapt_expr(arg_env, rhs) do
      {:ok, {pl, pr}}
    end
  end

  defp adapt_int_pair(env, lhs, rhs, nil) do
    nil_env = with_expected(env, nil)

    if unsuffixed_int?(lhs) and not unsuffixed_int?(rhs) do
      with {:ok, pr} <- adapt_expr(nil_env, rhs),
           rhs_ty = core_simple_ty(pr, env.ty_env, :noRTy),
           lhs_hint = if(rhs_ty in @int_widths, do: rhs_ty, else: nil),
           {:ok, pl} <- adapt_expr(with_expected(env, lhs_hint), lhs) do
        {:ok, {pl, pr}}
      end
    else
      with {:ok, pl} <- adapt_expr(nil_env, lhs),
           lhs_ty = core_simple_ty(pl, env.ty_env, :noRTy),
           rhs_hint = if(lhs_ty in @int_widths, do: lhs_ty, else: nil),
           {:ok, pr} <- adapt_expr(with_expected(env, rhs_hint), rhs) do
        {:ok, {pl, pr}}
      end
    end
  end

  defp adapt_cmp_pair(env, lhs, rhs) do
    nil_env = with_expected(env, nil)

    if unsuffixed_int?(lhs) and not unsuffixed_int?(rhs) do
      with {:ok, pr} <- adapt_expr(nil_env, rhs),
           rhs_ty = core_simple_ty(pr, env.ty_env, :noRTy),
           lhs_hint = if(rhs_ty in @int_widths or rhs_ty == :bool, do: rhs_ty, else: nil),
           {:ok, pl} <- adapt_expr(with_expected(env, lhs_hint), lhs) do
        {:ok, {pl, pr}}
      end
    else
      with {:ok, pl} <- adapt_expr(nil_env, lhs),
           lhs_ty = core_simple_ty(pl, env.ty_env, :noRTy),
           rhs_hint = if(lhs_ty in @int_widths or lhs_ty == :bool, do: lhs_ty, else: nil),
           {:ok, pr} <- adapt_expr(with_expected(env, rhs_hint), rhs) do
        {:ok, {pl, pr}}
      end
    end
  end

  defp adapt_if_branches(env, then_b, nil) do
    with {:ok, pt} <- adapt_expr(with_expected(env, :unit), then_b) do
      {:ok, {pt, :pUnit}}
    end
  end

  defp adapt_if_branches(env, then_b, else_b) when not is_nil(env.expected_ty) do
    with {:ok, pt} <- adapt_expr(env, then_b),
         {:ok, pe} <- adapt_expr(env, else_b) do
      {:ok, {pt, pe}}
    end
  end

  defp adapt_if_branches(env, then_b, else_b) do
    case adapt_expr(env, then_b) do
      {:ok, pt} ->
        then_ty = core_simple_ty(pt, env.ty_env, :noRTy)
        else_env = if known_slice_ty?(then_ty), do: with_expected(env, then_ty), else: env

        with {:ok, pe} <- adapt_expr(else_env, else_b) do
          {:ok, {pt, pe}}
        end

      {:error, _} = then_err ->
        case adapt_expr(env, else_b) do
          {:ok, pe} ->
            else_ty = core_simple_ty(pe, env.ty_env, :noRTy)

            if known_slice_ty?(else_ty) do
              with {:ok, pt} <- adapt_expr(with_expected(env, else_ty), then_b) do
                {:ok, {pt, pe}}
              end
            else
              then_err
            end

          {:error, _} ->
            then_err
        end
    end
  end

  defp promote_trailing_return(stmts, nil) when stmts != [] do
    case List.last(stmts) do
      {:expr_stmt, {:return, _, _} = ret_e, _} -> {Enum.drop(stmts, -1), ret_e}
      _ -> {stmts, nil}
    end
  end

  defp promote_trailing_return(stmts, tail_expr), do: {stmts, tail_expr}

  defp adapt_block_stmts(_env, [], nil, _span), do: {:ok, :pUnit}
  defp adapt_block_stmts(env, [], tail_expr, _span), do: adapt_expr(env, tail_expr)

  defp adapt_block_stmts(_env, [{:expr_stmt, {:return, _, rspan}, _} | _], _tail, _bspan) do
    err(rspan, "non-tail 'return' is not supported")
  end

  defp adapt_block_stmts(env, [{:expr_stmt, expr, _} | rest], tail_expr, bspan) do
    # A statement has no expected type. `adapt_expr` reports pattern errors
    # before `infer_error` looks at a literal or an operand.
    stmt_env = %{env | tail?: false} |> with_expected(nil)

    with {:ok, p_rhs} <- adapt_expr(stmt_env, expr),
         :ok <- infer_error(stmt_env, expr),
         env2 = %{env | stack: [:anon | env.stack], ty_env: push_ty_env(env.ty_env, :rtyUnit)},
         {:ok, p_body} <- adapt_block_stmts(env2, rest, tail_expr, bspan) do
      {:ok, {:pLet, false, "_", :noRTy, p_rhs, p_body}}
    end
  end

  defp adapt_block_stmts(env, [{:let, pat, ann_ast, rhs, lspan} | rest], tail_expr, bspan) do
    ann_res =
      case ann_ast do
        nil -> {:ok, :noRTy}
        ast -> with {:ok, rty} <- adapt_type(ast), do: {:ok, {:someRTy, rty}}
      end

    # An annotated `let` checks the right-hand side against that type.
    # An unannotated `let` infers it, so a nested match checks its arms
    # only after its patterns.
    rhs_check_env = %{env | tail?: false}
    rhs_exp = if is_nil(ann_ast), do: nil, else: simple_ty(ann_ast)
    rhs_env = with_expected(rhs_check_env, rhs_exp)

    with {:ok, opt_ann} <- ann_res,
         {:ok, p_rhs} <- adapt_expr(rhs_env, rhs),
         :ok <- rhs_constraint(rhs_check_env, ann_ast, rhs) do
      case pat do
        {:ident_pat, "None", pspan} ->
          err(pspan, "refutable pattern 'None' in 'let' is not supported")

        {:ident_pat, name, _} ->
          {b_simple, ty_env2} =
            resolve_let_binding(rhs_check_env, ann_ast, opt_ann, rhs, p_rhs)

          env2 = %{
            env
            | stack: [{:var, name, b_simple} | env.stack],
              ty_env: ty_env2
          }

          with {:ok, p_body} <- adapt_block_stmts(env2, rest, tail_expr, bspan) do
            {:ok, {:pLet, true, name, opt_ann, p_rhs, p_body}}
          end

        {:wild, _} ->
          env2 = %{env | stack: [:anon | env.stack], ty_env: push_ty_env(env.ty_env, :rtyUnit)}

          with {:ok, p_body} <- adapt_block_stmts(env2, rest, tail_expr, bspan) do
            {:ok, {:pLet, false, "_", opt_ann, p_rhs, p_body}}
          end

        {:unit_pat, pspan} ->
          with :ok <- check_unit_pat(rhs_check_env, ann_ast, rhs, pspan, p_rhs),
               :ok <- ensure_unit_opt_ann(opt_ann, pspan) do
            env2 = %{env | stack: [:anon | env.stack], ty_env: push_ty_env(env.ty_env, :rtyUnit)}

            with {:ok, p_body} <- adapt_block_stmts(env2, rest, tail_expr, bspan) do
              {:ok, {:pLet, false, "_", {:someRTy, :rtyUnit}, p_rhs, p_body}}
            end
          end

        _ ->
          err(lspan, "destructuring patterns in 'let' are outside the first verified slice")
      end
    end
  end

  defp adapt_block_stmts(_env, [stmt | _], _tail_expr, bspan) do
    err(ast_span(stmt, bspan), "unsupported statement in the first verified slice")
  end

  defp ensure_unit_opt_ann(:noRTy, _span), do: :ok
  defp ensure_unit_opt_ann({:someRTy, :rtyUnit}, _span), do: :ok

  defp ensure_unit_opt_ann({:someRTy, rty}, span),
    do:
      err(span, "unit pattern '()' does not match type '#{format_simple_ty(rty_to_simple(rty))}'")

  defp resolve_let_binding(env, _ann_ast, {:someRTy, rty}, _rhs, _p_rhs) do
    {rty_to_simple(rty), push_ty_env(env.ty_env, rty)}
  end

  defp resolve_let_binding(env, nil, :noRTy, rhs, p_rhs) do
    case core_infer_ty(p_rhs, env.ty_env, :noRTy) do
      {:ok, rty} -> {rty_to_simple(rty), push_ty_env(env.ty_env, rty)}
      :error -> {let_binding_ty(env, nil, rhs), :invalid}
    end
  end

  defp adapt_match(env, scrut, p_scrut, arms, span) do
    scrut_env = %{env | tail?: false}
    ty = scrutinee_ty(scrut_env, scrut, p_scrut)

    # The scrutinee is typed with no expected type, before its arms. An
    # operand or literal error there is reported before a pattern error.
    # Every arm and or-alternative is validated against the concrete scrutinee
    # type recovered via RustCore, and every live arm (including arms not
    # emitted at runtime) is preserved in the PExpr via `pCheckArm` so
    # RustCore verifies every live arm before acceptance.
    with :ok <- infer_error(scrut_env, scrut),
         :ok <- ensure_known_scrutinee_ty(ty, span),
         :ok <- reject_or_patterns(arms, ty),
         :ok <- ensure_matchable_scrutinee_ty(ty, span),
         :ok <- int_exhaustive(arms, ty, span),
         :ok <- check_arms_in_adapt(env, arms, ty) do
      case ty do
        {:option, inner} ->
          adapt_opt_match_preserving(env, p_scrut, arms, span, inner)

        int_ty when int_ty in @int_widths ->
          adapt_int_match_preserving(env, p_scrut, arms, span, int_ty)
      end
    end
  end

  defp ensure_known_scrutinee_ty(ty, span) do
    if known_slice_ty?(ty) do
      :ok
    else
      err(span, "cannot determine match scrutinee type in the first verified slice")
    end
  end

  defp ensure_matchable_scrutinee_ty(ty, _span) when ty in @int_widths, do: :ok
  defp ensure_matchable_scrutinee_ty({:option, inner}, _span) when inner in @int_widths, do: :ok

  defp ensure_matchable_scrutinee_ty(ty, span),
    do: err(span, "match on '#{format_simple_ty(ty)}' is outside the first verified slice")

  # The #544 lowerer type-checks each alternative of an or-pattern from left
  # to right, and stops at the first one that binds (`0 | k`, `k | true`,
  # `Some(v) | None`). A wildcard does not skip the other alternatives:
  # `_ | (a, b)` and `_ | -1` on `u64` are type errors, not a successful
  # catch-all. Suffix, sign, and range are checked against the scrutinee
  # width before `build_int_arms` stops at `_`. `0 | _` is exhaustive, and
  # `build_int_arms` stops at that catch-all. That matches rustc's reachable
  # behavior (later arms are unreachable). The #544 lowerer still emits a
  # test of those unreachable literals. A later pattern is still type-checked:
  # `0 | _ => 1, true => 2` is a boolean pattern error, not a dropped arm.
  # The unreachable arm's body is not type-checked.
  # Patterns this adapter does not classify may bind, so `pat_binds?` does
  # not treat them as non-binding.
  defp reject_or_patterns(arms, ty) do
    if known_slice_ty?(ty) do
      Enum.reduce_while(arms, :ok, fn %{pat: pat}, :ok ->
        case check_pat(pat, ty) do
          :ok -> {:cont, :ok}
          {:error, _} = e -> {:halt, e}
        end
      end)
    else
      span =
        case arms do
          [%{span: aspan} | _] -> aspan
          _ -> {1, 1}
        end

      err(span, "cannot determine match scrutinee type in the first verified slice")
    end
  end

  defp check_pat({:or_pat, subpats, span}, ty) do
    # `None` is a real binder on any non-Option scrutinee (`None | _` on `u64`).
    # It is Option's nullary constructor only when the scrutinee is Option.
    option? = match?({:option, _}, ty)

    Enum.reduce_while(subpats, :ok, fn alt, :ok ->
      case check_alt(alt, ty) do
        :ok ->
          if pat_binds?(alt, option?) do
            {:halt, err(span, "or-patterns ('|') with variable bindings are not supported")}
          else
            {:cont, :ok}
          end

        {:error, _} = e ->
          {:halt, e}
      end
    end)
  end

  # A bare integer arm (`256` on `u8`, `-1i64` on `u64`) is checked here, not
  # only when it sits inside an or-pattern. `build_int_arms` would otherwise
  # hand it to the verified core, which reports a generic rejection.
  defp check_pat({:int_pat, n, suf, span}, ty), do: check_pos_int(n, suf, ty, span)
  defp check_pat({:neg_int_pat, n, suf, span}, ty), do: check_neg_int(n, suf, ty, span)

  defp check_pat({:tuple_struct_pat, "Some", subs, span}, {:option, inner}),
    do: check_some_top_subs(subs, inner, span, "Some")

  defp check_pat({:variant_tuple_pat, "Option", "Some", subs, span}, {:option, inner}),
    do: check_some_top_subs(subs, inner, span, "Option::Some")

  defp check_pat({:variant_unit_pat, "Option", "None", _}, {:option, _}), do: :ok

  defp check_pat({:wild, span}, ty) do
    if known_slice_ty?(ty),
      do: :ok,
      else: err(span, "cannot check match pattern with unknown scrutinee type")
  end

  defp check_pat({:ident_pat, _, span}, ty) do
    if known_slice_ty?(ty),
      do: :ok,
      else: err(span, "cannot check match pattern with unknown scrutinee type")
  end

  defp check_pat({:bool_pat, _, span}, :bool),
    do: err(span, "pattern in match is outside the first verified slice")

  defp check_pat({:unit_pat, span}, :unit),
    do: err(span, "pattern in match is outside the first verified slice")

  # A top-level boolean, tuple, struct, unit, or variant arm is the same shape
  # error as that pattern inside an or. `build_int_arms` and `adapt_opt_match`
  # never see a later arm once a wildcard or an exhaustive or has matched.
  defp check_pat(pat, ty) do
    if known_slice_ty?(ty) do
      shape_error(pat, ty)
    else
      err(pat_span(pat), "cannot check match pattern with unknown scrutinee type")
    end
  end

  defp check_alt({:or_pat, _, _} = pat, ty), do: check_pat(pat, ty)
  defp check_alt({:int_pat, n, suf, span}, ty), do: check_pos_int(n, suf, ty, span)
  defp check_alt({:neg_int_pat, n, suf, span}, ty), do: check_neg_int(n, suf, ty, span)

  defp check_alt({:wild, span}, ty) do
    if known_slice_ty?(ty),
      do: :ok,
      else: err(span, "cannot check match pattern with unknown scrutinee type")
  end

  defp check_alt({:ident_pat, _, span}, ty) do
    if known_slice_ty?(ty),
      do: :ok,
      else: err(span, "cannot check match pattern with unknown scrutinee type")
  end

  defp check_alt({:tuple_struct_pat, "Some", subs, span}, {:option, inner}),
    do: check_some_subs(subs, inner, span, "Some")

  defp check_alt({:variant_tuple_pat, "Option", "Some", subs, span}, {:option, inner}),
    do: check_some_subs(subs, inner, span, "Option::Some")

  defp check_alt({:variant_unit_pat, "Option", "None", _}, {:option, _}), do: :ok

  defp check_alt({:bool_pat, _, span}, :bool),
    do: err(span, "pattern in match is outside the first verified slice")

  defp check_alt({:unit_pat, span}, :unit),
    do: err(span, "pattern in match is outside the first verified slice")

  defp check_alt(pat, ty) do
    if known_slice_ty?(ty) do
      shape_error(pat, ty)
    else
      err(pat_span(pat), "cannot check match pattern with unknown scrutinee type")
    end
  end

  defp check_some_top_subs([{:ident_pat, "None", pspan}], _inner, _span, _label),
    do: err(pspan, "nested Option pattern 'Some(None)' is outside the first verified slice")

  defp check_some_top_subs(subs, inner, span, label),
    do: check_some_subs(subs, inner, span, label)

  defp check_some_subs([sub], inner, _span, _label), do: check_alt(sub, inner)

  defp check_some_subs(subs, _inner, span, label),
    do: err(span, "#{label} pattern expects 1 sub-pattern, got #{length(subs)}")

  defp check_pos_int(n, suf, ty, span) do
    if known_slice_ty?(ty) do
      do_check_pos(n, suf, ty, span)
    else
      err(span, "cannot check integer pattern with unknown scrutinee type")
    end
  end

  defp check_neg_int(n, suf, ty, span) do
    if known_slice_ty?(ty) do
      do_check_neg(n, suf, ty, span)
    else
      err(span, "cannot check integer pattern with unknown scrutinee type")
    end
  end

  defp do_check_pos(n, suf, ty, span) when is_binary(suf) do
    case suffix_width(suf) do
      nil ->
        unsupported_suffix(suf, span)

      width ->
        with :ok <- expect_simple(ty, width, span) do
          check_pos_range(n, width, span)
        end
    end
  end

  defp do_check_pos(n, nil, ty, span) when ty in @int_widths, do: check_pos_range(n, ty, span)

  defp do_check_pos(n, nil, ty, span),
    do: err(span, "integer literal '#{n}' does not match expected type '#{format_simple_ty(ty)}'")

  defp do_check_neg(n, "i64", ty, span) do
    with :ok <- expect_simple(ty, :i64, span), do: check_neg_range(n, span)
  end

  defp do_check_neg(_n, suf, _ty, span) when suf in ["u8", "u32", "u64"],
    do: err(span, "cannot negate unsigned integer literal '#{suf}'")

  defp do_check_neg(_n, suf, _ty, span) when is_binary(suf), do: unsupported_suffix(suf, span)

  defp do_check_neg(_n, nil, ty, span) when ty in [:u8, :u32, :u64],
    do: err(span, "cannot negate unsigned integer type '#{format_simple_ty(ty)}'")

  defp do_check_neg(n, nil, :i64, span), do: check_neg_range(n, span)

  defp do_check_neg(n, nil, ty, span),
    do:
      err(span, "integer literal '-#{n}' does not match expected type '#{format_simple_ty(ty)}'")

  defp suffix_width("u8"), do: :u8
  defp suffix_width("u32"), do: :u32
  defp suffix_width("u64"), do: :u64
  defp suffix_width("i64"), do: :i64
  defp suffix_width(_), do: nil

  defp unsupported_suffix(suf, span) do
    if MapSet.member?(@unsupported_int_suffixes, suf) do
      err(span, "integer type '#{suf}' is not supported (supported: u8, u32, u64, i64)")
    else
      err(span, "unsupported integer literal suffix '#{suf}'")
    end
  end

  defp expect_simple(same, same, _span), do: :ok

  defp expect_simple(expected, actual, span),
    do:
      err(
        span,
        "type mismatch: expected '#{format_simple_ty(expected)}', got '#{format_simple_ty(actual)}'"
      )

  defp check_pos_range(n, :u8, _span) when n >= 0 and n <= @u8_max, do: :ok
  defp check_pos_range(n, :u32, _span) when n >= 0 and n <= @u32_max, do: :ok
  defp check_pos_range(n, :u64, _span) when n >= 0 and n <= @u64_max, do: :ok
  defp check_pos_range(n, :i64, _span) when n >= 0 and n <= @i64_max, do: :ok

  defp check_pos_range(n, ty, span),
    do: err(span, "integer literal '#{n}' is out of range for #{format_simple_ty(ty)}")

  defp check_neg_range(n, _span) when n >= 0 and n <= @i64_min_abs, do: :ok

  defp check_neg_range(n, span),
    do: err(span, "integer literal '-#{n}' is out of range for i64")

  defp shape_error({:bool_pat, b, span}, ty),
    do: err(span, "boolean pattern '#{b}' does not match type '#{format_simple_ty(ty)}'")

  defp shape_error({:unit_pat, span}, ty),
    do: err(span, "unit pattern '()' does not match type '#{format_simple_ty(ty)}'")

  defp shape_error({:tuple_pat, _, span}, ty),
    do: err(span, "tuple pattern does not match type '#{format_simple_ty(ty)}'")

  defp shape_error({:struct_pat, name, _, _, span}, ty),
    do: err(span, "struct pattern '#{name}' does not match type '#{format_simple_ty(ty)}'")

  defp shape_error({:tuple_struct_pat, name, _, span}, ty),
    do: err(span, "pattern '#{name}(...)' does not match type '#{format_simple_ty(ty)}'")

  defp shape_error({:variant_unit_pat, ename, vname, span}, ty),
    do:
      err(
        span,
        "variant pattern '#{ename}::#{vname}' does not match type '#{format_simple_ty(ty)}'"
      )

  defp shape_error({:variant_tuple_pat, ename, vname, _, span}, ty),
    do:
      err(
        span,
        "variant pattern '#{ename}::#{vname}' does not match type '#{format_simple_ty(ty)}'"
      )

  defp shape_error({:variant_struct_pat, ename, vname, _, _, span}, ty),
    do:
      err(
        span,
        "variant pattern '#{ename}::#{vname}' does not match type '#{format_simple_ty(ty)}'"
      )

  defp shape_error(pat, _ty),
    do: err(pat_span(pat), "pattern in match is outside the first verified slice")

  defp pat_span(pat), do: pat |> Tuple.to_list() |> List.last()

  defp format_simple_ty(:u8), do: "u8"
  defp format_simple_ty(:u32), do: "u32"
  defp format_simple_ty(:u64), do: "u64"
  defp format_simple_ty(:i64), do: "i64"
  defp format_simple_ty(:bool), do: "bool"
  defp format_simple_ty(:unit), do: "()"
  defp format_simple_ty({:option, inner}), do: "Option<#{format_simple_ty(inner)}>"

  defp scrutinee_ty(env, _scrut, p_scrut) do
    core_simple_ty(p_scrut, env.ty_env, :noRTy)
  end

  # A function or const body is checked against its declared type before the
  # core sees it. `:skip` leaves the core's generic rejection in place.
  defp body_check(env, body, ret) do
    if ret == :unknown do
      :ok
    else
      case check_against(env, body, ret) do
        :skip -> :ok
        other -> other
      end
    end
  end

  # No annotation: the right-hand side is inferred with no expected type.
  # An annotation checks the right-hand side before the `let` body, so a
  # later pattern error cannot hide it.
  defp rhs_constraint(env, nil, rhs), do: infer_error(env, rhs)

  defp rhs_constraint(env, ast, rhs) do
    ty = simple_ty(ast)

    if known_slice_ty?(ty) do
      case check_against(env, rhs, ty) do
        :skip -> :ok
        other -> other
      end
    else
      :ok
    end
  end

  defp known_slice_ty?(ty) when ty in @int_widths, do: true
  defp known_slice_ty?(ty) when ty in [:bool, :unit], do: true
  defp known_slice_ty?({:option, inner}) when inner in @int_widths, do: true
  defp known_slice_ty?(_), do: false

  defp check_unit_pat(env, ann_ast, rhs, pspan, p_rhs \\ nil) do
    ty =
      case unit_rhs_ty(env, ann_ast, rhs) do
        :unknown when not is_nil(p_rhs) -> core_simple_ty(p_rhs, env.ty_env, :noRTy)
        other -> other
      end

    cond do
      ty == :unit ->
        :ok

      known_slice_ty?(ty) ->
        err(pspan, "unit pattern '()' does not match type '#{format_simple_ty(ty)}'")

      true ->
        :ok
    end
  end

  defp unit_rhs_ty(_env, ast, _rhs) when not is_nil(ast), do: simple_ty(ast)

  defp unit_rhs_ty(env, nil, rhs) do
    case expr_ty(env, rhs) do
      :unknown -> if cond_is_bool?(env, rhs), do: :bool, else: :unknown
      ty -> ty
    end
  end

  # Expected-nil typing for a scrutinee, statement, or unannotated `let`.
  # Reports the #544 error for a literal, a wrapping or checked operand, an
  # `if`, a `Some(...)` whose payload is not an integer width, and a nested
  # `match` whose arms disagree. Anything this adapter cannot classify is
  # `:ok` so the verified core still sees it.
  defp infer_error(env, {:paren, inner, _}), do: infer_error(env, inner)

  defp infer_error(_env, {:int_lit, n, nil, span}),
    do:
      err(
        span,
        "cannot infer type of integer literal '#{n}'; add a suffix (u8, u32, u64, or i64) or type annotation"
      )

  defp infer_error(_env, {:int_lit, n, suf, span}) when is_binary(suf) do
    case suffix_width(suf) do
      nil ->
        unsupported_suffix(suf, span)

      width ->
        if pos_in_range?(n, width),
          do: :ok,
          else: err(span, "integer literal '#{n}' is out of range for #{format_simple_ty(width)}")
    end
  end

  defp infer_error(_env, {:neg_lit, n, nil, span}),
    do:
      err(
        span,
        "cannot infer type of integer literal '-#{n}'; add an 'i64' suffix or type annotation"
      )

  defp infer_error(_env, {:neg_lit, n, "i64", span}) do
    if neg_in_range?(n),
      do: :ok,
      else: err(span, "integer literal '-#{n}' is out of range for i64")
  end

  defp infer_error(_env, {:neg_lit, _n, suf, span}) when suf in ["u8", "u32", "u64"],
    do: err(span, "cannot negate unsigned integer literal '#{suf}'")

  defp infer_error(_env, {:neg_lit, _n, suf, span}) when is_binary(suf),
    do: unsupported_suffix(suf, span)

  defp infer_error(env, {:var, "None", span}) do
    if local_bound?(env.stack, "None") do
      :ok
    else
      err(span, "cannot infer type of 'None'; add a type annotation")
    end
  end

  defp infer_error(_env, {:path, "Option", "None", span}),
    do: err(span, "cannot infer type of 'None'; add a type annotation")

  defp infer_error(_env, {:bool_lit, _, _}), do: :ok
  defp infer_error(_env, {:unit_lit, _}), do: :ok
  defp infer_error(_env, {:var, _, _}), do: :ok

  defp infer_error(_env, {:return, _, span}),
    do: err(span, "non-tail 'return' is not supported")

  defp infer_error(env, {:block, stmts, tail, _}) do
    {stmts, tail} = promote_trailing_return(stmts, tail)
    infer_block(%{env | tail?: false}, stmts, tail)
  end

  defp infer_error(env, {:if, cond_e, then_b, else_b, _span}) do
    sub_env = %{env | tail?: false}

    case check_against(sub_env, cond_e, :bool) do
      :ok -> infer_if_branches(sub_env, then_b, else_b)
      :skip -> :ok
      err -> err
    end
  end

  defp infer_error(env, {:method_call, recv, mname, [arg], span})
       when is_map_key(@wrapping_bin_ops, mname) or is_map_key(@checked_bin_ops, mname) do
    case bit_infer(%{env | tail?: false}, recv, arg, span) do
      {:ok, _} -> :ok
      :unknown -> :ok
      err -> err
    end
  end

  defp infer_error(env, {:method_call, recv, "wrapping_neg", [], span}) do
    case classify_int(%{env | tail?: false}, recv, span) do
      {:ok, _} -> :ok
      :unknown -> :ok
      err -> err
    end
  end

  defp infer_error(env, {:call, "Some", [arg], span}),
    do: some_infer(%{env | tail?: false}, arg, span)

  defp infer_error(env, {:path_call, "Option", "Some", [arg], span}),
    do: some_infer(%{env | tail?: false}, arg, span)

  # A match with no expected type (a scrutinee, a statement, or an
  # unannotated `let`) types its patterns before its bodies. Only the bodies
  # the #544 lowerer still reaches are inferred, so a bare `None` is reported
  # before an outer pattern falls through to the slice message.
  defp infer_error(env, {:match, scrut, arms, _span}) do
    sub_env = %{env | tail?: false}

    with :ok <- infer_error(sub_env, scrut) do
      sty = expr_ty(sub_env, scrut)

      if known_slice_ty?(sty) do
        case reject_or_patterns(arms, sty) do
          :ok -> match_arm_infer_error(sub_env, arms, sty)
          err -> err
        end
      else
        :ok
      end
    end
  end

  defp infer_error(env, {:not, inner, _span}) do
    case infer_error(%{env | tail?: false}, inner) do
      :ok -> :ok
      err -> err
    end
  end

  defp infer_error(env, {:bin, op, lhs, rhs, span}) when is_map_key(@bit_bin_ops, op) do
    case bit_infer(%{env | tail?: false}, lhs, rhs, span) do
      {:ok, _} -> :ok
      :unknown -> :ok
      err -> err
    end
  end

  defp infer_error(env, {:bin, op, lhs, rhs, span}) when is_map_key(@cmp_ops, op) do
    case cmp_outcome(%{env | tail?: false}, op, lhs, rhs, span) do
      {:ok, _} -> :ok
      :unknown -> :ok
      err -> err
    end
  end

  defp infer_error(env, {:bin, op, lhs, rhs, _span}) when op in [:and, :or] do
    sub_env = %{env | tail?: false}

    case check_against(sub_env, lhs, :bool) do
      :ok ->
        case check_against(sub_env, rhs, :bool) do
          :ok -> :ok
          :skip -> :ok
          err -> err
        end

      :skip ->
        :ok

      err ->
        err
    end
  end

  defp infer_error(_env, _expr), do: :ok

  defp some_infer(env, arg, span) do
    case infer_error(env, arg) do
      :ok ->
        case expr_ty(env, arg) do
          ty when ty in @int_widths or ty == :unknown ->
            :ok

          ty ->
            err(
              span,
              "Option<#{format_simple_ty(ty)}> is not supported (supported element types: u8, u32, u64, i64, and declared structs/enums)"
            )
        end

      err ->
        err
    end
  end

  defp infer_block(_env, [], nil), do: :ok
  defp infer_block(env, [], expr), do: infer_error(env, expr)

  defp infer_block(_env, [{:expr_stmt, {:return, _, rspan}, _} | _], _tail),
    do: err(rspan, "non-tail 'return' is not supported")

  defp infer_block(env, [{:let, {:ident_pat, name, _}, ann, rhs, _} | rest], tail) do
    rhs_env = %{env | tail?: false}

    case rhs_constraint(rhs_env, ann, rhs) do
      :ok ->
        ty = let_binding_ty(rhs_env, ann, rhs)
        infer_block(%{env | stack: [{:var, name, ty} | env.stack]}, rest, tail)

      err ->
        err
    end
  end

  defp infer_block(env, [{:let, {:wild, _}, ann, rhs, _} | rest], tail) do
    case rhs_constraint(%{env | tail?: false}, ann, rhs) do
      :ok -> infer_block(%{env | stack: [:anon | env.stack]}, rest, tail)
      err -> err
    end
  end

  defp infer_block(env, [{:let, {:unit_pat, pspan}, ann, rhs, _} | rest], tail) do
    rhs_env = %{env | tail?: false}

    with :ok <- rhs_constraint(rhs_env, ann, rhs),
         :ok <- check_unit_pat(rhs_env, ann, rhs, pspan) do
      infer_block(%{env | stack: [:anon | env.stack]}, rest, tail)
    end
  end

  defp infer_block(env, [{:expr_stmt, expr, _} | rest], tail) do
    case infer_error(%{env | tail?: false}, expr) do
      :ok -> infer_block(env, rest, tail)
      err -> err
    end
  end

  defp infer_block(_env, _rest, _tail), do: :ok

  # `if b { 1 } else { x }` infers from whichever branch has a type, then
  # checks the other against it. That is the #544 order when no type is expected.
  defp infer_if_branches(env, then_b, nil) do
    case check_against(env, then_b, :unit) do
      :skip -> :ok
      other -> other
    end
  end

  defp infer_if_branches(env, then_b, else_b) do
    then_err = infer_error(env, then_b)
    then_ty = if then_err == :ok, do: expr_ty(env, then_b), else: :unknown

    cond do
      then_err == :ok and then_ty != :unknown ->
        case check_against(env, else_b, then_ty) do
          :skip -> infer_error(env, else_b)
          other -> other
        end

      true ->
        else_err = infer_error(env, else_b)
        else_ty = if else_err == :ok, do: expr_ty(env, else_b), else: :unknown

        cond do
          else_err == :ok and else_ty != :unknown ->
            case check_against(env, then_b, else_ty) do
              :ok -> :ok
              :skip -> if then_err == :ok, do: :ok, else: then_err
              err -> err
            end

          then_err != :ok ->
            then_err

          else_err != :ok ->
            else_err

          true ->
            :ok
        end
    end
  end

  defp check_against(env, {:paren, inner, _}, ty), do: check_against(env, inner, ty)

  defp check_against(_env, {:int_lit, n, suf, span}, ty) when is_binary(suf) do
    case suffix_width(suf) do
      nil ->
        unsupported_suffix(suf, span)

      width ->
        with :ok <- expect_simple(ty, width, span), do: check_pos_range(n, width, span)
    end
  end

  defp check_against(_env, {:int_lit, n, nil, span}, ty) when ty in @int_widths,
    do: check_pos_range(n, ty, span)

  defp check_against(_env, {:int_lit, n, nil, span}, ty),
    do: err(span, "integer literal '#{n}' does not match expected type '#{format_simple_ty(ty)}'")

  defp check_against(_env, {:neg_lit, n, suf, span}, ty), do: do_check_neg(n, suf, ty, span)

  defp check_against(env, {:var, name, span}, ty) do
    cond do
      local_bound?(env.stack, name) ->
        case lookup_var_ty(env.stack, name) do
          :unknown -> :skip
          actual -> expect_simple(ty, actual, span)
        end

      name == "None" ->
        case ty do
          {:option, _} -> :ok
          _ -> err(span, "type mismatch: expected #{format_simple_ty(ty)}, got Option<...>")
        end

      true ->
        :skip
    end
  end

  defp check_against(_env, {:path, "Option", "None", _span}, {:option, _}), do: :ok

  defp check_against(_env, {:path, "Option", "None", span}, ty),
    do: err(span, "type mismatch: expected #{format_simple_ty(ty)}, got Option<...>")

  defp check_against(_env, {:bool_lit, _, _span}, :bool), do: :ok

  defp check_against(_env, {:bool_lit, _, span}, ty),
    do: err(span, "type mismatch: expected '#{format_simple_ty(ty)}', got 'bool'")

  defp check_against(_env, {:unit_lit, _span}, :unit), do: :ok

  defp check_against(_env, {:unit_lit, span}, ty),
    do: err(span, "type mismatch: expected '#{format_simple_ty(ty)}', got '()'")

  defp check_against(env, {:call, "Some", [arg], span}, ty),
    do: check_some_against(%{env | tail?: false}, arg, span, ty)

  defp check_against(env, {:path_call, "Option", "Some", [arg], span}, ty),
    do: check_some_against(%{env | tail?: false}, arg, span, ty)

  defp check_against(env, {:return, expr_or_nil, span}, ty) do
    if not env.tail? do
      err(span, "non-tail 'return' is not supported")
    else
      case expr_or_nil do
        nil ->
          with :ok <- expect_simple(env.ret_ty, :unit, span) do
            expect_simple(ty, :unit, span)
          end

        expr ->
          with :ok <- expect_simple(ty, env.ret_ty, span) do
            check_against(%{env | tail?: false}, expr, env.ret_ty)
          end
      end
    end
  end

  defp check_against(env, {:block, stmts, tail, span}, ty) do
    {stmts, tail} = promote_trailing_return(stmts, tail)
    check_block(env, stmts, tail, ty, span)
  end

  defp check_against(env, {:if, cond_e, then_b, else_b, span}, ty) do
    case check_against(%{env | tail?: false}, cond_e, :bool) do
      :ok -> check_if_against(env, then_b, else_b, ty, span)
      other -> other
    end
  end

  defp check_against(env, {:method_call, recv, mname, [arg], _span}, ty)
       when is_map_key(@wrapping_bin_ops, mname) and ty in @int_widths do
    arg_env = %{env | tail?: false}

    case check_against(arg_env, recv, ty) do
      :ok -> check_against(arg_env, arg, ty)
      other -> other
    end
  end

  defp check_against(env, {:method_call, recv, "wrapping_neg", [], _span}, ty)
       when ty in @int_widths do
    check_against(%{env | tail?: false}, recv, ty)
  end

  defp check_against(env, {:method_call, recv, mname, [arg], span}, ty)
       when is_map_key(@wrapping_bin_ops, mname) do
    case bit_infer(%{env | tail?: false}, recv, arg, span) do
      {:ok, wty} -> expect_simple(ty, wty, span)
      :unknown -> :skip
      err -> err
    end
  end

  defp check_against(env, {:method_call, recv, "wrapping_neg", [], span}, ty) do
    case classify_int(%{env | tail?: false}, recv, span) do
      {:ok, wty} -> expect_simple(ty, wty, span)
      :unknown -> :skip
      err -> err
    end
  end

  defp check_against(env, {:method_call, recv, mname, [arg], span}, ty)
       when is_map_key(@checked_bin_ops, mname) do
    arg_env = %{env | tail?: false}

    case ty do
      {:option, inner} when inner in @int_widths ->
        case check_against(arg_env, recv, inner) do
          :ok -> check_against(arg_env, arg, inner)
          other -> other
        end

      _ ->
        case bit_infer(arg_env, recv, arg, span) do
          {:ok, rty} -> expect_simple(ty, {:option, rty}, span)
          :unknown -> :skip
          err -> err
        end
    end
  end

  # A hint width checks both operands against that width, left then right.
  # With no hint, an unsuffixed literal on the left adopts the right-hand
  # width; otherwise the left-hand width is the guide. Operand errors are
  # returned before the result is compared with the expected type.
  defp check_against(env, {:bin, op, lhs, rhs, span}, ty) when is_map_key(@bit_bin_ops, op) do
    arg_env = %{env | tail?: false}

    if ty in @int_widths do
      case check_against(arg_env, lhs, ty) do
        :ok ->
          check_against(arg_env, rhs, ty)

        :skip ->
          if expr_ty(arg_env, lhs) == ty, do: check_against(arg_env, rhs, ty), else: :skip

        err ->
          err
      end
    else
      case bit_infer(arg_env, lhs, rhs, span) do
        {:ok, wty} -> expect_simple(ty, wty, span)
        :unknown -> :skip
        err -> err
      end
    end
  end

  # The #544 lowerer checks that a comparison's result is `bool` before it
  # types the operands, unless the expected type is already `bool`.
  defp check_against(env, {:bin, op, lhs, rhs, span}, ty) when is_map_key(@cmp_ops, op) do
    if ty == :bool do
      case cmp_outcome(%{env | tail?: false}, op, lhs, rhs, span) do
        {:ok, _} -> :ok
        :unknown -> :skip
        err -> err
      end
    else
      expect_simple(ty, :bool, span)
    end
  end

  defp check_against(env, {:bin, op, lhs, rhs, span}, ty) when op in [:and, :or] do
    arg_env = %{env | tail?: false}

    if ty == :bool do
      case check_against(arg_env, lhs, :bool) do
        :ok -> check_against(arg_env, rhs, :bool)
        other -> other
      end
    else
      expect_simple(ty, :bool, span)
    end
  end

  defp check_against(env, {:not, inner, span}, ty) do
    arg_env = %{env | tail?: false}

    if ty == :bool or ty in @int_widths do
      case check_against(arg_env, inner, ty) do
        :ok ->
          :ok

        :skip ->
          case expr_ty(arg_env, inner) do
            ^ty -> :ok
            :unknown -> if ty == :bool and cond_is_bool?(arg_env, inner), do: :ok, else: :skip
            actual -> expect_simple(ty, actual, span)
          end

        err ->
          err
      end
    else
      case not_width(arg_env, inner) do
        {:ok, actual} -> expect_simple(ty, actual, span)
        :unknown -> :skip
        err -> err
      end
    end
  end

  # Scrutinee and pattern errors come before arm bodies. A leading wildcard
  # or binding is exhaustive, so later arm bodies are not checked. That is
  # the #544 order, and it is why `let y = match x { _ => 1u8, 0 => x }` is
  # a `u8` whose use can fail, not a check of `x` against `u8`.
  defp check_against(env, {:match, scrut, arms, _span}, ty) do
    scrut_env = %{env | tail?: false}

    with :ok <- infer_error(scrut_env, scrut) do
      sty = expr_ty(scrut_env, scrut)

      if known_slice_ty?(sty) do
        case reject_or_patterns(arms, sty) do
          :ok -> check_match_bodies(env, arms, sty, ty)
          err -> err
        end
      else
        :skip
      end
    end
  end

  defp check_against(_env, _expr, _ty), do: :skip

  defp check_some_against(env, arg, _span, {:option, inner}) do
    case check_against(env, arg, inner) do
      :skip -> :skip
      other -> other
    end
  end

  # The #544 lowerer reports this at `Some` before it types the argument,
  # and it does not quote the expected type.
  defp check_some_against(_env, _arg, span, ty),
    do: err(span, "type mismatch: expected #{format_simple_ty(ty)}, got Option<...>")

  defp check_if_against(env, then_b, nil, :unit, _span),
    do: check_against(env, then_b, :unit)

  defp check_if_against(_env, _then_b, nil, ty, span),
    do:
      err(
        span,
        "'if' without 'else' is not supported for non-unit type '#{format_simple_ty(ty)}'"
      )

  defp check_if_against(env, then_b, else_b, ty, _span) do
    case check_against(env, then_b, ty) do
      :ok -> check_against(env, else_b, ty)
      other -> other
    end
  end

  defp check_block(_env, [], nil, ty, span), do: expect_simple(ty, :unit, span)
  defp check_block(env, [], tail, ty, _span), do: check_against(env, tail, ty)

  defp check_block(_env, [{:expr_stmt, {:return, _, rspan}, _} | _], _tail, _ty, _span),
    do: err(rspan, "non-tail 'return' is not supported")

  defp check_block(env, [{:let, {:ident_pat, name, _}, ann, rhs, _} | rest], tail, ty, span) do
    rhs_env = %{env | tail?: false}

    case rhs_constraint(rhs_env, ann, rhs) do
      :ok ->
        bty = let_binding_ty(rhs_env, ann, rhs)
        check_block(%{env | stack: [{:var, name, bty} | env.stack]}, rest, tail, ty, span)

      err ->
        err
    end
  end

  defp check_block(env, [{:let, {:wild, _}, ann, rhs, _} | rest], tail, ty, span) do
    case rhs_constraint(%{env | tail?: false}, ann, rhs) do
      :ok -> check_block(%{env | stack: [:anon | env.stack]}, rest, tail, ty, span)
      err -> err
    end
  end

  defp check_block(env, [{:let, {:unit_pat, pspan}, ann, rhs, _} | rest], tail, ty, span) do
    rhs_env = %{env | tail?: false}

    with :ok <- rhs_constraint(rhs_env, ann, rhs),
         :ok <- check_unit_pat(rhs_env, ann, rhs, pspan) do
      check_block(%{env | stack: [:anon | env.stack]}, rest, tail, ty, span)
    end
  end

  defp check_block(env, [{:expr_stmt, expr, _} | rest], tail, ty, span) do
    case infer_error(%{env | tail?: false}, expr) do
      :ok -> check_block(env, rest, tail, ty, span)
      err -> err
    end
  end

  defp check_block(_env, _rest, _tail, _ty, _span), do: :skip

  defp expr_ty(env, {:paren, inner, _}), do: expr_ty(env, inner)

  defp expr_ty(env, {:var, name, _}), do: lookup_var_ty(env.stack, name)

  defp expr_ty(_env, {:bool_lit, _, _}), do: :bool
  defp expr_ty(_env, {:unit_lit, _}), do: :unit

  defp expr_ty(_env, {:int_lit, n, suf, _}) when is_binary(suf) do
    case suffix_width(suf) do
      width when width in @int_widths ->
        if pos_in_range?(n, width), do: width, else: :unknown

      _ ->
        :unknown
    end
  end

  defp expr_ty(_env, {:neg_lit, n, "i64", _}) do
    if neg_in_range?(n), do: :i64, else: :unknown
  end

  # `if b { x } else { x }` has `x`'s width when the condition is boolean and
  # both branches agree. A comparison or `&&` / `||` / `!` counts when its
  # operands are boolean, so `if x == 0 { x } else { x }` keeps `x`'s width.
  # An unsuffixed literal adopts the other branch. A non-bool condition stays
  # unknown so this recovery does not hide the condition error behind a
  # pattern error. `if b { () }` with no else is `()`.
  defp expr_ty(env, {:if, cond_e, then_b, else_b, _}) do
    if not cond_is_bool?(env, cond_e) do
      :unknown
    else
      if is_nil(else_b) do
        if expr_ty(env, then_b) == :unit, do: :unit, else: :unknown
      else
        if_type(env, then_b, else_b)
      end
    end
  end

  defp expr_ty(env, {:block, stmts, tail, _}) do
    {stmts, tail} = promote_trailing_return(stmts, tail)

    case block_ty_env(env, stmts) do
      {:ok, env2} ->
        case tail do
          nil -> :unit
          expr -> expr_ty(env2, expr)
        end

      :unknown ->
        :unknown
    end
  end

  # `x.wrapping_add(1)`, `(1).wrapping_add(x)`, and `x.wrapping_add(y)` have
  # the resolved integer width when both operands agree. A mismatched operand
  # stays unknown here; the scrutinee or statement check reports it before
  # any pattern error.
  defp expr_ty(env, {:method_call, recv, mname, [arg], span})
       when is_map_key(@wrapping_bin_ops, mname) do
    case bit_infer(%{env | tail?: false}, recv, arg, span) do
      {:ok, ty} -> ty
      _ -> :unknown
    end
  end

  defp expr_ty(env, {:method_call, recv, mname, [arg], span})
       when is_map_key(@checked_bin_ops, mname) do
    case bit_infer(%{env | tail?: false}, recv, arg, span) do
      {:ok, ty} -> {:option, ty}
      _ -> :unknown
    end
  end

  defp expr_ty(env, {:method_call, recv, "wrapping_neg", [], _}) do
    case expr_ty(%{env | tail?: false}, recv) do
      ty when ty in @int_widths -> ty
      _ -> :unknown
    end
  end

  # `Some(x)` and `Option::Some(x)` are `Option` of `x` when `x` is an integer
  # width. A nested `match` has the type of its arms when that width is the
  # one the #544 lowerer infers with no expected type.
  defp expr_ty(env, {:call, "Some", [arg], _}), do: option_of(expr_ty(env, arg))

  defp expr_ty(env, {:path_call, "Option", "Some", [arg], _}),
    do: option_of(expr_ty(env, arg))

  defp expr_ty(env, {:match, scrut, arms, _}),
    do: match_result_ty(env, arms, expr_ty(env, scrut))

  # `x & 1`, `x | y`, and `x ^ 1` have the operand width. `!x` on an integer
  # is that same width (bitwise not). A bool `!` stays unknown here so a
  # boolean scrutinee keeps the documented slice rejection.
  defp expr_ty(env, {:not, inner, _}) do
    case expr_ty(env, inner) do
      ty when ty in @int_widths -> ty
      _ -> :unknown
    end
  end

  defp expr_ty(env, {:bin, op, lhs, rhs, span}) when is_map_key(@bit_bin_ops, op) do
    case bit_infer(env, lhs, rhs, span) do
      {:ok, ty} -> ty
      _ -> :unknown
    end
  end

  defp expr_ty(_env, _scrut), do: :unknown

  defp option_of(inner) when inner in @int_widths, do: {:option, inner}
  defp option_of(_inner), do: :unknown

  defp if_type(env, then_b, else_b) do
    then_ty = expr_ty(env, then_b)
    else_ty = expr_ty(env, else_b)

    cond do
      then_ty != :unknown and then_ty == else_ty -> then_ty
      then_ty != :unknown and adoptable?(env, else_b, then_ty) -> then_ty
      else_ty != :unknown and adoptable?(env, then_b, else_ty) -> else_ty
      true -> :unknown
    end
  end

  # Integer matches take their type from the first catch-all arm, which the
  # #544 lowerer types first. A wildcard, a binding, or a flat wildcard-or
  # (`_ | 0`, `0 | _`) is exhaustive, so later bodies are not part of that
  # type. A nested or that only contains `_` is not. Arms before the
  # catch-all still have to agree, except a later copy of a literal that
  # one-level expansion already covered: the #544 lowerer does not type that
  # body, so it does not change the match type. Option matches take
  # their type from the `Some` arm. An unsuffixed literal may adopt that
  # type. `None` adopts an `Option` sibling. A known disagreement stays
  # unknown here; `infer_error/2` reports it when no type was expected.
  defp match_result_ty(env, arms, sty) when sty in @int_widths do
    case int_arm_split(arms) do
      :none ->
        :unknown

      {:leading, arm} ->
        arm_body_ty(env, arm, sty)

      {:default, arm, others} ->
        case arm_body_ty(env, arm, sty) do
          :unknown ->
            :unknown

          ty ->
            live = live_before_arms(others, sty)
            if Enum.all?(live, &arm_agrees?(env, &1, sty, ty)), do: ty, else: :unknown
        end
    end
  end

  defp match_result_ty(env, arms, {:option, _} = sty) do
    case Enum.find(arms, &covers_some_arm?/1) do
      nil ->
        :unknown

      arm ->
        env2 = bind_arm_env(env, arm.pat, sty)

        case expr_ty(env2, arm.body) do
          :unknown -> :unknown
          ty -> if arm_list_agrees?(env, arms, sty, ty), do: ty, else: :unknown
        end
    end
  end

  defp match_result_ty(_env, _arms, _sty), do: :unknown

  defp arm_list_agrees?(env, arms, sty, ty) do
    Enum.all?(arms, fn %{pat: pat, body: body} ->
      agrees?(bind_arm_env(env, pat, sty), body, ty)
    end)
  end

  defp agrees?(env, expr, ty) do
    case expr_ty(env, expr) do
      ^ty -> true
      :unknown -> adoptable?(env, expr, ty)
      _ -> false
    end
  end

  defp adoptable?(env, {:paren, inner, _}, ty), do: adoptable?(env, inner, ty)

  defp adoptable?(_env, {:int_lit, n, nil, _}, ty) when ty in @int_widths,
    do: pos_in_range?(n, ty)

  defp adoptable?(_env, {:neg_lit, n, nil, _}, :i64), do: neg_in_range?(n)

  defp adoptable?(env, {:block, stmts, tail, _}, ty) do
    case block_ty_env(env, stmts) do
      {:ok, env2} -> not is_nil(tail) and agrees?(env2, tail, ty)
      :unknown -> false
    end
  end

  defp adoptable?(env, {:if, cond_e, then_b, else_b, _}, ty) do
    cond_is_bool?(env, cond_e) and not is_nil(else_b) and agrees?(env, then_b, ty) and
      agrees?(env, else_b, ty)
  end

  # `None` has no type of its own. A sibling `Some` arm or branch supplies
  # the `Option` type, which is how `None => None` keeps `Option<u64>`.
  defp adoptable?(env, {:var, "None", _}, {:option, _}),
    do: not local_bound?(env.stack, "None")

  defp adoptable?(_env, {:path, "Option", "None", _}, {:option, _}), do: true

  defp adoptable?(_env, _expr, _ty), do: false

  # Comparisons and `&&` / `||` stay out of `expr_ty/2` so a boolean scrutinee
  # keeps the documented slice rejection. An `if` condition still counts.
  defp cond_is_bool?(env, {:paren, inner, _}), do: cond_is_bool?(env, inner)

  defp cond_is_bool?(env, {:not, inner, _}) do
    case expr_ty(env, inner) do
      ty when ty in @int_widths -> false
      _ -> cond_is_bool?(env, inner)
    end
  end

  defp cond_is_bool?(env, {:bin, op, lhs, rhs, _}) when op in [:and, :or],
    do: cond_is_bool?(env, lhs) and cond_is_bool?(env, rhs)

  defp cond_is_bool?(env, {:bin, op, lhs, rhs, span}) when is_map_key(@cmp_ops, op),
    do: match?({:ok, _}, cmp_outcome(env, op, lhs, rhs, span))

  defp cond_is_bool?(env, {:block, stmts, tail, _}) do
    case block_ty_env(env, stmts) do
      {:ok, env2} when not is_nil(tail) -> cond_is_bool?(env2, tail)
      _ -> false
    end
  end

  defp cond_is_bool?(env, {:if, cond_e, then_b, else_b, _}) do
    not is_nil(else_b) and cond_is_bool?(env, cond_e) and
      cond_is_bool?(env, then_b) and cond_is_bool?(env, else_b)
  end

  defp cond_is_bool?(env, expr), do: expr_ty(env, expr) == :bool

  defp unsuffixed_int?({:paren, inner, _}), do: unsuffixed_int?(inner)
  defp unsuffixed_int?({:int_lit, _, nil, _}), do: true
  defp unsuffixed_int?({:neg_lit, _, nil, _}), do: true
  defp unsuffixed_int?(_), do: false

  defp bit_infer(env, lhs, rhs, span) do
    if unsuffixed_int?(lhs) and not unsuffixed_int?(rhs) do
      int_then_check(env, rhs, lhs, span)
    else
      int_then_check(env, lhs, rhs, span)
    end
  end

  defp int_then_check(env, lead, other, span) do
    case classify_int(env, lead, span) do
      {:ok, ty} ->
        case check_against(env, other, ty) do
          :ok -> {:ok, ty}
          :skip -> if expr_ty(env, other) == ty, do: {:ok, ty}, else: :unknown
          err -> err
        end

      other ->
        other
    end
  end

  defp classify_int(env, {:paren, inner, _}, span), do: classify_int(env, inner, span)

  defp classify_int(env, {:bin, op, lhs, rhs, span}, _span) when is_map_key(@bit_bin_ops, op),
    do: bit_infer(%{env | tail?: false}, lhs, rhs, span)

  defp classify_int(env, {:method_call, recv, mname, [arg], span}, _span)
       when is_map_key(@wrapping_bin_ops, mname),
       do: bit_infer(%{env | tail?: false}, recv, arg, span)

  defp classify_int(env, {:method_call, recv, "wrapping_neg", [], span}, _span),
    do: classify_int(%{env | tail?: false}, recv, span)

  defp classify_int(env, expr, span) do
    case infer_operand(env, expr) do
      :ok ->
        case expr_ty(env, expr) do
          ty when ty in @int_widths ->
            {:ok, ty}

          :unknown ->
            if cond_is_bool?(env, expr) do
              err(span, "expected integer type (u8, u32, u64, i64), got 'bool'")
            else
              :unknown
            end

          ty ->
            err(span, "expected integer type (u8, u32, u64, i64), got '#{format_simple_ty(ty)}'")
        end

      :unknown ->
        :unknown

      err ->
        err
    end
  end

  # `infer_error/2` on bitwise and wrapping/checked expressions calls
  # `bit_infer/4` or `classify_int/3`, so classifying those leads dispatches
  # directly without looping back through `infer_error/2`.
  defp infer_operand(env, {:paren, inner, _}), do: infer_operand(env, inner)

  defp infer_operand(env, {:bin, op, lhs, rhs, span}) when is_map_key(@bit_bin_ops, op) do
    case bit_infer(%{env | tail?: false}, lhs, rhs, span) do
      {:ok, _} -> :ok
      :unknown -> :unknown
      err -> err
    end
  end

  defp infer_operand(env, {:method_call, recv, mname, [arg], span})
       when is_map_key(@wrapping_bin_ops, mname) or is_map_key(@checked_bin_ops, mname) do
    case bit_infer(%{env | tail?: false}, recv, arg, span) do
      {:ok, _} -> :ok
      :unknown -> :unknown
      err -> err
    end
  end

  defp infer_operand(env, {:method_call, recv, "wrapping_neg", [], span}) do
    case classify_int(%{env | tail?: false}, recv, span) do
      {:ok, _} -> :ok
      :unknown -> :unknown
      err -> err
    end
  end

  defp infer_operand(env, expr) do
    case infer_error(env, expr) do
      :ok -> :ok
      err -> err
    end
  end

  defp cmp_outcome(env, op, lhs, rhs, span) do
    res =
      if unsuffixed_int?(lhs) and not unsuffixed_int?(rhs) do
        cmp_pair(env, rhs, lhs)
      else
        cmp_pair(env, lhs, rhs)
      end

    case res do
      {:ok, ty} when ty in @int_widths ->
        {:ok, ty}

      {:ok, :bool} when op in [:eq, :ne] ->
        {:ok, :bool}

      {:ok, ty} ->
        err(
          span,
          "comparison operator '#{cmp_op_str(op)}' is not supported on type '#{format_simple_ty(ty)}'"
        )

      other ->
        other
    end
  end

  defp cmp_pair(env, lead, other) do
    case classify_cmp(env, lead) do
      {:ok, ty} ->
        case check_against(env, other, ty) do
          :ok ->
            {:ok, ty}

          :skip ->
            if expr_ty(env, other) == ty or (ty == :bool and cond_is_bool?(env, other)),
              do: {:ok, ty},
              else: :unknown

          err ->
            err
        end

      other ->
        other
    end
  end

  defp classify_cmp(env, {:paren, inner, _}), do: classify_cmp(env, inner)

  defp classify_cmp(env, {:bin, op, lhs, rhs, span}) when is_map_key(@cmp_ops, op) do
    case cmp_outcome(env, op, lhs, rhs, span) do
      {:ok, _} -> {:ok, :bool}
      other -> other
    end
  end

  defp classify_cmp(env, {:bin, op, lhs, rhs, _span}) when op in [:and, :or] do
    case check_against(env, lhs, :bool) do
      :ok ->
        case check_against(env, rhs, :bool) do
          :ok -> {:ok, :bool}
          :skip -> :unknown
          err -> err
        end

      :skip ->
        :unknown

      err ->
        err
    end
  end

  defp classify_cmp(env, expr) do
    case infer_operand(env, expr) do
      :ok ->
        case expr_ty(env, expr) do
          ty when ty in @int_widths or ty == :bool -> {:ok, ty}
          :unknown -> if cond_is_bool?(env, expr), do: {:ok, :bool}, else: :unknown
          _ -> :unknown
        end

      :unknown ->
        :unknown

      err ->
        err
    end
  end

  defp cmp_op_str(:eq), do: "=="
  defp cmp_op_str(:ne), do: "!="
  defp cmp_op_str(:lt), do: "<"
  defp cmp_op_str(:le), do: "<="
  defp cmp_op_str(:gt), do: ">"
  defp cmp_op_str(:ge), do: ">="

  defp not_width(env, inner) do
    case infer_error(env, inner) do
      :ok ->
        case expr_ty(env, inner) do
          ty when ty in @int_widths -> {:ok, ty}
          :bool -> {:ok, :bool}
          :unknown -> if cond_is_bool?(env, inner), do: {:ok, :bool}, else: :unknown
          _ -> :unknown
        end

      err ->
        err
    end
  end

  # The first catch-all is the #544 default: a top-level wildcard, a
  # top-level binding, or a flat or with a wildcard or binding alternative
  # (`_ | 0`, `0 | _`, `(_ | 0)`). The #544 lowerer expands an or one level
  # and treats only that wildcard or binding row as the default, so later
  # bodies are not type-checked. A nested or such as `(0 | _) | 1` is not a
  # default row. A direct literal alternative of that one-level expansion
  # covers a later copy of the same literal, so the copy's body is not
  # type-checked either. A later literal the expansion does not cover stays
  # live. Later patterns are still checked by `reject_or_patterns/2`, so
  # `0 | _ => 1, true => 2` stays a pattern error.
  defp int_arm_split(arms) do
    case Enum.split_while(arms, fn arm -> not catch_all_arm?(arm) end) do
      {_, []} ->
        :none

      {[], [first | _]} ->
        {:leading, first}

      {before, [first | _]} ->
        {:default, first, before}
    end
  end

  # Arms before the catch-all whose bodies the #544 lowerer types, plus any
  # arm `build_int_arms/5` still adapts. One-level expansion types only the
  # first row that covers each literal. A nested or is not a literal and not
  # a default, so it does not cover a later copy of a direct literal such as
  # the `1` in `(0 | _) | 1`. The emitter flattens every level, so an inner
  # literal the reference drops can still be emitted. That body stays
  # type-checked. A body neither side uses is not.
  defp live_before_arms(arms, sty) do
    ref_ix = reference_cover_indexes(arms, sty)
    emit_ix = emitter_adapted_indexes(arms)

    arms
    |> Enum.with_index()
    |> Enum.filter(fn {_arm, i} -> MapSet.member?(ref_ix, i) or MapSet.member?(emit_ix, i) end)
    |> Enum.map(&elem(&1, 0))
  end

  defp reference_cover_indexes(arms, sty) do
    rows =
      arms
      |> Enum.with_index()
      |> Enum.flat_map(fn {arm, i} -> one_level_rows(arm.pat, i, sty) end)

    lits =
      rows
      |> Enum.flat_map(fn
        {:lit, key, _i} -> [key]
        _ -> []
      end)
      |> Enum.uniq()

    Enum.reduce(lits, MapSet.new(), fn key, acc ->
      case Enum.find(rows, fn
             {:lit, ^key, _} -> true
             _ -> false
           end) do
        {:lit, _, i} -> MapSet.put(acc, i)
        _ -> acc
      end
    end)
  end

  defp one_level_rows({:or_pat, subs, _}, i, sty) do
    Enum.flat_map(subs, fn sub ->
      case lit_key(sub, sty) do
        {:ok, key} -> [{:lit, key, i}]
        :none -> [{:other, i}]
      end
    end)
  end

  defp one_level_rows(pat, i, sty) do
    case lit_key(pat, sty) do
      {:ok, key} -> [{:lit, key, i}]
      :none -> [{:other, i}]
    end
  end

  defp lit_key({:int_pat, n, _, _}, sty) when sty in @int_widths do
    if pos_in_range?(n, sty), do: {:ok, n}, else: :none
  end

  defp lit_key({:neg_int_pat, n, _, _}, :i64) do
    if neg_in_range?(n), do: {:ok, rem(@u64_mod - n, @u64_mod)}, else: :none
  end

  defp lit_key(_, _), do: :none

  # Same seen-set as `build_int_arms/5` after a full flatten. A duplicate
  # literal does not adapt its body. A wildcard or binding stops the walk,
  # so later arms are not adapted either.
  defp emitter_adapted_indexes(arms) do
    expanded =
      arms
      |> Enum.with_index()
      |> Enum.flat_map(fn {arm, i} ->
        case flatten_or(arm.pat) do
          {:alts, alts} -> Enum.map(alts, &{&1, i})
          :one -> [{arm.pat, i}]
        end
      end)

    walk_emitter(expanded, MapSet.new(), MapSet.new())
  end

  defp walk_emitter([], _seen, live), do: live

  defp walk_emitter([{{:wild, _}, i} | _], _seen, live), do: MapSet.put(live, i)

  defp walk_emitter([{{:ident_pat, _, _}, i} | _], _seen, live), do: MapSet.put(live, i)

  defp walk_emitter([{{:int_pat, n, _, _}, i} | rest], seen, live) do
    key = {:pos, n}

    if MapSet.member?(seen, key) do
      walk_emitter(rest, seen, live)
    else
      walk_emitter(rest, MapSet.put(seen, key), MapSet.put(live, i))
    end
  end

  defp walk_emitter([{{:neg_int_pat, n, _, _}, i} | rest], seen, live) do
    key = if n == 0, do: {:pos, 0}, else: {:neg, n}

    if MapSet.member?(seen, key) do
      walk_emitter(rest, seen, live)
    else
      walk_emitter(rest, MapSet.put(seen, key), MapSet.put(live, i))
    end
  end

  defp walk_emitter([{_pat, i} | rest], seen, live) do
    walk_emitter(rest, seen, MapSet.put(live, i))
  end

  defp arm_body_ty(env, %{pat: pat, body: body}, sty),
    do: expr_ty(bind_arm_env(env, pat, sty), body)

  defp infer_arm_body(env, %{pat: pat, body: body}, sty),
    do: infer_error(bind_arm_env(env, pat, sty), body)

  defp arm_agrees?(env, %{pat: pat, body: body}, sty, ty),
    do: agrees?(bind_arm_env(env, pat, sty), body, ty)

  # Diagnostic-only pre-pass to preserve #544 error messages and spans before
  # adaptation. Returning :ok never accepts a match: every live arm is
  # subsequently adapted into the PExpr (either in pMatchInt/pMatchOpt or via
  # pCheckArm) and verified by RustCore.lower_pprog/1.
  defp check_arms_in_adapt(env, arms, sty) do
    cond do
      Map.get(env, :infer_arms, false) or is_nil(env.expected_ty) ->
        match_arm_infer_error(env, arms, sty)

      known_slice_ty?(env.expected_ty) ->
        case check_match_bodies(env, arms, sty, env.expected_ty) do
          :skip -> :ok
          other -> other
        end

      true ->
        :ok
    end
  end

  defp check_match_bodies(env, arms, sty, ty) when sty in @int_widths do
    case int_arm_split(arms) do
      :none ->
        :skip

      {:leading, arm} ->
        check_arm_body(env, arm, sty, ty)

      {:default, arm, others} ->
        case check_arm_body(env, arm, sty, ty) do
          :ok -> check_arm_list(env, live_before_arms(others, sty), sty, ty)
          other -> other
        end
    end
  end

  # A leading wildcard or binding on `Option` types only that body. Checking
  # a later `Some` arm rejected `match x { _ => None, Some(v) => 1u8 }`, which
  # the #544 lowerer accepts. A `Some`/`None` pair is typed `Some` first.
  # Any other shape stays `:skip` so `adapt_opt_match` keeps its structure error.
  defp check_match_bodies(env, arms, {:option, _} = sty, ty) do
    case arms do
      [%{pat: {:wild, _}} = first | _] ->
        check_arm_body(env, first, sty, ty)

      [%{pat: {:ident_pat, name, _}} = first | _] when name != "None" ->
        check_arm_body(env, first, sty, ty)

      [a1, a2 | rest] ->
        cond do
          some_arm?(a1) and (opt_none_arm?(a2) or wild_arm?(a2)) ->
            check_option_pair(env, a1, a2, rest, sty, ty)

          opt_none_arm?(a1) and some_arm?(a2) ->
            check_option_pair(env, a2, a1, rest, sty, ty)

          true ->
            :skip
        end

      _ ->
        :skip
    end
  end

  defp check_match_bodies(_env, _arms, _sty, _ty), do: :skip

  defp opt_none_arm?(%{pat: pat}), do: opt_none_pat?(pat)
  defp wild_arm?(%{pat: {:wild, _}}), do: true
  defp wild_arm?(_), do: false

  defp check_option_pair(env, some_arm, other, rest, sty, ty) do
    case check_arm_body(env, some_arm, sty, ty) do
      :ok ->
        case check_arm_body(env, other, sty, ty) do
          :ok -> check_arm_list(env, rest, sty, ty)
          other_res -> other_res
        end

      other_res ->
        other_res
    end
  end

  defp check_arm_body(env, %{pat: pat, body: body}, sty, ty) do
    check_against(bind_arm_env(env, pat, sty), body, ty)
  end

  defp match_arm_infer_error(env, arms, sty) when sty in @int_widths do
    case int_arm_split(arms) do
      :none ->
        :ok

      # A leading wildcard or binding drops later arms before their bodies
      # are typed. Checking `0 => x` here rejected programs the #544 lowerer
      # accepts, and inverted `let y = match x { _ => 1u8, 0 => x }`.
      {:leading, arm} ->
        infer_arm_body(env, arm, sty)

      {:default, arm, others} ->
        with :ok <- infer_arm_body(env, arm, sty) do
          case arm_body_ty(env, arm, sty) do
            :unknown ->
              :ok

            ty ->
              check_arm_list(env, live_before_arms(others, sty), sty, ty)
          end
        end
    end
  end

  defp match_arm_infer_error(env, arms, sty) when is_tuple(sty) do
    case Enum.find(arms, &covers_some_arm?/1) do
      nil ->
        :ok

      arm ->
        env2 = bind_arm_env(env, arm.pat, sty)

        with :ok <- infer_error(env2, arm.body) do
          case arm_body_ty(env, arm, sty) do
            :unknown -> :ok
            ty -> check_arm_list(env, arms, sty, ty)
          end
        end
    end
  end

  defp match_arm_infer_error(_env, _arms, _sty), do: :ok

  defp check_arm_list(env, arms, sty, ty) do
    Enum.reduce_while(arms, :ok, fn arm, :ok ->
      case check_arm_body(env, arm, sty, ty) do
        :ok -> {:cont, :ok}
        :skip -> {:cont, :ok}
        err -> {:halt, err}
      end
    end)
  end

  defp catch_all_arm?(%{pat: pat}), do: catch_all_pat?(pat)
  defp catch_all_pat?({:wild, _}), do: true
  defp catch_all_pat?({:ident_pat, _, _}), do: true

  # One level only. Parentheses are already unwrapped, so `(_ | 0)` is flat
  # and `(0 | _) | 1` stays nested. A wildcard buried in that inner or is
  # not a catch-all.
  defp catch_all_pat?({:or_pat, subs, _}), do: Enum.any?(subs, &direct_wild_or_bind?/1)
  defp catch_all_pat?(_), do: false

  defp direct_wild_or_bind?({:wild, _}), do: true
  defp direct_wild_or_bind?({:ident_pat, _, _}), do: true
  defp direct_wild_or_bind?(_), do: false

  # With no flat catch-all, the #544 lowerer reports non-exhaustive and does
  # not type arm bodies. Flattening `(0 | _) | 1` would invent a wildcard
  # and accept the match, so this check runs before that flatten.
  defp int_exhaustive(arms, ty, span) when ty in @int_widths do
    case int_arm_split(arms) do
      :none ->
        err(
          span,
          "non-exhaustive match on integer type '#{format_simple_ty(ty)}'; add a wildcard '_' or binding arm"
        )

      _ ->
        :ok
    end
  end

  defp int_exhaustive(_arms, _ty, _span), do: :ok

  defp some_arm?(%{pat: pat}), do: some_pat?(pat)
  defp some_pat?({:tuple_struct_pat, "Some", _, _}), do: true
  defp some_pat?({:variant_tuple_pat, "Option", "Some", _, _}), do: true
  defp some_pat?({:or_pat, subs, _}), do: Enum.any?(subs, &some_pat?/1)
  defp some_pat?(_), do: false

  defp covers_some_arm?(%{pat: pat}), do: covers_some_pat?(pat)
  defp covers_some_pat?({:wild, _}), do: true
  defp covers_some_pat?({:ident_pat, "None", _}), do: false
  defp covers_some_pat?({:ident_pat, _, _}), do: true
  defp covers_some_pat?({:or_pat, subs, _}), do: Enum.any?(subs, &covers_some_pat?/1)
  defp covers_some_pat?(pat), do: some_pat?(pat)

  defp bind_arm_env(env, {:ident_pat, "None", _}, {:option, _}), do: env

  defp bind_arm_env(env, {:ident_pat, name, _}, sty),
    do: push_var_env(env, name, sty)

  defp bind_arm_env(env, {:or_pat, subs, _}, sty),
    do: Enum.reduce(subs, env, fn sub, acc -> bind_arm_env(acc, sub, sty) end)

  defp bind_arm_env(env, {:tuple_struct_pat, "Some", [sub], _}, {:option, inner}),
    do: bind_arm_env(env, sub, inner)

  defp bind_arm_env(env, {:variant_tuple_pat, "Option", "Some", [sub], _}, {:option, inner}),
    do: bind_arm_env(env, sub, inner)

  defp bind_arm_env(env, _pat, _sty), do: env

  defp block_ty_env(env, []), do: {:ok, env}

  defp block_ty_env(_env, [{:expr_stmt, {:return, _, _}, _} | _]), do: :unknown

  defp block_ty_env(env, [{:let, {:ident_pat, name, _}, ann, rhs, _} | rest]) do
    ty = let_binding_ty(env, ann, rhs)
    block_ty_env(push_var_env(env, name, ty), rest)
  end

  defp block_ty_env(env, [{:let, {:wild, _}, _ann, _rhs, _} | rest]) do
    block_ty_env(
      %{env | stack: [:anon | env.stack], ty_env: push_ty_env(env.ty_env, :rtyUnit)},
      rest
    )
  end

  defp block_ty_env(env, [{:let, {:unit_pat, _}, ann, rhs, _} | rest]) do
    case unit_rhs_ty(env, ann, rhs) do
      :unit ->
        block_ty_env(
          %{env | stack: [:anon | env.stack], ty_env: push_ty_env(env.ty_env, :rtyUnit)},
          rest
        )

      ty ->
        if known_slice_ty?(ty) do
          :unknown
        else
          block_ty_env(
            %{env | stack: [:anon | env.stack], ty_env: push_ty_env(env.ty_env, :rtyUnit)},
            rest
          )
        end
    end
  end

  defp block_ty_env(env, [{:expr_stmt, _expr, _} | rest]),
    do:
      block_ty_env(
        %{env | stack: [:anon | env.stack], ty_env: push_ty_env(env.ty_env, :rtyUnit)},
        rest
      )

  defp block_ty_env(_env, _rest), do: :unknown

  defp pos_in_range?(n, :u8), do: n >= 0 and n <= @u8_max
  defp pos_in_range?(n, :u32), do: n >= 0 and n <= @u32_max
  defp pos_in_range?(n, :u64), do: n >= 0 and n <= @u64_max
  defp pos_in_range?(n, :i64), do: n >= 0 and n <= @i64_max

  defp neg_in_range?(n), do: n >= 0 and n <= @i64_min_abs

  defp pat_binds?({:wild, _}, _option?), do: false
  defp pat_binds?({:int_pat, _, _, _}, _option?), do: false
  defp pat_binds?({:neg_int_pat, _, _, _}, _option?), do: false
  defp pat_binds?({:bool_pat, _, _}, _option?), do: false
  defp pat_binds?({:unit_pat, _}, _option?), do: false
  defp pat_binds?({:ident_pat, "None", _}, true), do: false
  defp pat_binds?({:ident_pat, _, _}, _option?), do: true
  defp pat_binds?({:variant_unit_pat, "Option", "None", _}, _option?), do: false

  # First-slice Option payloads are integer widths, never Option, so `None`
  # inside `Some(...)` is not an Option constructor.
  defp pat_binds?({:tuple_struct_pat, "Some", subs, _}, _option?),
    do: Enum.any?(subs, &pat_binds?(&1, false))

  defp pat_binds?({:variant_tuple_pat, "Option", "Some", subs, _}, _option?),
    do: Enum.any?(subs, &pat_binds?(&1, false))

  defp pat_binds?({:or_pat, subs, _}, option?), do: Enum.any?(subs, &pat_binds?(&1, option?))
  # Tuples, structs, and variants other than Some/None are not listed above.
  # They may bind. Classifying them as non-binding lets a leading `_` drop them.
  defp pat_binds?(_, _option?), do: true

  # Parentheses in `0 | (1 | 2)` and `(0 | 1) | 2` are nested or-patterns.
  # Flatten every level while retaining each alternative's original arm index
  # so every live arm not emitted into the runtime match is wrapped in
  # `pCheckArm` and verified by RustCore.
  defp expand_indexed_or_arms(indexed_arms) do
    Enum.flat_map(indexed_arms, fn {%{pat: pat} = arm, i} ->
      case flatten_or(pat) do
        {:alts, alts} -> Enum.map(alts, fn sp -> {%{arm | pat: sp}, i} end)
        :one -> [{arm, i}]
      end
    end)
  end

  defp flatten_or({:or_pat, subpats, _}),
    do: {:alts, Enum.flat_map(subpats, &or_alts/1)}

  defp flatten_or(_pat), do: :one

  defp or_alts({:or_pat, subpats, _}), do: Enum.flat_map(subpats, &or_alts/1)
  defp or_alts(pat), do: [pat]

  defp opt_some_pat?({:tuple_struct_pat, "Some", _, _}), do: true
  defp opt_some_pat?({:variant_tuple_pat, "Option", "Some", _, _}), do: true
  defp opt_some_pat?(_), do: false

  defp opt_none_pat?({:ident_pat, "None", _}), do: true
  defp opt_none_pat?({:variant_unit_pat, "Option", "None", _}), do: true
  defp opt_none_pat?(_), do: false

  defp adapt_opt_match_preserving(env, p_scrut, arms, span, inner) do
    indexed_arms = Enum.with_index(arms)
    expanded = expand_indexed_or_arms(indexed_arms)

    with {:ok, p_match, emitted_ix} <- adapt_opt_match(env, p_scrut, expanded, span, inner) do
      dropped =
        for {arm, i} <- indexed_arms, not MapSet.member?(emitted_ix, i), do: {arm, i}

      if dropped == [] do
        {:ok, p_match}
      else
        drop_env_base =
          if is_nil(env.expected_ty) do
            match_ty = core_simple_ty(p_match, env.ty_env, :noRTy)
            if known_slice_ty?(match_ty), do: with_expected(env, match_ty), else: env
          else
            env
          end

        wrap_dropped_arms(drop_env_base, dropped, %{}, p_match, fn base_env, pat, aspan ->
          option_arm_bind(base_env, pat, inner, aspan)
        end)
      end
    end
  end

  defp adapt_opt_match(env, p_scrut, [{arm1, i1}, {arm2, i2} | _], span, inner) do
    emitted_ix = MapSet.new([i1, i2])

    cond do
      opt_some_pat?(arm1.pat) and (opt_none_pat?(arm2.pat) or match?({:wild, _}, arm2.pat)) ->
        with {:ok, {has_var, vname, some_env}} <-
               extract_some_binder(env, arm1.pat, arm1.span, inner),
             {:ok, {p_some, p_none}} <-
               adapt_pair_with_fallback(some_env, arm1.body, env, arm2.body) do
          {:ok, {:pMatchOpt, p_scrut, has_var, vname, p_some, p_none}, emitted_ix}
        end

      opt_none_pat?(arm1.pat) and opt_some_pat?(arm2.pat) ->
        with {:ok, {has_var, vname, some_env}} <-
               extract_some_binder(env, arm2.pat, arm2.span, inner),
             {:ok, {p_none, p_some}} <-
               adapt_pair_with_fallback(env, arm1.body, some_env, arm2.body) do
          {:ok, {:pMatchOptRev, p_scrut, p_none, has_var, vname, p_some}, emitted_ix}
        end

      opt_none_pat?(arm1.pat) and match?({:wild, _}, arm2.pat) ->
        with {:ok, {p_none, p_some}} <-
               adapt_pair_with_fallback(env, arm1.body, env, arm2.body) do
          {:ok, {:pMatchOptRev, p_scrut, p_none, false, "v", p_some}, emitted_ix}
        end

      true ->
        err(
          span,
          "first-slice Option match requires exhaustive Some(x)/Some(_) and None/_ arms without nested sub-patterns"
        )
    end
  end

  defp adapt_opt_match(_env, _p_scrut, _arms, span, _inner) do
    err(span, "non-exhaustive match on Option; provide both Some(...) and None arms")
  end

  defp adapt_pair_with_fallback(env1, body1, env2, body2) when not is_nil(env1.expected_ty) do
    with {:ok, p1} <- adapt_expr(env1, body1),
         {:ok, p2} <- adapt_expr(env2, body2) do
      {:ok, {p1, p2}}
    end
  end

  defp adapt_pair_with_fallback(env1, body1, env2, body2) do
    case adapt_expr(env1, body1) do
      {:ok, p1} ->
        ty1 = core_simple_ty(p1, env1.ty_env, :noRTy)
        env2_eff = if known_slice_ty?(ty1), do: with_expected(env2, ty1), else: env2

        with {:ok, p2} <- adapt_expr(env2_eff, body2) do
          {:ok, {p1, p2}}
        end

      {:error, _} = err1 ->
        case adapt_expr(env2, body2) do
          {:ok, p2} ->
            ty2 = core_simple_ty(p2, env2.ty_env, :noRTy)

            if known_slice_ty?(ty2) do
              with {:ok, p1} <- adapt_expr(with_expected(env1, ty2), body1) do
                {:ok, {p1, p2}}
              end
            else
              err1
            end

          {:error, _} ->
            err1
        end
    end
  end

  defp extract_some_binder(env, pat, span, inner) do
    {label, subpats} =
      case pat do
        {:tuple_struct_pat, "Some", ps, _} -> {"Some", ps}
        {:variant_tuple_pat, "Option", "Some", ps, _} -> {"Option::Some", ps}
      end

    case subpats do
      [{:wild, _}] ->
        {:ok, {false, "v", env}}

      [{:ident_pat, "None", pspan}] ->
        err(pspan, "nested Option pattern 'Some(None)' is outside the first verified slice")

      [{:ident_pat, name, _}] ->
        # `inner` is the Option payload width recovered via RustCore, so
        # `Some(v) => match v { ... }` sees `v`'s width in both stack and ty_env.
        {:ok, {true, name, push_var_env(env, name, inner)}}

      [_] ->
        err(span, "nested patterns inside Some(...) are outside the first verified slice")

      _ ->
        err(span, "#{label} pattern expects 1 sub-pattern, got #{length(subpats)}")
    end
  end

  defp adapt_int_match_preserving(env, p_scrut, arms, span, ty) do
    indexed_arms = Enum.with_index(arms)
    expanded = expand_indexed_or_arms(indexed_arms)

    with {:ok, {arm_env_base, pre_adapted}} <- infer_int_match_env(env, arms, ty),
         {:ok, p_arms, emitted_ix} <-
           build_int_arms(
             arm_env_base,
             expanded,
             MapSet.new(),
             MapSet.new(),
             pre_adapted,
             span,
             ty
           ) do
      p_match = {:pMatchInt, p_scrut, p_arms}
      dropped_live = dropped_live_int_arms(arms, indexed_arms, emitted_ix, ty)

      wrap_dropped_arms(arm_env_base, dropped_live, pre_adapted, p_match, fn base_env,
                                                                             pat,
                                                                             aspan ->
        int_arm_bind(base_env, pat, ty, aspan)
      end)
    end
  end

  defp infer_int_match_env(env, _arms, _ty) when not is_nil(env.expected_ty) do
    {:ok, {env, %{}}}
  end

  defp infer_int_match_env(env, arms, ty) do
    lead =
      case int_arm_split(arms) do
        {:leading, arm} -> {arm, 0}
        {:default, arm, before_arms} -> {arm, length(before_arms)}
        :none -> nil
      end

    case lead do
      nil ->
        {:ok, {env, %{}}}

      {lead_arm, lead_idx} ->
        with {:ok, {_opt_bind, lead_env}} <- int_arm_bind(env, lead_arm.pat, ty, lead_arm.span),
             {:ok, p_lead} <- adapt_expr(lead_env, lead_arm.body) do
          lead_ty = core_simple_ty(p_lead, lead_env.ty_env, :noRTy)
          arm_env_base = if known_slice_ty?(lead_ty), do: with_expected(env, lead_ty), else: env
          {:ok, {arm_env_base, %{lead_idx => p_lead}}}
        end
    end
  end

  defp dropped_live_int_arms(arms, indexed_arms, emitted_ix, ty) do
    case int_arm_split(arms) do
      {:leading, first} ->
        if MapSet.member?(emitted_ix, 0), do: [], else: [{first, 0}]

      {:default, default_arm, before_arms} ->
        default_idx = length(before_arms)
        ref_ix = reference_cover_indexes(before_arms, ty)

        dropped_default =
          if MapSet.member?(emitted_ix, default_idx), do: [], else: [{default_arm, default_idx}]

        dropped_before =
          for {arm, i} <- Enum.with_index(before_arms),
              MapSet.member?(ref_ix, i) and not MapSet.member?(emitted_ix, i),
              do: {arm, i}

        dropped_default ++ dropped_before

      :none ->
        for {arm, i} <- indexed_arms, not MapSet.member?(emitted_ix, i), do: {arm, i}
    end
  end

  defp wrap_dropped_arms(_env, [], _pre_adapted, p_expr, _bind_fn), do: {:ok, p_expr}

  defp wrap_dropped_arms(env, dropped, pre_adapted, p_expr, bind_fn) do
    Enum.reduce_while(dropped, {:ok, p_expr}, fn {arm, i}, {:ok, acc} ->
      with {:ok, {opt_bind, arm_env}} <- bind_fn.(env, arm.pat, arm.span),
           {:ok, p_extra} <- adapt_or_cached(pre_adapted, i, arm_env, arm.body) do
        {:cont, {:ok, {:pCheckArm, opt_bind, p_extra, acc}}}
      else
        {:error, _} = e -> {:halt, e}
      end
    end)
  end

  defp adapt_or_cached(pre_adapted, idx, arm_env, body) do
    case Map.fetch(pre_adapted, idx) do
      {:ok, p_cached} -> {:ok, p_cached}
      :error -> adapt_expr(arm_env, body)
    end
  end

  defp int_arm_bind(env, {:wild, _}, _ty, _span), do: {:ok, {:noRTy, env}}
  defp int_arm_bind(env, {:int_pat, _, _, _}, _ty, _span), do: {:ok, {:noRTy, env}}
  defp int_arm_bind(env, {:neg_int_pat, _, _, _}, _ty, _span), do: {:ok, {:noRTy, env}}
  defp int_arm_bind(env, {:or_pat, _, _}, _ty, _span), do: {:ok, {:noRTy, env}}

  defp int_arm_bind(env, {:ident_pat, name, _}, ty, span) do
    case simple_to_rty(ty) do
      {:ok, rty} ->
        {:ok, {{:someRTy, rty}, push_var_env(env, name, ty)}}

      :error ->
        err(span, "cannot determine binder type for '#{name}' in the first verified slice")
    end
  end

  defp int_arm_bind(_env, _pat, _ty, span),
    do: err(span, "pattern in match is outside the first verified slice")

  defp option_arm_bind(env, {:wild, _}, _inner, _span), do: {:ok, {:noRTy, env}}
  defp option_arm_bind(env, {:ident_pat, "None", _}, _inner, _span), do: {:ok, {:noRTy, env}}

  defp option_arm_bind(env, {:variant_unit_pat, "Option", "None", _}, _inner, _span),
    do: {:ok, {:noRTy, env}}

  defp option_arm_bind(env, {:or_pat, _, _}, _inner, _span), do: {:ok, {:noRTy, env}}

  defp option_arm_bind(env, {:ident_pat, name, _}, inner, span) do
    opt_ty = {:option, inner}

    case simple_to_rty(opt_ty) do
      {:ok, rty} ->
        {:ok, {{:someRTy, rty}, push_var_env(env, name, opt_ty)}}

      :error ->
        err(span, "cannot determine binder type for '#{name}' in the first verified slice")
    end
  end

  defp option_arm_bind(env, {:tuple_struct_pat, "Some", [sub], _}, inner, span),
    do: option_some_sub_bind(env, sub, inner, span)

  defp option_arm_bind(env, {:variant_tuple_pat, "Option", "Some", [sub], _}, inner, span),
    do: option_some_sub_bind(env, sub, inner, span)

  defp option_arm_bind(_env, _pat, _inner, span),
    do: err(span, "pattern in match is outside the first verified slice")

  defp option_some_sub_bind(env, {:wild, _}, _inner, _span), do: {:ok, {:noRTy, env}}
  defp option_some_sub_bind(env, {:int_pat, _, _, _}, _inner, _span), do: {:ok, {:noRTy, env}}
  defp option_some_sub_bind(env, {:neg_int_pat, _, _, _}, _inner, _span), do: {:ok, {:noRTy, env}}
  defp option_some_sub_bind(env, {:or_pat, _, _}, _inner, _span), do: {:ok, {:noRTy, env}}

  defp option_some_sub_bind(_env, {:ident_pat, "None", pspan}, _inner, _span),
    do: err(pspan, "nested Option pattern 'Some(None)' is outside the first verified slice")

  defp option_some_sub_bind(env, {:ident_pat, name, _}, inner, span) do
    case simple_to_rty(inner) do
      {:ok, rty} ->
        {:ok, {{:someRTy, rty}, push_var_env(env, name, inner)}}

      :error ->
        err(span, "cannot determine binder type for '#{name}' in the first verified slice")
    end
  end

  defp option_some_sub_bind(_env, _sub, _inner, span),
    do: err(span, "nested patterns inside Some(...) are outside the first verified slice")

  defp build_int_arms(_env, [], _seen, _emitted, _pre_adapted, span, _ty) do
    err(span, "non-exhaustive match on integer; add a wildcard '_' or variable catch-all arm")
  end

  defp build_int_arms(
         env,
         [{%{pat: pat, body: body, span: aspan}, idx} | rest],
         seen,
         emitted,
         pre_adapted,
         mspan,
         ty
       ) do
    case pat do
      {:wild, _} ->
        with {:ok, p_def} <- adapt_or_cached(pre_adapted, idx, env, body) do
          {:ok, {:pIntWild, p_def}, MapSet.put(emitted, idx)}
        end

      {:ident_pat, name, _} ->
        env2 = push_var_env(env, name, ty)

        with {:ok, p_def} <- adapt_or_cached(pre_adapted, idx, env2, body) do
          {:ok, {:pIntBind, name, p_def}, MapSet.put(emitted, idx)}
        end

      {:int_pat, n, suf, pspan} ->
        with {:ok, opt_w} <- adapt_pos_suffix(suf, pspan),
             :ok <-
               if(n >= 0 and n <= @u64_max,
                 do: :ok,
                 else: err(pspan, "integer pattern '#{n}' exceeds 64-bit unsigned range")
               ) do
          key = {:pos, n}

          if MapSet.member?(seen, key) do
            build_int_arms(env, rest, seen, emitted, pre_adapted, mspan, ty)
          else
            with {:ok, p_arm} <- adapt_or_cached(pre_adapted, idx, env, body),
                 {:ok, p_rest, emitted2} <-
                   build_int_arms(
                     env,
                     rest,
                     MapSet.put(seen, key),
                     MapSet.put(emitted, idx),
                     pre_adapted,
                     mspan,
                     ty
                   ) do
              {:ok, {:pIntArmPos, opt_w, n, p_arm, p_rest}, emitted2}
            end
          end
        end

      {:neg_int_pat, n, suf, pspan} ->
        with {:ok, opt_w} <- adapt_neg_suffix(suf, pspan),
             :ok <-
               if(n >= 0 and n <= @i64_min_abs,
                 do: :ok,
                 else: err(pspan, "integer pattern '-#{n}' is out of range for i64")
               ) do
          key = if n == 0, do: {:pos, 0}, else: {:neg, n}

          if MapSet.member?(seen, key) do
            build_int_arms(env, rest, seen, emitted, pre_adapted, mspan, ty)
          else
            with {:ok, p_arm} <- adapt_or_cached(pre_adapted, idx, env, body),
                 {:ok, p_rest, emitted2} <-
                   build_int_arms(
                     env,
                     rest,
                     MapSet.put(seen, key),
                     MapSet.put(emitted, idx),
                     pre_adapted,
                     mspan,
                     ty
                   ) do
              {:ok, {:pIntArmNeg, opt_w, n, p_arm, p_rest}, emitted2}
            end
          end
        end

      _ ->
        err(aspan, "pattern in match is outside the first verified slice")
    end
  end

  defp adapt_pos_suffix(nil, _span), do: {:ok, :noWidth}
  defp adapt_pos_suffix("u8", _span), do: {:ok, {:someWidth, :wU8}}
  defp adapt_pos_suffix("u32", _span), do: {:ok, {:someWidth, :wU32}}
  defp adapt_pos_suffix("u64", _span), do: {:ok, {:someWidth, :wU64}}
  defp adapt_pos_suffix("i64", _span), do: {:ok, {:someWidth, :wI64}}

  defp adapt_pos_suffix(suf, span) when is_binary(suf) do
    if MapSet.member?(@unsupported_int_suffixes, suf) do
      err(span, "integer type '#{suf}' is not supported (supported: u8, u32, u64, i64)")
    else
      err(span, "unsupported integer literal suffix '#{suf}'")
    end
  end

  defp adapt_neg_suffix(nil, _span), do: {:ok, :noWidth}
  defp adapt_neg_suffix("i64", _span), do: {:ok, {:someWidth, :wI64}}

  defp adapt_neg_suffix(suf, span) when suf in ["u8", "u32", "u64"],
    do: err(span, "cannot negate unsigned integer literal '#{suf}'")

  defp adapt_neg_suffix(suf, span) when is_binary(suf) do
    if MapSet.member?(@unsupported_int_suffixes, suf) do
      err(span, "integer type '#{suf}' is not supported (supported: u8, u32, u64, i64)")
    else
      err(span, "unsupported integer literal suffix '#{suf}'")
    end
  end

  defp lookup_de_bruijn([], _name, _idx), do: :none
  defp lookup_de_bruijn([{:var, name, _ty} | _], name, idx), do: {:ok, idx}
  defp lookup_de_bruijn([_ | rest], name, idx), do: lookup_de_bruijn(rest, name, idx + 1)

  defp local_bound?(stack, name), do: match?({:ok, _}, lookup_de_bruijn(stack, name, 0))

  defp lookup_var_ty([{:var, name, ty} | _], name), do: ty
  defp lookup_var_ty([_ | rest], name), do: lookup_var_ty(rest, name)
  defp lookup_var_ty([], _name), do: :unknown

  defp ast_span(node, default \\ {1, 1})

  defp ast_span({_, %{span: {l, c}}}, _default) when is_integer(l) and is_integer(c), do: {l, c}

  defp ast_span(tuple, default) when is_tuple(tuple) and tuple_size(tuple) > 0 do
    case elem(tuple, tuple_size(tuple) - 1) do
      {l, c} when is_integer(l) and is_integer(c) -> {l, c}
      _ -> default
    end
  end

  defp ast_span(_other, default), do: default

  defp list_to_param_list(list) do
    List.foldr(list, :paramNil, fn p, acc -> {:paramCons, p, acc} end)
  end

  defp list_to_pprog(list) do
    List.foldr(list, :pprogNil, fn item, acc -> {:pprogCons, item, acc} end)
  end

  # -- Untrusted Printer: Muro TProg -> Muro `.muro` source text --------------

  @doc """
  Print an emitted `TProg` value to `.muro` source text using PR #544's
  identifier folding and expression formatting conventions.
  """
  @spec print_tprog(term(), MapSet.t(String.t()), keyword()) :: String.t()
  def print_tprog(tprog, top_names \\ MapSet.new(), opts \\ []) do
    tfns = tprog_to_list(tprog)
    def_blocks = Enum.map(tfns, &print_tfn(&1, top_names))
    header = build_header(opts)
    body = Enum.join([header | def_blocks], "\n\n") <> "\n"
    append_laws(body, Keyword.get(opts, :laws))
  end

  defp build_header(opts) do
    label =
      case Keyword.get(opts, :file) do
        name when is_binary(name) and name != "" -> " (#{name})"
        _ -> ""
      end

    """
    -- Lowered from Rust#{label} by muro lower --from rust.
    -- Semantics: pure total subset with explicit wrapping/checked integer ops.
    """
    |> String.trim_trailing("\n")
  end

  defp append_laws(body, nil), do: body

  defp append_laws(body, {label, laws_text}) when is_binary(laws_text) do
    trimmed = String.trim(laws_text)

    if trimmed == "" do
      body
    else
      body <> "\n-- Laws from #{label}\n\n" <> trimmed <> "\n"
    end
  end

  defp tprog_to_list(:tprogNil), do: []
  defp tprog_to_list({:tprogCons, head, tail}), do: [head | tprog_to_list(tail)]

  defp tparams_to_list(:tparamNil), do: []
  defp tparams_to_list({:tparamCons, head, tail}), do: [head | tparams_to_list(tail)]

  defp print_tfn({:mkTFn, true, mname, :tparamNil, ret_tty, body}, top_names) do
    env = %{stack: [], taken: top_names}
    tm = print_texpr(body, env)
    "def #{mname} : run #{print_tty(ret_tty)} :=\n  #{term_text(tm)}"
  end

  defp print_tfn({:mkTFn, _is_const, mname, tparams, ret_tty, body}, top_names) do
    params = tparams_to_list(tparams)

    {param_specs, stack, taken} =
      Enum.reduce(params, {[], [], top_names}, fn {:mkTParam, used, raw_name, tty},
                                                  {specs, st, tk} ->
        if not used or raw_name == "_" do
          {[{:wild, tty} | specs], ["_" | st], tk}
        else
          {mv, tk2} = Names.claim_var(raw_name, tk)
          {[{:named, mv, tty} | specs], [mv | st], tk2}
        end
      end)

    param_specs = Enum.reverse(param_specs)
    env = %{stack: stack, taken: taken}
    body_tm = print_texpr(body, env)
    ret_str = print_tty(ret_tty)

    case param_specs do
      [] ->
        "def #{mname} : run #{ret_str} :=\n#{indent(term_text(body_tm), 2)}"

      _ ->
        pi_prefix =
          Enum.map_join(param_specs, "", fn
            {:wild, tty} -> "Π (_ : #{print_tty(tty)}) → "
            {:named, mv, tty} -> "Π (+ #{mv} : #{print_tty(tty)}) → "
          end)

        lam_prefix =
          Enum.map_join(param_specs, " ", fn
            {:wild, tty} -> "λ (_ : #{print_tty(tty)}) →"
            {:named, mv, tty} -> "λ (+ #{mv} : #{print_tty(tty)}) →"
          end)

        "def #{mname} : run #{pi_prefix}#{ret_str} :=\n  #{lam_prefix}\n#{indent(term_text(body_tm), 4)}"
    end
  end

  defp print_texpr({:tVar, idx}, env) do
    {:atom, Enum.fetch!(env.stack, idx)}
  end

  defp print_texpr({:tWord, wv}, _env) do
    case wv do
      {:wvU8, x} -> {:expr, "toU8 #{x}"}
      {:wvU32, x} -> {:expr, "toU32 #{x}"}
      {:wvU64, x} -> {:expr, "toU64 #{x}"}
      {:wvI64, x} -> {:expr, "toI64 #{x}"}
    end
  end

  defp print_texpr({:tBool, true}, _env), do: {:atom, "wtrue"}
  defp print_texpr({:tBool, false}, _env), do: {:atom, "wfalse"}
  defp print_texpr(:tUnit, _env), do: {:atom, "tt"}

  defp print_texpr({:tSome, _w, inner}, env) do
    tm = print_texpr(inner, env)
    {:expr, "wsome #{as_atom(tm)}"}
  end

  defp print_texpr({:tNone, w}, env) do
    {ov, _} = Names.claim("o", env.taken)
    {:atom, "((λ (+ #{ov} : Opt #{print_width_ty(w)}) → #{ov}) wnone)"}
  end

  defp print_texpr({:tNoti, inner}, env) do
    tm = print_texpr(inner, env)
    {:expr, "noti #{as_atom(tm)}"}
  end

  defp print_texpr({:tBinWord, op, lhs, rhs}, env) do
    ltm = print_texpr(lhs, env)
    rtm = print_texpr(rhs, env)
    {:expr, "#{print_tword_op(op)} #{as_atom(ltm)} #{as_atom(rtm)}"}
  end

  defp print_texpr({:tLet, false, _name, tty, rhs, body}, env) do
    rhs_tm = print_texpr(rhs, env)
    body_tm = print_texpr(body, %{env | stack: ["_" | env.stack]})
    {:atom, "((λ (_ : #{print_tty(tty)}) → #{term_text(body_tm)}) #{as_atom(rhs_tm)})"}
  end

  defp print_texpr({:tLet, true, name, tty, rhs, body}, env) do
    rhs_tm = print_texpr(rhs, env)
    {mv, taken2} = Names.claim_var(name, env.taken)
    body_tm = print_texpr(body, %{env | stack: [mv | env.stack], taken: taken2})
    {:atom, "((λ (+ #{mv} : #{print_tty(tty)}) → #{term_text(body_tm)}) #{as_atom(rhs_tm)})"}
  end

  defp print_texpr({:tMatchBool, mot, scrut, true_br, false_br}, env) do
    s_tm = print_texpr(scrut, env)
    t_tm = print_texpr(true_br, env)
    f_tm = print_texpr(false_br, env)

    {:match,
     "match #{as_atom(s_tm)} motive (λ _ → #{print_tty(mot)})\n  | wtrue => #{arm_text(t_tm)}\n  | wfalse => #{arm_text(f_tm)}"}
  end

  defp print_texpr({:tMatchOpt, _w, mot, scrut, used, name, some_br, none_br}, env) do
    s_tm = print_texpr(scrut, env)
    some_base = if used and name != "_", do: name, else: "v"
    {some_var, taken2} = Names.claim_var(some_base, env.taken)
    some_tm = print_texpr(some_br, %{env | stack: [some_var | env.stack], taken: taken2})
    none_tm = print_texpr(none_br, env)

    {:match,
     "match #{as_atom(s_tm)} motive (λ _ → #{print_tty(mot)})\n  | wsome #{some_var} => #{arm_text(some_tm)}\n  | wnone => #{arm_text(none_tm)}"}
  end

  defp print_width_ty(:wU8), do: "U8"
  defp print_width_ty(:wU32), do: "U32"
  defp print_width_ty(:wU64), do: "U64"
  defp print_width_ty(:wI64), do: "I64"

  defp print_tty(:ttyU8), do: "U8"
  defp print_tty(:ttyU32), do: "U32"
  defp print_tty(:ttyU64), do: "U64"
  defp print_tty(:ttyI64), do: "I64"
  defp print_tty(:ttyBool), do: "WBool"
  defp print_tty(:ttyUnit), do: "Unit"
  defp print_tty({:ttyOpt, w}), do: "Opt #{print_width_ty(w)}"

  defp print_tword_op(:twAddi), do: "addi"
  defp print_tword_op(:twSubi), do: "subi"
  defp print_tword_op(:twMuli), do: "muli"
  defp print_tword_op(:twAddc), do: "addc"
  defp print_tword_op(:twSubc), do: "subc"
  defp print_tword_op(:twMulc), do: "mulc"
  defp print_tword_op(:twDivi), do: "divi"
  defp print_tword_op(:twRemi), do: "remi"
  defp print_tword_op(:twAndi), do: "andi"
  defp print_tword_op(:twOri), do: "ori"
  defp print_tword_op(:twXori), do: "xori"
  defp print_tword_op(:twEqi), do: "eqi"
  defp print_tword_op(:twLti), do: "lti"
  defp print_tword_op(:twLei), do: "lei"

  defp term_text({_tag, text}), do: text

  defp as_atom({:atom, text}), do: text
  defp as_atom({_tag, text}), do: "(#{text})"

  defp arm_text({:match, text}), do: "(\n#{indent(text, 4)})"
  defp arm_text({_tag, text}), do: text

  defp indent(text, spaces) do
    pad = String.duplicate(" ", spaces)

    text
    |> String.split("\n")
    |> Enum.map_join("\n", &(pad <> &1))
  end

  defp err({line, col}, msg), do: {:error, "#{line}:#{col}: #{msg}"}
end
