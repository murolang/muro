defmodule Muro.Lower.Rust.Parser do
  @moduledoc """
  Hand-written recursive-descent and Pratt parser for the pure Rust subset.

  Every out-of-subset construct recognized in Rust syntax is refused with a
  `line:col` message naming that construct rather than silently skipped or
  approximated.
  """

  alias Muro.Lower.Rust.Lexer

  @allowed_derives MapSet.new(~w(Clone Copy Debug PartialEq Eq))
  @unsupported_ints MapSet.new(~w(i8 i16 i32 i128 isize u16 u128 usize))
  @float_types MapSet.new(~w(f16 f32 f64 f128))
  @assign_ops MapSet.new(~w(= += -= *= /= %= &= |= ^= <<= >>=))

  @spec parse(String.t()) :: {:ok, [term()]} | {:error, String.t()}
  def parse(source) when is_binary(source) do
    with {:ok, tokens} <- Lexer.tokenize(source) do
      parse_items(tokens, [])
    end
  end

  # -- top-level items --------------------------------------------------------

  defp parse_items([{:eof, nil, _}], acc), do: {:ok, Enum.reverse(acc)}

  defp parse_items(tokens, acc) do
    with {:ok, tokens} <- parse_attributes(tokens),
         {:ok, item, rest} <- parse_item(tokens) do
      parse_items(rest, [item | acc])
    end
  end

  # Allow only `#[derive(Clone, Copy, Debug, PartialEq, Eq)]`.
  defp parse_attributes([{:sym, "#", span}, {:sym, "!", _} | _]) do
    err(span, "inner attributes ('#![...]') are not supported")
  end

  defp parse_attributes([{:sym, "#", span}, {:sym, "[", _} | rest]) do
    case rest do
      [{:ident, "derive", _}, {:sym, "(", _} | after_lp] ->
        with {:ok, after_rp} <- parse_derive_list(after_lp, []),
             {:ok, after_rb} <- expect_sym(after_rp, "]") do
          parse_attributes(after_rb)
        end

      [{:ident, attr, _} | _] ->
        err(
          span,
          "attribute '#[#{attr}]' is not supported (only #[derive(Clone, Copy, Debug, PartialEq, Eq)] is allowed)"
        )

      [{:kw, attr, _} | _] ->
        err(
          span,
          "attribute '#[#{attr}]' is not supported (only #[derive(Clone, Copy, Debug, PartialEq, Eq)] is allowed)"
        )

      _ ->
        err(span, "unsupported attribute syntax")
    end
  end

  defp parse_attributes(tokens), do: {:ok, tokens}

  defp parse_derive_list([{:sym, ")", _} | rest], _acc), do: {:ok, rest}

  defp parse_derive_list([{:ident, name, span} | rest], acc) do
    cond do
      match?([{:sym, "::", _} | _], rest) ->
        err(span, "path derive trait '#{name}::...' is not supported")

      not MapSet.member?(@allowed_derives, name) ->
        err(
          span,
          "unsupported derive trait '#{name}' (allowed: Clone, Copy, Debug, PartialEq, Eq)"
        )

      true ->
        case rest do
          [{:sym, ",", _} | rest2] -> parse_derive_list(rest2, [name | acc])
          [{:sym, ")", _} | rest2] -> {:ok, rest2}
          [tok | _] -> err(tok_span(tok), "expected ',' or ')' in #[derive(...)]")
        end
    end
  end

  defp parse_derive_list([tok | _], _acc) do
    err(tok_span(tok), "expected trait name in #[derive(...)]")
  end

  defp parse_item([{:kw, "pub", span}, {:sym, "(", _} | _]) do
    err(span, "restricted visibility 'pub(...)' is not supported")
  end

  defp parse_item([{:kw, "pub", _} | rest]), do: parse_item_after_vis(rest)
  defp parse_item(tokens), do: parse_item_after_vis(tokens)

  defp parse_item_after_vis([{:kw, "unsafe", span} | _]),
    do: err(span, "'unsafe' is not supported")

  defp parse_item_after_vis([{:kw, "async", span} | _]),
    do: err(span, "'async' is not supported")

  defp parse_item_after_vis([{:kw, "extern", span} | _]),
    do: err(span, "'extern' is not supported")

  defp parse_item_after_vis([{:kw, "impl", span} | _]),
    do: err(span, "'impl' blocks are not supported")

  defp parse_item_after_vis([{:kw, "trait", span} | _]),
    do: err(span, "'trait' declarations are not supported")

  defp parse_item_after_vis([{:kw, "mod", span} | _]),
    do: err(span, "'mod' declarations are not supported")

  defp parse_item_after_vis([{:kw, "use", span} | _]),
    do: err(span, "'use' imports are not supported")

  defp parse_item_after_vis([{:kw, "type", span} | _]),
    do: err(span, "'type' aliases are not supported")

  defp parse_item_after_vis([{:kw, "static", span} | _]),
    do: err(span, "'static' items are not supported")

  defp parse_item_after_vis([{:kw, "union", span} | _]),
    do: err(span, "'union' declarations are not supported")

  defp parse_item_after_vis([{:kw, "macro_rules", span} | _]),
    do: err(span, "macros ('macro_rules!') are not supported")

  defp parse_item_after_vis([{:ident, name, span}, {:sym, "!", _} | _]),
    do: err(span, "macro invocation '#{name}!' is not supported")

  defp parse_item_after_vis([{:kw, "fn", span} | rest]), do: parse_fn(rest, span)
  defp parse_item_after_vis([{:kw, "struct", span} | rest]), do: parse_struct(rest, span)
  defp parse_item_after_vis([{:kw, "enum", span} | rest]), do: parse_enum(rest, span)

  defp parse_item_after_vis([{:kw, "const", span}, {:kw, "fn", _} | _]),
    do: err(span, "'const fn' is not supported; use plain 'fn'")

  defp parse_item_after_vis([{:kw, "const", span} | rest]), do: parse_const(rest, span)

  defp parse_item_after_vis([tok | _]) do
    err(tok_span(tok), "unexpected token #{describe_tok(tok)} at top level")
  end

  # -- fn ---------------------------------------------------------------------

  defp parse_fn(tokens, fn_span) do
    with {:ok, name, _name_span, rest} <- expect_ident(tokens, "function name"),
         :ok <- refuse_generics(rest, "function '#{name}'"),
         {:ok, rest} <- expect_sym(rest, "("),
         {:ok, params, rest} <- parse_params(rest, []),
         {:ok, ret_ty, rest} <- parse_fn_return(rest, name),
         :ok <- refuse_where(rest, "function '#{name}'"),
         {:ok, body, rest} <- parse_block(rest) do
      {:ok, {:fn, %{name: name, params: params, ret: ret_ty, body: body, span: fn_span}}, rest}
    end
  end

  defp parse_params([{:sym, ")", _} | rest], acc), do: {:ok, Enum.reverse(acc), rest}

  defp parse_params([{:sym, "#", span} | _], _acc),
    do: err(span, "attributes on parameters are not supported")

  defp parse_params([{:kw, "self", span} | _], _acc),
    do: err(span, "methods and 'self' parameters are not supported")

  defp parse_params([{:sym, "&", span}, {:kw, "self", _} | _], _acc),
    do: err(span, "methods and '&self' parameters are not supported")

  defp parse_params([{:sym, "&", span}, {:kw, "mut", _}, {:kw, "self", _} | _], _acc),
    do: err(span, "methods and '&mut self' parameters are not supported")

  defp parse_params([{:kw, "mut", span}, {:kw, "self", _} | _], _acc),
    do: err(span, "methods and 'mut self' parameters are not supported")

  defp parse_params([{:kw, "mut", span} | _], _acc),
    do: err(span, "mutable parameter 'mut' is not supported")

  defp parse_params([{:kw, "ref", span} | _], _acc),
    do: err(span, "references and borrows ('ref') are not supported")

  defp parse_params(tokens, acc) do
    with {:ok, pname, pspan, rest} <- parse_param_name(tokens),
         {:ok, rest} <- expect_sym(rest, ":"),
         {:ok, pty, rest} <- parse_type(rest) do
      param = %{name: pname, type: pty, span: pspan}

      case rest do
        [{:sym, ",", _} | rest2] -> parse_params(rest2, [param | acc])
        [{:sym, ")", _} | rest2] -> {:ok, Enum.reverse([param | acc]), rest2}
        [tok | _] -> err(tok_span(tok), "expected ',' or ')' in parameter list")
      end
    end
  end

  defp parse_param_name([{:ident, name, span} | rest]), do: {:ok, name, span, rest}
  defp parse_param_name([{:underscore, "_", span} | rest]), do: {:ok, "_", span, rest}

  defp parse_param_name([tok | _]) do
    err(
      tok_span(tok),
      "expected parameter name (pattern parameters are not supported), got #{describe_tok(tok)}"
    )
  end

  defp parse_fn_return([{:sym, "->", _} | rest], _name), do: parse_type(rest)

  defp parse_fn_return([{:sym, "{", span} | _], name) do
    err(span, "function '#{name}' must declare an explicit return type '-> Type'")
  end

  defp parse_fn_return([tok | _], name) do
    err(
      tok_span(tok),
      "expected '->' return type for function '#{name}', got #{describe_tok(tok)}"
    )
  end

  # -- struct -----------------------------------------------------------------

  defp parse_struct(tokens, span) do
    with {:ok, name, _nspan, rest} <- expect_ident(tokens, "struct name"),
         :ok <- refuse_generics(rest, "struct '#{name}'"),
         :ok <- refuse_where(rest, "struct '#{name}'") do
      case rest do
        [{:sym, ";", _} | rest2] ->
          {:ok, {:struct, %{name: name, kind: :unit, fields: [], span: span}}, rest2}

        [{:sym, "(", _} | rest2] ->
          with {:ok, fields, rest3} <- parse_tuple_fields(rest2, []),
               :ok <- refuse_where(rest3, "struct '#{name}'"),
               {:ok, rest4} <- expect_sym(rest3, ";") do
            {:ok, {:struct, %{name: name, kind: :tuple, fields: fields, span: span}}, rest4}
          end

        [{:sym, "{", _} | rest2] ->
          with {:ok, fields, rest3} <- parse_named_fields(rest2, []) do
            {:ok, {:struct, %{name: name, kind: :named, fields: fields, span: span}}, rest3}
          end

        [tok | _] ->
          err(
            tok_span(tok),
            "expected ';', '(', or '{' in struct '#{name}', got #{describe_tok(tok)}"
          )
      end
    end
  end

  defp parse_tuple_fields([{:sym, ")", _} | rest], acc), do: {:ok, Enum.reverse(acc), rest}

  defp parse_tuple_fields([{:sym, "#", span} | _], _acc),
    do: err(span, "attributes on struct fields are not supported")

  defp parse_tuple_fields([{:kw, "pub", span}, {:sym, "(", _} | _], _acc),
    do: err(span, "restricted visibility 'pub(...)' is not supported")

  defp parse_tuple_fields([{:kw, "pub", _} | rest], acc), do: parse_tuple_fields(rest, acc)

  defp parse_tuple_fields(tokens, acc) do
    with {:ok, ty, rest} <- parse_type(tokens) do
      case rest do
        [{:sym, ",", _} | rest2] -> parse_tuple_fields(rest2, [ty | acc])
        [{:sym, ")", _} | rest2] -> {:ok, Enum.reverse([ty | acc]), rest2}
        [tok | _] -> err(tok_span(tok), "expected ',' or ')' in tuple fields")
      end
    end
  end

  defp parse_named_fields([{:sym, "}", _} | rest], acc), do: {:ok, Enum.reverse(acc), rest}

  defp parse_named_fields([{:sym, "#", span} | _], _acc),
    do: err(span, "attributes on fields are not supported")

  defp parse_named_fields([{:kw, "pub", span}, {:sym, "(", _} | _], _acc),
    do: err(span, "restricted visibility 'pub(...)' is not supported")

  defp parse_named_fields([{:kw, "pub", _} | rest], acc), do: parse_named_fields(rest, acc)

  defp parse_named_fields(tokens, acc) do
    with {:ok, fname, fspan, rest} <- expect_ident(tokens, "field name"),
         {:ok, rest} <- expect_sym(rest, ":"),
         {:ok, fty, rest} <- parse_type(rest) do
      field = %{name: fname, type: fty, span: fspan}

      case rest do
        [{:sym, ",", _} | rest2] -> parse_named_fields(rest2, [field | acc])
        [{:sym, "}", _} | rest2] -> {:ok, Enum.reverse([field | acc]), rest2}
        [tok | _] -> err(tok_span(tok), "expected ',' or '}' in named fields")
      end
    end
  end

  # -- enum -------------------------------------------------------------------

  defp parse_enum(tokens, span) do
    with {:ok, name, _nspan, rest} <- expect_ident(tokens, "enum name"),
         :ok <- refuse_generics(rest, "enum '#{name}'"),
         :ok <- refuse_where(rest, "enum '#{name}'"),
         {:ok, rest} <- expect_sym(rest, "{"),
         {:ok, variants, rest} <- parse_variants(rest, []) do
      if variants == [] do
        err(span, "empty enums with no variants are not supported")
      else
        {:ok, {:enum, %{name: name, variants: variants, span: span}}, rest}
      end
    end
  end

  defp parse_variants([{:sym, "}", _} | rest], acc), do: {:ok, Enum.reverse(acc), rest}

  defp parse_variants([{:sym, "#", span} | _], _acc),
    do: err(span, "attributes on enum variants are not supported")

  defp parse_variants(tokens, acc) do
    with {:ok, vname, vspan, rest} <- expect_ident(tokens, "enum variant name"),
         {:ok, variant, rest} <- parse_variant_body(vname, vspan, rest) do
      case rest do
        [{:sym, "=", eq_span} | _] ->
          err(eq_span, "enum discriminants are not supported")

        [{:sym, ",", _} | rest2] ->
          parse_variants(rest2, [variant | acc])

        [{:sym, "}", _} | rest2] ->
          {:ok, Enum.reverse([variant | acc]), rest2}

        [tok | _] ->
          err(tok_span(tok), "expected ',' or '}' after enum variant '#{vname}'")
      end
    end
  end

  defp parse_variant_body(vname, vspan, [{:sym, "(", _} | rest]) do
    with {:ok, fields, rest2} <- parse_tuple_fields(rest, []) do
      {:ok, %{name: vname, kind: :tuple, fields: fields, span: vspan}, rest2}
    end
  end

  defp parse_variant_body(vname, vspan, [{:sym, "{", _} | rest]) do
    with {:ok, fields, rest2} <- parse_named_fields(rest, []) do
      {:ok, %{name: vname, kind: :named, fields: fields, span: vspan}, rest2}
    end
  end

  defp parse_variant_body(vname, vspan, rest) do
    {:ok, %{name: vname, kind: :unit, fields: [], span: vspan}, rest}
  end

  # -- const ------------------------------------------------------------------

  defp parse_const(tokens, span) do
    with {:ok, name, _nspan, rest} <- expect_ident(tokens, "const name"),
         {:ok, rest} <- expect_sym(rest, ":"),
         {:ok, ty, rest} <- parse_type(rest),
         {:ok, rest} <- expect_sym(rest, "="),
         {:ok, value, rest} <- parse_expr(rest, true),
         {:ok, rest} <- expect_sym(rest, ";") do
      {:ok, {:const, %{name: name, type: ty, value: value, span: span}}, rest}
    end
  end

  # -- types ------------------------------------------------------------------

  defp parse_type([{:sym, "&", span} | _]),
    do: err(span, "references and borrows ('&') are not supported")

  defp parse_type([{:sym, "*", span} | _]),
    do: err(span, "raw pointers are not supported")

  defp parse_type([{:sym, "[", span} | _]),
    do: err(span, "arrays and slices are not supported")

  defp parse_type([{:kw, "impl", span} | _]),
    do: err(span, "'impl Trait' types are not supported")

  defp parse_type([{:kw, "dyn", span} | _]),
    do: err(span, "trait objects ('dyn') are not supported")

  defp parse_type([{:kw, "fn", span} | _]),
    do: err(span, "function pointer types are not supported")

  defp parse_type([{:sym, "!", span} | _]),
    do: err(span, "never type '!' is not supported")

  defp parse_type([{:underscore, "_", span} | _]),
    do: err(span, "inferred type '_' is not supported")

  defp parse_type([{:kw, "Self", span} | _]),
    do: err(span, "'Self' type is not supported; name the type explicitly")

  defp parse_type([{:sym, "(", span}, {:sym, ")", _} | rest]) do
    {:ok, {:unit, span}, rest}
  end

  defp parse_type([{:sym, "(", span} | rest]) do
    with {:ok, first, rest2} <- parse_type(rest) do
      case rest2 do
        [{:sym, ")", _} | rest3] ->
          {:ok, first, rest3}

        [{:sym, ",", _}, {:sym, ")", _} | _] ->
          err(span, "single-element tuples are not supported")

        [{:sym, ",", _} | rest3] ->
          parse_tuple_type(rest3, [first], span)

        [tok | _] ->
          err(tok_span(tok), "expected ',' or ')' in tuple type")
      end
    end
  end

  defp parse_type([{:ident, name, span} | rest]) do
    cond do
      match?([{:sym, "::", _} | _], rest) ->
        err(span, "module paths in types ('#{name}::...') are not supported")

      match?([{:sym, "<", _} | _], rest) ->
        parse_generic_type(name, span, rest)

      name == "bool" ->
        {:ok, {:bool, span}, rest}

      name == "u8" ->
        {:ok, {:u8, span}, rest}

      name == "u32" ->
        {:ok, {:u32, span}, rest}

      name == "u64" ->
        {:ok, {:u64, span}, rest}

      name == "i64" ->
        {:ok, {:i64, span}, rest}

      MapSet.member?(@unsupported_ints, name) ->
        err(span, "integer type '#{name}' is not supported (supported: u8, u32, u64, i64)")

      MapSet.member?(@float_types, name) ->
        err(span, "floating-point type '#{name}' is not supported")

      name in ["str", "String"] ->
        err(span, "string type '#{name}' is not supported")

      name == "char" ->
        err(span, "char type 'char' is not supported")

      true ->
        {:ok, {:named, name, span}, rest}
    end
  end

  defp parse_type([tok | _]) do
    err(tok_span(tok), "expected type, got #{describe_tok(tok)}")
  end

  defp parse_tuple_type([{:sym, ")", _} | rest], acc, span) do
    {:ok, {:tuple, Enum.reverse(acc), span}, rest}
  end

  defp parse_tuple_type(tokens, acc, span) do
    with {:ok, ty, rest} <- parse_type(tokens) do
      case rest do
        [{:sym, ",", _} | rest2] -> parse_tuple_type(rest2, [ty | acc], span)
        [{:sym, ")", _} | rest2] -> {:ok, {:tuple, Enum.reverse([ty | acc]), span}, rest2}
        [tok | _] -> err(tok_span(tok), "expected ',' or ')' in tuple type")
      end
    end
  end

  defp parse_generic_type(name, span, [{:sym, "<", lt_span} | rest])
       when name in ["Box", "Option"] do
    case rest do
      [{:lifetime, lt, lspan} | _] ->
        err(lspan, "lifetimes ('#{lt}') are not supported")

      _ ->
        with {:ok, inner, rest2} <- parse_type(rest),
             {:ok, rest3} <- close_type_angle(rest2, name, lt_span) do
          tag = if name == "Box", do: :box, else: :option
          {:ok, {tag, inner, span}, rest3}
        end
    end
  end

  defp parse_generic_type(name, span, [{:sym, "<", _} | _]) do
    err(span, "generic type arguments on '#{name}' are not supported")
  end

  # Handle nested `Option<Box<T>>` where `>>` lexed as a single shift token.
  defp close_type_angle([{:sym, ">", _} | rest], _name, _span), do: {:ok, rest}

  defp close_type_angle([{:sym, ">>", {l, c}} | rest], _name, _span) do
    {:ok, [{:sym, ">", {l, c + 1}} | rest]}
  end

  defp close_type_angle([{:sym, ",", span} | _], name, _lt_span) do
    err(
      span,
      "generic type arguments on '#{name}' are not supported (expected one type argument)"
    )
  end

  defp close_type_angle([tok | _], name, _lt_span) do
    err(tok_span(tok), "expected '>' to close '#{name}<...>', got #{describe_tok(tok)}")
  end

  # -- blocks and statements --------------------------------------------------

  defp parse_block([{:sym, "{", span} | rest]) do
    parse_block_items(rest, [], span)
  end

  defp parse_block([tok | _]) do
    err(tok_span(tok), "expected '{' to start block, got #{describe_tok(tok)}")
  end

  defp parse_block_items([{:sym, "}", _} | rest], stmts, span) do
    {:ok, {:block, Enum.reverse(stmts), nil, span}, rest}
  end

  defp parse_block_items([{:sym, ";", _} | rest], stmts, span) do
    parse_block_items(rest, stmts, span)
  end

  defp parse_block_items([{:kw, "let", lspan} | rest], stmts, span) do
    with {:ok, stmt, rest2} <- parse_let_stmt(rest, lspan) do
      parse_block_items(rest2, [stmt | stmts], span)
    end
  end

  defp parse_block_items([{:kw, kw, kspan} | _], _stmts, _span)
       when kw in [
              "fn",
              "struct",
              "enum",
              "const",
              "impl",
              "trait",
              "mod",
              "use",
              "type",
              "static"
            ] do
    err(kspan, "nested '#{kw}' items inside blocks are not supported")
  end

  defp parse_block_items(tokens, stmts, span) do
    with {:ok, expr, rest} <- parse_expr(tokens, true) do
      case rest do
        [{:sym, "}", _} | rest2] ->
          {:ok, {:block, Enum.reverse(stmts), expr, span}, rest2}

        [{:sym, ";", _} | rest2] ->
          parse_block_items(rest2, [{:expr_stmt, expr, expr_span(expr)} | stmts], span)

        _ ->
          if block_like_expr?(expr) do
            parse_block_items(rest, [{:expr_stmt, expr, expr_span(expr)} | stmts], span)
          else
            [tok | _] = rest
            err(tok_span(tok), "expected ';' or '}' after expression, got #{describe_tok(tok)}")
          end
      end
    end
  end

  defp parse_let_stmt([{:kw, "mut", span} | _], _lspan) do
    err(span, "mutable binding 'let mut' is not supported")
  end

  defp parse_let_stmt(tokens, lspan) do
    with {:ok, pat, rest} <- parse_pattern(tokens),
         {:ok, ty, rest2} <- parse_optional_type_ann(rest),
         {:ok, rest3} <- expect_sym(rest2, "="),
         {:ok, expr, rest4} <- parse_expr(rest3, true) do
      case rest4 do
        [{:kw, "else", espan} | _] ->
          err(espan, "'let ... else' is not supported")

        [{:sym, ";", _} | rest5] ->
          {:ok, {:let, pat, ty, expr, lspan}, rest5}

        [tok | _] ->
          err(tok_span(tok), "expected ';' after let binding, got #{describe_tok(tok)}")
      end
    end
  end

  defp parse_optional_type_ann([{:sym, ":", _} | rest]) do
    with {:ok, ty, rest2} <- parse_type(rest), do: {:ok, ty, rest2}
  end

  defp parse_optional_type_ann(tokens), do: {:ok, nil, tokens}

  # -- expressions (Pratt parser) ---------------------------------------------

  defp parse_expr(tokens, allow_struct), do: parse_bp(tokens, 0, allow_struct)

  defp parse_bp(tokens, min_bp, allow_struct) do
    with {:ok, lhs, rest} <- parse_prefix(tokens, allow_struct) do
      parse_infix(lhs, rest, min_bp, allow_struct)
    end
  end

  defp parse_infix(lhs, tokens, min_bp, allow_struct) do
    case infix_op(tokens) do
      {:refuse, span, msg} ->
        err(span, msg)

      {:bin, op, lbp, rbp, op_span, rest} when lbp >= min_bp ->
        with {:ok, rhs, rest2} <- parse_bp(rest, rbp, allow_struct) do
          parse_infix({:bin, op, lhs, rhs, op_span}, rest2, min_bp, allow_struct)
        end

      _ ->
        {:ok, lhs, tokens}
    end
  end

  defp infix_op([{:sym, op, span} | rest]) do
    cond do
      MapSet.member?(@assign_ops, op) ->
        {:refuse, span, "assignment '#{op}' is not supported"}

      op in ["..", "..="] ->
        {:refuse, span, "range expression '#{op}' is not supported"}

      op == "||" ->
        {:bin, :or, 2, 3, span, rest}

      op == "&&" ->
        {:bin, :and, 4, 5, span, rest}

      op in ["==", "!=", "<", "<=", ">", ">="] ->
        {:bin, cmp_op(op), 6, 7, span, rest}

      op == "|" ->
        {:bin, :bitor, 8, 9, span, rest}

      op == "^" ->
        {:bin, :bitxor, 10, 11, span, rest}

      op == "&" ->
        {:bin, :bitand, 12, 13, span, rest}

      op in ["<<", ">>"] ->
        {:refuse, span,
         "shift operator '#{op}' is not supported (panics on shift >= bit width in debug builds and masks in release)"}

      op == "+" ->
        {:refuse, span,
         "bare '+' is not supported (overflow panics in debug builds and wraps in release); use wrapping_add or checked_add"}

      op == "-" ->
        {:refuse, span,
         "bare '-' is not supported (overflow panics in debug builds and wraps in release); use wrapping_sub or checked_sub"}

      op == "*" ->
        {:refuse, span,
         "bare '*' is not supported (overflow panics in debug builds and wraps in release); use wrapping_mul or checked_mul"}

      op == "/" ->
        {:refuse, span,
         "bare '/' is not supported (panics on division by zero or i64::MIN / -1); use checked_div"}

      op == "%" ->
        {:refuse, span,
         "bare '%' is not supported (panics on division by zero or i64::MIN % -1); use checked_rem"}

      true ->
        :none
    end
  end

  defp infix_op([{:kw, "as", span} | _]) do
    {:refuse, span, "cast 'as' is not supported"}
  end

  defp infix_op(_), do: :none

  defp cmp_op("=="), do: :eq
  defp cmp_op("!="), do: :ne
  defp cmp_op("<"), do: :lt
  defp cmp_op("<="), do: :le
  defp cmp_op(">"), do: :gt
  defp cmp_op(">="), do: :ge

  # -- prefix & postfix expressions -------------------------------------------

  defp parse_prefix([{:sym, "!", span} | rest], allow_struct) do
    with {:ok, inner, rest2} <- parse_bp(rest, 20, allow_struct) do
      {:ok, {:not, inner, span}, rest2}
    end
  end

  defp parse_prefix([{:sym, "-", span}, {:int_lit, n, suf, _lspan} | rest], allow_struct) do
    case rest do
      # Method call binds tighter than unary `-` in Rust (`-1i64.wrapping_neg()`).
      [{:sym, ".", _} | _] ->
        err(
          span,
          "bare unary '-' on a method call is not supported; parenthesize the negative literal or use wrapping_neg()"
        )

      _ ->
        parse_postfix({:neg_lit, n, suf, span}, rest, allow_struct)
    end
  end

  defp parse_prefix([{:sym, "-", _span}, {:float_lit, _, fspan} | _], _allow_struct) do
    err(fspan, "floating-point literals are not supported")
  end

  defp parse_prefix([{:sym, "-", span} | _], _allow_struct) do
    err(
      span,
      "bare unary '-' is not supported (overflow panics on i64::MIN in debug builds); use wrapping_neg()"
    )
  end

  defp parse_prefix([{:sym, "*", span} | rest], allow_struct) do
    with {:ok, inner, rest2} <- parse_bp(rest, 20, allow_struct) do
      {:ok, {:deref, inner, span}, rest2}
    end
  end

  defp parse_prefix([{:sym, "&", span} | _], _allow_struct) do
    err(span, "references and borrows ('&') are not supported")
  end

  defp parse_prefix(tokens, allow_struct) do
    with {:ok, atom, rest} <- parse_primary(tokens, allow_struct) do
      parse_postfix(atom, rest, allow_struct)
    end
  end

  defp parse_postfix(_expr, [{:sym, ".", dot_span}, {:kw, "await", _} | _], _allow_struct) do
    err(dot_span, "'await' is not supported")
  end

  defp parse_postfix(
         expr,
         [{:sym, ".", dot_span}, {:ident, name, _}, {:sym, "(", _} | rest],
         allow_struct
       ) do
    with {:ok, args, rest2} <- parse_arg_list(rest, []) do
      parse_postfix({:method_call, expr, name, args, dot_span}, rest2, allow_struct)
    end
  end

  defp parse_postfix(expr, [{:sym, ".", _}, {:ident, name, fspan} | rest], allow_struct) do
    case rest do
      [{:sym, "::", tspan}, {:sym, "<", _} | _] ->
        err(tspan, "turbofish generics ('::<...>') are not supported")

      _ ->
        parse_postfix({:field, expr, name, fspan}, rest, allow_struct)
    end
  end

  defp parse_postfix(expr, [{:sym, ".", _}, {:int_lit, idx, nil, ispan} | rest], allow_struct) do
    parse_postfix({:tuple_index, expr, idx, ispan}, rest, allow_struct)
  end

  # Handle chained tuple indexing like `t.0.1` where `0.1` lexed as a float token.
  defp parse_postfix(expr, [{:sym, ".", _}, {:float_lit, raw, ispan} | rest], allow_struct) do
    case Regex.run(~r/\A([0-9]+)\.([0-9]+)\z/, raw) do
      [_, a, b] ->
        expr1 = {:tuple_index, expr, String.to_integer(a), ispan}
        expr2 = {:tuple_index, expr1, String.to_integer(b), ispan}
        parse_postfix(expr2, rest, allow_struct)

      _ ->
        err(ispan, "expected field name or tuple index after '.'")
    end
  end

  defp parse_postfix(expr, [{:sym, "(", cspan} | rest], allow_struct) do
    with {:ok, args, rest2} <- parse_arg_list(rest, []) do
      case expr do
        {:var, name, vspan} ->
          parse_postfix({:call, name, args, vspan}, rest2, allow_struct)

        {:path, left, right, pspan} ->
          parse_postfix({:path_call, left, right, args, pspan}, rest2, allow_struct)

        _ ->
          err(cspan, "indirect function calls are not supported")
      end
    end
  end

  defp parse_postfix(_expr, [{:sym, "[", span} | _], _allow_struct) do
    err(span, "indexing ('[...]') is not supported")
  end

  defp parse_postfix(_expr, [{:sym, "?", span} | _], _allow_struct) do
    err(span, "try operator '?' is not supported")
  end

  defp parse_postfix(expr, rest, _allow_struct), do: {:ok, expr, rest}

  # -- primary expressions ----------------------------------------------------

  defp parse_primary([{:kw, "true", span} | rest], _allow_struct),
    do: {:ok, {:bool_lit, true, span}, rest}

  defp parse_primary([{:kw, "false", span} | rest], _allow_struct),
    do: {:ok, {:bool_lit, false, span}, rest}

  defp parse_primary([{:int_lit, val, suf, span} | rest], _allow_struct),
    do: {:ok, {:int_lit, val, suf, span}, rest}

  defp parse_primary([{:float_lit, _, span} | _], _allow_struct),
    do: err(span, "floating-point literals are not supported")

  defp parse_primary([{:str_lit, _, span} | _], _allow_struct),
    do: err(span, "string literals are not supported")

  defp parse_primary([{:byte_str_lit, _, span} | _], _allow_struct),
    do: err(span, "byte string literals are not supported")

  defp parse_primary([{:char_lit, _, span} | _], _allow_struct),
    do: err(span, "char literals are not supported")

  defp parse_primary([{:byte_lit, _, span} | _], _allow_struct),
    do: err(span, "byte literals are not supported")

  defp parse_primary([{:sym, "[", span} | _], _allow_struct),
    do: err(span, "array and slice literals are not supported")

  defp parse_primary([{:kw, "unsafe", span} | _], _allow_struct),
    do: err(span, "'unsafe' is not supported")

  defp parse_primary([{:kw, "async", span} | _], _allow_struct),
    do: err(span, "'async' is not supported")

  defp parse_primary([{:kw, kw, span} | _], _allow_struct) when kw in ["loop", "while", "for"],
    do: err(span, "loops ('#{kw}') are not supported")

  defp parse_primary([{:kw, kw, span} | _], _allow_struct) when kw in ["break", "continue"],
    do: err(span, "loop control ('#{kw}') is not supported")

  defp parse_primary([{:kw, "move", span} | _], _allow_struct),
    do: err(span, "closures ('move |...|') are not supported")

  defp parse_primary([{:sym, sym, span} | _], _allow_struct) when sym in ["|", "||"],
    do: err(span, "closures are not supported")

  defp parse_primary([{:lifetime, lt, span} | _], _allow_struct),
    do: err(span, "lifetimes and loop labels ('#{lt}') are not supported")

  defp parse_primary([{:kw, kw, span} | _], _allow_struct) when kw in ["self", "Self"],
    do: err(span, "'#{kw}' is not supported")

  defp parse_primary([{:kw, kw, span} | _], _allow_struct) when kw in ["crate", "super"],
    do: err(span, "module paths ('#{kw}::...') are not supported")

  defp parse_primary([{:kw, "return", span} | rest], allow_struct) do
    case rest do
      [{:sym, sym, _} | _] when sym in [";", "}", ","] ->
        {:ok, {:return, nil, span}, rest}

      _ ->
        with {:ok, expr, rest2} <- parse_expr(rest, allow_struct) do
          {:ok, {:return, expr, span}, rest2}
        end
    end
  end

  defp parse_primary([{:kw, "if", span} | rest], _allow_struct) do
    parse_if(rest, span)
  end

  defp parse_primary([{:kw, "match", span} | rest], _allow_struct) do
    parse_match(rest, span)
  end

  defp parse_primary([{:sym, "{", _} | _] = tokens, _allow_struct) do
    parse_block(tokens)
  end

  defp parse_primary([{:sym, "(", span}, {:sym, ")", _} | rest], _allow_struct) do
    {:ok, {:unit_lit, span}, rest}
  end

  defp parse_primary([{:sym, "(", span} | rest], _allow_struct) do
    with {:ok, first, rest2} <- parse_expr(rest, true) do
      case rest2 do
        [{:sym, ")", _} | rest3] ->
          {:ok, {:paren, first, span}, rest3}

        [{:sym, ",", _}, {:sym, ")", _} | _] ->
          err(span, "single-element tuples are not supported")

        [{:sym, ",", _} | rest3] ->
          parse_tuple_expr(rest3, [first], span)

        [tok | _] ->
          err(tok_span(tok), "expected ',' or ')' in parenthesized or tuple expression")
      end
    end
  end

  defp parse_primary([{:ident, name, span} | rest], allow_struct) do
    case rest do
      [{:sym, "!", _} | _] ->
        err(span, "macro invocation '#{name}!' is not supported")

      [{:sym, "::", _}, {:sym, "<", tspan} | _] ->
        err(tspan, "turbofish generics ('::<...>') are not supported")

      [{:sym, "::", _}, {:ident, seg2, _} | rest2] ->
        case rest2 do
          [{:sym, "::", pspan} | _] ->
            err(pspan, "multi-segment paths ('#{name}::#{seg2}::...') are not supported")

          [{:sym, "!", _} | _] ->
            err(span, "macro invocation '#{name}::#{seg2}!' is not supported")

          [{:sym, "{", _} | rest3] when allow_struct ->
            with {:ok, fields, base, rest4} <- parse_struct_lit_fields(rest3, []) do
              if base != nil do
                err(span, "struct update syntax ('..base') is not supported on enum variants")
              else
                {:ok, {:variant_struct_lit, name, seg2, fields, span}, rest4}
              end
            end

          _ ->
            {:ok, {:path, name, seg2, span}, rest2}
        end

      [{:sym, "{", _} | rest2] when allow_struct ->
        with {:ok, fields, base, rest3} <- parse_struct_lit_fields(rest2, []) do
          {:ok, {:struct_lit, name, fields, base, span}, rest3}
        end

      _ ->
        {:ok, {:var, name, span}, rest}
    end
  end

  defp parse_primary([tok | _], _allow_struct) do
    err(tok_span(tok), "unexpected token #{describe_tok(tok)} in expression")
  end

  defp parse_tuple_expr([{:sym, ")", _} | rest], acc, span) do
    {:ok, {:tuple_lit, Enum.reverse(acc), span}, rest}
  end

  defp parse_tuple_expr(tokens, acc, span) do
    with {:ok, expr, rest} <- parse_expr(tokens, true) do
      case rest do
        [{:sym, ",", _} | rest2] -> parse_tuple_expr(rest2, [expr | acc], span)
        [{:sym, ")", _} | rest2] -> {:ok, {:tuple_lit, Enum.reverse([expr | acc]), span}, rest2}
        [tok | _] -> err(tok_span(tok), "expected ',' or ')' in tuple expression")
      end
    end
  end

  defp parse_arg_list([{:sym, ")", _} | rest], acc), do: {:ok, Enum.reverse(acc), rest}

  defp parse_arg_list(tokens, acc) do
    with {:ok, expr, rest} <- parse_expr(tokens, true) do
      case rest do
        [{:sym, ",", _} | rest2] -> parse_arg_list(rest2, [expr | acc])
        [{:sym, ")", _} | rest2] -> {:ok, Enum.reverse([expr | acc]), rest2}
        [tok | _] -> err(tok_span(tok), "expected ',' or ')' in argument list")
      end
    end
  end

  defp parse_struct_lit_fields([{:sym, "}", _} | rest], acc) do
    {:ok, Enum.reverse(acc), nil, rest}
  end

  defp parse_struct_lit_fields([{:sym, "..", _} | rest], acc) do
    with {:ok, base, rest2} <- parse_expr(rest, true),
         rest3 <- drop_optional_comma(rest2),
         {:ok, rest4} <- expect_sym(rest3, "}") do
      {:ok, Enum.reverse(acc), base, rest4}
    end
  end

  defp parse_struct_lit_fields([{:ident, fname, fspan}, {:sym, ":", _} | rest], acc) do
    with {:ok, val, rest2} <- parse_expr(rest, true) do
      field = {fname, val, fspan}

      case rest2 do
        [{:sym, ",", _} | rest3] -> parse_struct_lit_fields(rest3, [field | acc])
        [{:sym, "}", _} | rest3] -> {:ok, Enum.reverse([field | acc]), nil, rest3}
        [tok | _] -> err(tok_span(tok), "expected ',' or '}' in struct literal")
      end
    end
  end

  # Rust field shorthand `Point { x, y }` == `Point { x: x, y: y }`.
  defp parse_struct_lit_fields([{:ident, fname, fspan} | rest], acc) do
    field = {fname, {:var, fname, fspan}, fspan}

    case rest do
      [{:sym, ",", _} | rest2] -> parse_struct_lit_fields(rest2, [field | acc])
      [{:sym, "}", _} | rest2] -> {:ok, Enum.reverse([field | acc]), nil, rest2}
      [tok | _] -> err(tok_span(tok), "expected ':', ',', or '}' in struct literal")
    end
  end

  defp parse_struct_lit_fields([tok | _], _acc) do
    err(tok_span(tok), "expected field name or '}' in struct literal, got #{describe_tok(tok)}")
  end

  defp drop_optional_comma([{:sym, ",", _} | rest]), do: rest
  defp drop_optional_comma(rest), do: rest

  # -- if / match -------------------------------------------------------------

  defp parse_if([{:kw, "let", span} | _], _if_span) do
    err(span, "'if let' is not supported; use 'match'")
  end

  defp parse_if(tokens, if_span) do
    with {:ok, cond_expr, rest} <- parse_expr(tokens, false),
         {:ok, then_block, rest2} <- parse_block(rest) do
      case rest2 do
        [{:kw, "else", _}, {:kw, "if", elif_span} | rest3] ->
          with {:ok, elif_expr, rest4} <- parse_if(rest3, elif_span) do
            {:ok, {:if, cond_expr, then_block, elif_expr, if_span}, rest4}
          end

        [{:kw, "else", _} | rest3] ->
          with {:ok, else_block, rest4} <- parse_block(rest3) do
            {:ok, {:if, cond_expr, then_block, else_block, if_span}, rest4}
          end

        _ ->
          {:ok, {:if, cond_expr, then_block, nil, if_span}, rest2}
      end
    end
  end

  defp parse_match(tokens, mspan) do
    with {:ok, scrut, rest} <- parse_expr(tokens, false),
         {:ok, rest2} <- expect_sym(rest, "{"),
         {:ok, arms, rest3} <- parse_match_arms(rest2, []) do
      if arms == [] do
        err(mspan, "empty 'match' expression is not supported")
      else
        {:ok, {:match, scrut, arms, mspan}, rest3}
      end
    end
  end

  defp parse_match_arms([{:sym, "}", _} | rest], acc), do: {:ok, Enum.reverse(acc), rest}

  defp parse_match_arms(tokens, acc) do
    with {:ok, pat, rest} <- parse_pattern(tokens) do
      case rest do
        [{:kw, "if", gspan} | _] ->
          err(gspan, "match guards ('if ...') are not supported")

        [{:sym, "=>", aspan} | rest2] ->
          with {:ok, body, rest3} <- parse_expr(rest2, true) do
            arm = %{pat: pat, body: body, span: aspan}

            case rest3 do
              [{:sym, ",", _} | rest4] ->
                parse_match_arms(rest4, [arm | acc])

              [{:sym, "}", _} | rest4] ->
                {:ok, Enum.reverse([arm | acc]), rest4}

              _ ->
                if block_like_expr?(body) do
                  parse_match_arms(rest3, [arm | acc])
                else
                  [tok | _] = rest3

                  err(
                    tok_span(tok),
                    "expected ',' or '}' after match arm, got #{describe_tok(tok)}"
                  )
                end
            end
          end

        [tok | _] ->
          err(tok_span(tok), "expected '=>' in match arm, got #{describe_tok(tok)}")
      end
    end
  end

  # -- patterns ---------------------------------------------------------------

  defp parse_pattern([{:sym, "|", _} | rest]), do: parse_pattern(rest)

  defp parse_pattern(tokens) do
    with {:ok, first, rest} <- parse_single_pattern(tokens) do
      parse_or_pattern(rest, [first], pat_span(first))
    end
  end

  defp parse_or_pattern([{:sym, "|", _} | rest], acc, span) do
    with {:ok, next, rest2} <- parse_single_pattern(rest) do
      parse_or_pattern(rest2, [next | acc], span)
    end
  end

  defp parse_or_pattern(rest, [single], _span), do: {:ok, single, rest}
  defp parse_or_pattern(rest, acc, span), do: {:ok, {:or_pat, Enum.reverse(acc), span}, rest}

  defp parse_single_pattern([{:underscore, "_", span} | rest]), do: {:ok, {:wild, span}, rest}

  defp parse_single_pattern([{:kw, "mut", span} | _]),
    do: err(span, "mutable pattern binding 'mut' is not supported")

  defp parse_single_pattern([{:kw, "ref", span} | _]),
    do: err(span, "reference pattern binding 'ref' is not supported")

  defp parse_single_pattern([{:sym, "&", span} | _]),
    do: err(span, "reference patterns ('&') are not supported")

  defp parse_single_pattern([{:sym, sym, span} | _]) when sym in ["..", "..="],
    do: err(span, "range/rest pattern '#{sym}' is not supported")

  defp parse_single_pattern([{:sym, "[", span} | _]),
    do: err(span, "slice patterns are not supported")

  defp parse_single_pattern([{:kw, "true", span} | rest]),
    do: {:ok, {:bool_pat, true, span}, rest}

  defp parse_single_pattern([{:kw, "false", span} | rest]),
    do: {:ok, {:bool_pat, false, span}, rest}

  defp parse_single_pattern([{:int_lit, n, suf, span} | rest]) do
    case rest do
      [{:sym, sym, rspan} | _] when sym in ["..", "..="] ->
        err(rspan, "range patterns ('#{sym}') are not supported")

      _ ->
        {:ok, {:int_pat, n, suf, span}, rest}
    end
  end

  defp parse_single_pattern([{:sym, "-", span}, {:int_lit, n, suf, _} | rest]) do
    case rest do
      [{:sym, sym, rspan} | _] when sym in ["..", "..="] ->
        err(rspan, "range patterns ('#{sym}') are not supported")

      _ ->
        {:ok, {:neg_int_pat, n, suf, span}, rest}
    end
  end

  defp parse_single_pattern([{:str_lit, _, span} | _]),
    do: err(span, "string literal patterns are not supported")

  defp parse_single_pattern([{:byte_str_lit, _, span} | _]),
    do: err(span, "byte string literal patterns are not supported")

  defp parse_single_pattern([{:char_lit, _, span} | _]),
    do: err(span, "char literal patterns are not supported")

  defp parse_single_pattern([{:byte_lit, _, span} | _]),
    do: err(span, "byte literal patterns are not supported")

  defp parse_single_pattern([{:float_lit, _, span} | _]),
    do: err(span, "floating-point patterns are not supported")

  defp parse_single_pattern([{:sym, "(", span}, {:sym, ")", _} | rest]),
    do: {:ok, {:unit_pat, span}, rest}

  defp parse_single_pattern([{:sym, "(", span} | rest]) do
    with {:ok, first, rest2} <- parse_pattern(rest) do
      case rest2 do
        [{:sym, ")", _} | rest3] ->
          {:ok, first, rest3}

        [{:sym, ",", _}, {:sym, ")", _} | _] ->
          err(span, "single-element tuple patterns are not supported")

        [{:sym, ",", _} | rest3] ->
          parse_tuple_pat(rest3, [first], span)

        [tok | _] ->
          err(tok_span(tok), "expected ',' or ')' in tuple pattern")
      end
    end
  end

  defp parse_single_pattern([{:ident, name, span} | rest]) do
    case rest do
      [{:sym, "@", aspan} | _] ->
        err(aspan, "'@' pattern bindings are not supported")

      [{:sym, "::", _}, {:ident, vname, _} | rest2] ->
        case rest2 do
          [{:sym, "::", pspan} | _] ->
            err(
              pspan,
              "multi-segment paths in patterns ('#{name}::#{vname}::...') are not supported"
            )

          [{:sym, "(", _} | rest3] ->
            with {:ok, pats, rest4} <- parse_pat_list(rest3, []) do
              {:ok, {:variant_tuple_pat, name, vname, pats, span}, rest4}
            end

          [{:sym, "{", _} | rest3] ->
            with {:ok, fields, has_rest, rest4} <- parse_struct_pat_fields(rest3, []) do
              {:ok, {:variant_struct_pat, name, vname, fields, has_rest, span}, rest4}
            end

          _ ->
            {:ok, {:variant_unit_pat, name, vname, span}, rest2}
        end

      [{:sym, "(", _} | rest2] ->
        with {:ok, pats, rest3} <- parse_pat_list(rest2, []) do
          {:ok, {:tuple_struct_pat, name, pats, span}, rest3}
        end

      [{:sym, "{", _} | rest2] ->
        with {:ok, fields, has_rest, rest3} <- parse_struct_pat_fields(rest2, []) do
          {:ok, {:struct_pat, name, fields, has_rest, span}, rest3}
        end

      _ ->
        {:ok, {:ident_pat, name, span}, rest}
    end
  end

  defp parse_single_pattern([tok | _]) do
    err(tok_span(tok), "unexpected token #{describe_tok(tok)} in pattern")
  end

  defp parse_tuple_pat([{:sym, ")", _} | rest], acc, span) do
    {:ok, {:tuple_pat, Enum.reverse(acc), span}, rest}
  end

  defp parse_tuple_pat(tokens, acc, span) do
    with {:ok, pat, rest} <- parse_pattern(tokens) do
      case rest do
        [{:sym, ",", _} | rest2] -> parse_tuple_pat(rest2, [pat | acc], span)
        [{:sym, ")", _} | rest2] -> {:ok, {:tuple_pat, Enum.reverse([pat | acc]), span}, rest2}
        [tok | _] -> err(tok_span(tok), "expected ',' or ')' in tuple pattern")
      end
    end
  end

  defp parse_pat_list([{:sym, ")", _} | rest], acc), do: {:ok, Enum.reverse(acc), rest}

  defp parse_pat_list([{:sym, "..", span} | _], _acc),
    do: err(span, "'..' in tuple patterns is not supported; bind or ignore each field with '_'")

  defp parse_pat_list(tokens, acc) do
    with {:ok, pat, rest} <- parse_pattern(tokens) do
      case rest do
        [{:sym, ",", _} | rest2] -> parse_pat_list(rest2, [pat | acc])
        [{:sym, ")", _} | rest2] -> {:ok, Enum.reverse([pat | acc]), rest2}
        [tok | _] -> err(tok_span(tok), "expected ',' or ')' in pattern list")
      end
    end
  end

  defp parse_struct_pat_fields([{:sym, "}", _} | rest], acc) do
    {:ok, Enum.reverse(acc), false, rest}
  end

  defp parse_struct_pat_fields([{:sym, "..", _} | rest], acc) do
    rest2 = drop_optional_comma(rest)

    with {:ok, rest3} <- expect_sym(rest2, "}") do
      {:ok, Enum.reverse(acc), true, rest3}
    end
  end

  defp parse_struct_pat_fields([{:kw, "mut", span} | _], _acc) do
    err(span, "mutable pattern binding 'mut' is not supported")
  end

  defp parse_struct_pat_fields([{:kw, "ref", span} | _], _acc) do
    err(span, "reference pattern binding 'ref' is not supported")
  end

  defp parse_struct_pat_fields([{:ident, fname, fspan}, {:sym, ":", _} | rest], acc) do
    with {:ok, pat, rest2} <- parse_pattern(rest) do
      field = {fname, pat, fspan}

      case rest2 do
        [{:sym, ",", _} | rest3] -> parse_struct_pat_fields(rest3, [field | acc])
        [{:sym, "}", _} | rest3] -> {:ok, Enum.reverse([field | acc]), false, rest3}
        [tok | _] -> err(tok_span(tok), "expected ',' or '}' in struct pattern")
      end
    end
  end

  defp parse_struct_pat_fields([{:ident, fname, fspan} | rest], acc) do
    case rest do
      [{:sym, "@", aspan} | _] ->
        err(aspan, "'@' pattern bindings are not supported")

      [{:sym, ",", _} | rest2] ->
        parse_struct_pat_fields(rest2, [{fname, {:ident_pat, fname, fspan}, fspan} | acc])

      [{:sym, "}", _} | rest2] ->
        {:ok, Enum.reverse([{fname, {:ident_pat, fname, fspan}, fspan} | acc]), false, rest2}

      [tok | _] ->
        err(tok_span(tok), "expected ':', ',', or '}' in struct pattern")
    end
  end

  defp parse_struct_pat_fields([tok | _], _acc) do
    err(
      tok_span(tok),
      "expected field pattern or '}' in struct pattern, got #{describe_tok(tok)}"
    )
  end

  # -- helpers ----------------------------------------------------------------

  defp refuse_generics([{:sym, "<", span}, {:lifetime, lt, _} | _], ctx) do
    err(span, "lifetimes ('#{lt}') on #{ctx} are not supported")
  end

  defp refuse_generics([{:sym, "<", span} | _], ctx) do
    err(span, "generics on #{ctx} are not supported")
  end

  defp refuse_generics(_, _), do: :ok

  defp refuse_where([{:kw, "where", span} | _], ctx) do
    err(span, "'where' clauses on #{ctx} are not supported")
  end

  defp refuse_where(_, _), do: :ok

  defp expect_ident([{:ident, name, span} | rest], _what), do: {:ok, name, span, rest}

  defp expect_ident([tok | _], what) do
    err(tok_span(tok), "expected #{what}, got #{describe_tok(tok)}")
  end

  defp expect_sym([{:sym, sym, _} | rest], sym), do: {:ok, rest}

  defp expect_sym([tok | _], sym) do
    err(tok_span(tok), "expected '#{sym}', got #{describe_tok(tok)}")
  end

  defp block_like_expr?({:block, _, _, _}), do: true
  defp block_like_expr?({:if, _, _, _, _}), do: true
  defp block_like_expr?({:match, _, _, _}), do: true
  defp block_like_expr?(_), do: false

  defp expr_span(tuple) when is_tuple(tuple), do: elem(tuple, tuple_size(tuple) - 1)
  defp pat_span(tuple) when is_tuple(tuple), do: elem(tuple, tuple_size(tuple) - 1)

  defp tok_span({_kind, _val, span}), do: span
  defp tok_span({_kind, _val, _suf, span}), do: span

  defp describe_tok({:eof, nil, _}), do: "end of file"
  defp describe_tok({:kw, kw, _}), do: "'#{kw}'"
  defp describe_tok({:ident, id, _}), do: "'#{id}'"
  defp describe_tok({:underscore, "_", _}), do: "'_'"
  defp describe_tok({:sym, s, _}), do: "'#{s}'"
  defp describe_tok({:int_lit, n, nil, _}), do: "'#{n}'"
  defp describe_tok({:int_lit, n, suf, _}), do: "'#{n}#{suf}'"
  defp describe_tok({:float_lit, raw, _}), do: "float literal '#{raw}'"
  defp describe_tok({:str_lit, _, _}), do: "string literal"
  defp describe_tok({:byte_str_lit, _, _}), do: "byte string literal"
  defp describe_tok({:char_lit, raw, _}), do: "char literal #{raw}"
  defp describe_tok({:byte_lit, raw, _}), do: "byte literal #{raw}"
  defp describe_tok({:lifetime, lt, _}), do: "lifetime '#{lt}'"

  defp err({line, col}, msg), do: {:error, "#{line}:#{col}: #{msg}"}
end
