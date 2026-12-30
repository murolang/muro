defmodule Muro.Lower.Rust544Reference do
  @moduledoc """
  Type-checker, pattern compiler, and Muro source emitter for the parsed Rust AST.

  Every supported Rust type lowers to a copyable Muro `Data` type (`WBool`,
  `U8`, `U32`, `U64`, `I64`, `Unit`, `Opt`, right-nested products, or user
  `data` declarations with `+` fields). Function parameters and local bindings
  use `+` (reuse), and direct matches on local variables do not wrap the
  scrutinee so Muro's structural recursion checker sees smaller subterms.
  """

  alias Muro.Lower.Rust.Names

  @u8_max 255
  @u32_max 4_294_967_295
  @u64_max 18_446_744_073_709_551_615
  @i64_max 9_223_372_036_854_775_807
  @i64_min_abs 9_223_372_036_854_775_808
  @u64_mod 18_446_744_073_709_551_616

  @int_types [:u8, :u32, :u64, :i64]
  @unsupported_int_suffixes MapSet.new(~w(i8 i16 i32 i128 isize u16 u128 usize))

  @wrapping_bin_methods %{
    "wrapping_add" => "addi",
    "wrapping_sub" => "subi",
    "wrapping_mul" => "muli"
  }

  @checked_bin_methods %{
    "checked_add" => "addc",
    "checked_sub" => "subc",
    "checked_mul" => "mulc",
    "checked_div" => "divi",
    "checked_rem" => "remi"
  }

  @spec lower([term()], keyword()) :: {:ok, String.t()} | {:error, String.t()}
  def lower(items, opts \\ []) when is_list(items) do
    with {:ok, ctx} <- build_context(items),
         {:ok, data_blocks} <- emit_data_decls(ctx),
         {:ok, const_blocks} <- emit_consts(ctx),
         {:ok, fn_blocks} <- emit_fns(ctx) do
      header = build_header(opts)
      sections = [header | data_blocks ++ const_blocks ++ fn_blocks]
      body = Enum.join(sections, "\n\n") <> "\n"
      {:ok, append_laws(body, Keyword.get(opts, :laws))}
    end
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

  # -- Pass 1: declarations, names, and types ---------------------------------

  defp build_context(items) do
    with {:ok, raw} <- collect_raw_items(items),
         {:ok, ctx0} <- assign_names(raw),
         {:ok, ctx1} <- resolve_type_decls(ctx0, raw),
         {:ok, ctx2} <- resolve_value_decls(ctx1, raw) do
      {:ok, ctx2}
    end
  end

  defp collect_raw_items(items) do
    init = %{type_order: [], types: %{}, const_order: [], consts: %{}, fn_order: [], fns: %{}}

    Enum.reduce_while(items, {:ok, init}, fn item, {:ok, acc} ->
      case item do
        {:struct, %{name: name, span: span} = decl} ->
          if Map.has_key?(acc.types, name) do
            {:halt, err(span, "duplicate type declaration '#{name}'")}
          else
            {:cont,
             {:ok,
              %{
                acc
                | type_order: acc.type_order ++ [name],
                  types: Map.put(acc.types, name, {:struct, decl})
              }}}
          end

        {:enum, %{name: name, span: span} = decl} ->
          if Map.has_key?(acc.types, name) do
            {:halt, err(span, "duplicate type declaration '#{name}'")}
          else
            {:cont,
             {:ok,
              %{
                acc
                | type_order: acc.type_order ++ [name],
                  types: Map.put(acc.types, name, {:enum, decl})
              }}}
          end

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
      end
    end)
  end

  defp assign_names(raw) do
    taken = MapSet.new()

    {type_names, taken} =
      Enum.reduce(raw.type_order, {%{}, taken}, fn name, {map, tk} ->
        {mname, tk} = Names.claim(Names.type_base(name), tk)
        {Map.put(map, name, mname), tk}
      end)

    {ctor_names, taken} =
      Enum.reduce(raw.type_order, {%{}, taken}, fn name, {map, tk} ->
        case Map.fetch!(raw.types, name) do
          {:struct, _decl} ->
            {cname, tk} = Names.claim(Names.struct_ctor_base(name), tk)
            {Map.put(map, {:struct, name}, cname), tk}

          {:enum, decl} ->
            Enum.reduce(decl.variants, {map, tk}, fn v, {m, t} ->
              {cname, t} = Names.claim(Names.enum_ctor_base(name, v.name), t)
              {Map.put(m, {:enum, name, v.name}, cname), t}
            end)
        end
      end)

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

    {:ok,
     %{
       type_order: raw.type_order,
       const_order: raw.const_order,
       fn_order: raw.fn_order,
       type_names: type_names,
       ctor_names: ctor_names,
       const_names: const_names,
       fn_names: fn_names,
       raw_types: raw.types,
       types: %{},
       consts: %{},
       fns: %{},
       top_names: taken
     }}
  end

  defp resolve_type_decls(ctx, raw) do
    Enum.reduce_while(raw.type_order, {:ok, ctx}, fn name, {:ok, acc} ->
      case Map.fetch!(raw.types, name) do
        {:struct, decl} ->
          case resolve_struct_decl(acc, decl) do
            {:ok, resolved} ->
              {:cont, {:ok, %{acc | types: Map.put(acc.types, name, resolved)}}}

            {:error, _} = e ->
              {:halt, e}
          end

        {:enum, decl} ->
          case resolve_enum_decl(acc, decl) do
            {:ok, resolved} ->
              {:cont, {:ok, %{acc | types: Map.put(acc.types, name, resolved)}}}

            {:error, _} = e ->
              {:halt, e}
          end
      end
    end)
  end

  defp resolve_struct_decl(ctx, %{name: name, kind: :unit, span: span}) do
    {:ok,
     %{
       tag: :struct,
       name: name,
       muro: Map.fetch!(ctx.type_names, name),
       ctor_muro: Map.fetch!(ctx.ctor_names, {:struct, name}),
       kind: :unit,
       fields: [],
       span: span
     }}
  end

  defp resolve_struct_decl(ctx, %{name: name, kind: :tuple, fields: field_asts, span: span}) do
    with {:ok, tys} <- resolve_type_list(ctx, field_asts) do
      fields =
        tys
        |> Enum.with_index()
        |> Enum.map(fn {ty, idx} -> %{name: "f#{idx}", index: idx, ty: ty} end)

      {:ok,
       %{
         tag: :struct,
         name: name,
         muro: Map.fetch!(ctx.type_names, name),
         ctor_muro: Map.fetch!(ctx.ctor_names, {:struct, name}),
         kind: :tuple,
         fields: fields,
         span: span
       }}
    end
  end

  defp resolve_struct_decl(ctx, %{name: name, kind: :named, fields: field_asts, span: span}) do
    with :ok <- check_unique_fields(field_asts, "struct '#{name}'"),
         {:ok, fields} <- resolve_named_fields(ctx, field_asts) do
      {:ok,
       %{
         tag: :struct,
         name: name,
         muro: Map.fetch!(ctx.type_names, name),
         ctor_muro: Map.fetch!(ctx.ctor_names, {:struct, name}),
         kind: :named,
         fields: fields,
         span: span
       }}
    end
  end

  defp resolve_enum_decl(ctx, %{name: name, variants: variant_asts, span: span}) do
    with :ok <- check_unique_variants(variant_asts, name),
         {:ok, variants} <- resolve_variants(ctx, name, variant_asts) do
      {:ok,
       %{
         tag: :enum,
         name: name,
         muro: Map.fetch!(ctx.type_names, name),
         variants: variants,
         variant_map: Map.new(variants, &{&1.name, &1}),
         span: span
       }}
    end
  end

  defp resolve_variants(ctx, ename, variant_asts) do
    Enum.reduce_while(variant_asts, {:ok, []}, fn v, {:ok, acc} ->
      ctor_muro = Map.fetch!(ctx.ctor_names, {:enum, ename, v.name})

      resolved =
        case v.kind do
          :unit ->
            {:ok, %{name: v.name, kind: :unit, ctor_muro: ctor_muro, fields: [], span: v.span}}

          :tuple ->
            with {:ok, tys} <- resolve_type_list(ctx, v.fields) do
              fields =
                tys
                |> Enum.with_index()
                |> Enum.map(fn {ty, idx} -> %{name: "f#{idx}", index: idx, ty: ty} end)

              {:ok,
               %{name: v.name, kind: :tuple, ctor_muro: ctor_muro, fields: fields, span: v.span}}
            end

          :named ->
            with :ok <- check_unique_fields(v.fields, "variant '#{ename}::#{v.name}'"),
                 {:ok, fields} <- resolve_named_fields(ctx, v.fields) do
              {:ok,
               %{name: v.name, kind: :named, ctor_muro: ctor_muro, fields: fields, span: v.span}}
            end
        end

      case resolved do
        {:ok, rv} -> {:cont, {:ok, [rv | acc]}}
        {:error, _} = e -> {:halt, e}
      end
    end)
    |> case do
      {:ok, list} -> {:ok, Enum.reverse(list)}
      err -> err
    end
  end

  defp resolve_named_fields(ctx, field_asts) do
    field_asts
    |> Enum.with_index()
    |> Enum.reduce_while({:ok, []}, fn {%{name: fname, type: fty}, idx}, {:ok, acc} ->
      case resolve_type(ctx, fty) do
        {:ok, ty} -> {:cont, {:ok, [%{name: fname, index: idx, ty: ty} | acc]}}
        {:error, _} = e -> {:halt, e}
      end
    end)
    |> case do
      {:ok, list} -> {:ok, Enum.reverse(list)}
      err -> err
    end
  end

  defp check_unique_fields(fields, owner) do
    Enum.reduce_while(fields, MapSet.new(), fn %{name: fname, span: span}, seen ->
      if MapSet.member?(seen, fname) do
        {:halt, err(span, "duplicate field '#{fname}' in #{owner}")}
      else
        {:cont, MapSet.put(seen, fname)}
      end
    end)
    |> case do
      {:error, _} = e -> e
      _ -> :ok
    end
  end

  defp check_unique_variants(variants, ename) do
    Enum.reduce_while(variants, MapSet.new(), fn %{name: vname, span: span}, seen ->
      if MapSet.member?(seen, vname) do
        {:halt, err(span, "duplicate variant '#{vname}' in enum '#{ename}'")}
      else
        {:cont, MapSet.put(seen, vname)}
      end
    end)
    |> case do
      {:error, _} = e -> e
      _ -> :ok
    end
  end

  defp resolve_value_decls(ctx, raw) do
    with {:ok, ctx} <- resolve_consts(ctx, raw),
         {:ok, ctx} <- resolve_fns(ctx, raw) do
      {:ok, ctx}
    end
  end

  defp resolve_consts(ctx, raw) do
    Enum.reduce_while(raw.const_order, {:ok, ctx}, fn name, {:ok, acc} ->
      decl = Map.fetch!(raw.consts, name)

      case resolve_type(acc, decl.type) do
        {:ok, ty} ->
          entry = %{
            name: name,
            muro: Map.fetch!(acc.const_names, name),
            ty: ty,
            value: decl.value,
            span: decl.span
          }

          {:cont, {:ok, %{acc | consts: Map.put(acc.consts, name, entry)}}}

        {:error, _} = e ->
          {:halt, e}
      end
    end)
  end

  defp resolve_fns(ctx, raw) do
    Enum.reduce_while(raw.fn_order, {:ok, ctx}, fn name, {:ok, acc} ->
      decl = Map.fetch!(raw.fns, name)

      with :ok <- check_unique_params(decl.params, name),
           {:ok, params} <- resolve_params(acc, decl.params),
           {:ok, ret_ty} <- resolve_type(acc, decl.ret) do
        entry = %{
          name: name,
          muro: Map.fetch!(acc.fn_names, name),
          params: params,
          ret: ret_ty,
          body: decl.body,
          span: decl.span
        }

        {:cont, {:ok, %{acc | fns: Map.put(acc.fns, name, entry)}}}
      else
        {:error, _} = e -> {:halt, e}
      end
    end)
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

  defp resolve_params(ctx, params) do
    Enum.reduce_while(params, {:ok, []}, fn %{name: pname, type: pty, span: pspan}, {:ok, acc} ->
      case resolve_type(ctx, pty) do
        {:ok, ty} -> {:cont, {:ok, [%{name: pname, ty: ty, span: pspan} | acc]}}
        {:error, _} = e -> {:halt, e}
      end
    end)
    |> case do
      {:ok, list} -> {:ok, Enum.reverse(list)}
      err -> err
    end
  end

  defp resolve_type_list(ctx, asts) do
    Enum.reduce_while(asts, {:ok, []}, fn ast, {:ok, acc} ->
      case resolve_type(ctx, ast) do
        {:ok, ty} -> {:cont, {:ok, [ty | acc]}}
        {:error, _} = e -> {:halt, e}
      end
    end)
    |> case do
      {:ok, list} -> {:ok, Enum.reverse(list)}
      err -> err
    end
  end

  defp resolve_type(_ctx, {:bool, _}), do: {:ok, :bool}
  defp resolve_type(_ctx, {:u8, _}), do: {:ok, :u8}
  defp resolve_type(_ctx, {:u32, _}), do: {:ok, :u32}
  defp resolve_type(_ctx, {:u64, _}), do: {:ok, :u64}
  defp resolve_type(_ctx, {:i64, _}), do: {:ok, :i64}
  defp resolve_type(_ctx, {:unit, _}), do: {:ok, :unit}

  defp resolve_type(ctx, {:tuple, elem_asts, _span}) do
    with {:ok, tys} <- resolve_type_list(ctx, elem_asts) do
      {:ok, {:tuple, tys}}
    end
  end

  defp resolve_type(ctx, {:box, inner_ast, _span}) do
    with {:ok, inner} <- resolve_type(ctx, inner_ast) do
      {:ok, {:box, inner}}
    end
  end

  defp resolve_type(ctx, {:option, inner_ast, span}) do
    if Map.has_key?(ctx.raw_types, "Option") do
      err(span, "'Option' is declared locally without generics")
    else
      with {:ok, inner} <- resolve_type(ctx, inner_ast) do
        if opt_elem_supported?(inner) do
          {:ok, {:option, inner}}
        else
          err(
            span,
            "Option<#{format_ty(inner)}> is not supported (supported element types: u8, u32, u64, i64, and declared structs/enums)"
          )
        end
      end
    end
  end

  defp resolve_type(ctx, {:named, name, span}) do
    case Map.get(ctx.raw_types, name) do
      {:struct, _} -> {:ok, {:struct, name}}
      {:enum, _} -> {:ok, {:enum, name}}
      nil -> err(span, "unknown type '#{name}'")
    end
  end

  defp opt_elem_supported?(ty) when ty in @int_types, do: true
  defp opt_elem_supported?({:struct, _}), do: true
  defp opt_elem_supported?({:enum, _}), do: true
  defp opt_elem_supported?({:box, inner}), do: opt_elem_supported?(inner)
  defp opt_elem_supported?(_), do: false

  # -- Emit Muro data declarations --------------------------------------------

  defp emit_data_decls(ctx) do
    blocks =
      Enum.map(ctx.type_order, fn name ->
        case Map.fetch!(ctx.types, name) do
          %{tag: :struct} = s -> emit_struct_data(ctx, s)
          %{tag: :enum} = e -> emit_enum_data(ctx, e)
        end
      end)

    {:ok, blocks}
  end

  defp emit_struct_data(ctx, s) do
    ctor_sig = emit_ctor_type(ctx, s.fields, s.muro)
    "data #{s.muro} : Type where\n  #{s.ctor_muro} : #{ctor_sig}"
  end

  defp emit_enum_data(ctx, e) do
    lines =
      Enum.map(e.variants, fn v ->
        ctor_sig = emit_ctor_type(ctx, v.fields, e.muro)
        "  #{v.ctor_muro} : #{ctor_sig}"
      end)

    "data #{e.muro} : Type where\n" <> Enum.join(lines, "\n")
  end

  defp emit_ctor_type(_ctx, [], target_muro), do: target_muro

  defp emit_ctor_type(ctx, fields, target_muro) do
    {binders, _taken} =
      Enum.map_reduce(fields, ctx.top_names, fn f, tk ->
        {bname, tk2} = Names.claim_var(f.name, tk)
        {"Π (+ #{bname} : #{muro_ty(ctx, f.ty)}) → ", tk2}
      end)

    Enum.join(binders, "") <> target_muro
  end

  # -- Emit Muro const and fn definitions -------------------------------------

  defp emit_consts(ctx) do
    Enum.reduce_while(ctx.const_order, {:ok, []}, fn name, {:ok, acc} ->
      c = Map.fetch!(ctx.consts, name)
      env = base_env(ctx, c.ty, false)

      case lower_expr(env, c.value, c.ty) do
        {:ok, {term, _ty}} ->
          src = "def #{c.muro} : run #{muro_ty(ctx, c.ty)} :=\n  #{term_text(term)}"
          {:cont, {:ok, [src | acc]}}

        {:error, _} = e ->
          {:halt, e}
      end
    end)
    |> case do
      {:ok, list} -> {:ok, Enum.reverse(list)}
      err -> err
    end
  end

  defp emit_fns(ctx) do
    Enum.reduce_while(ctx.fn_order, {:ok, []}, fn name, {:ok, acc} ->
      f = Map.fetch!(ctx.fns, name)

      case emit_fn(ctx, f) do
        {:ok, src} -> {:cont, {:ok, [src | acc]}}
        {:error, _} = e -> {:halt, e}
      end
    end)
    |> case do
      {:ok, list} -> {:ok, Enum.reverse(list)}
      err -> err
    end
  end

  defp emit_fn(ctx, f) do
    env0 = base_env(ctx, f.ret, true)

    {param_specs, env} =
      Enum.map_reduce(f.params, env0, fn p, e ->
        if p.name == "_" do
          {{:wild, p.ty}, e}
        else
          {mvar, taken2} = Names.claim_var(p.name, e.taken)
          locals2 = Map.put(e.locals, p.name, %{muro: mvar, ty: p.ty})
          {{:named, mvar, p.ty}, %{e | locals: locals2, taken: taken2}}
        end
      end)

    with {:ok, {body_term, _ty}} <- lower_expr(env, f.body, f.ret) do
      ret_str = muro_ty(ctx, f.ret)

      src =
        case param_specs do
          [] ->
            "def #{f.muro} : run #{ret_str} :=\n#{indent(term_text(body_term), 2)}"

          _ ->
            pi_prefix =
              Enum.map_join(param_specs, "", fn
                {:wild, ty} -> "Π (_ : #{muro_ty(ctx, ty)}) → "
                {:named, mv, ty} -> "Π (+ #{mv} : #{muro_ty(ctx, ty)}) → "
              end)

            lam_prefix =
              Enum.map_join(param_specs, " ", fn
                {:wild, ty} -> "λ (_ : #{muro_ty(ctx, ty)}) →"
                {:named, mv, ty} -> "λ (+ #{mv} : #{muro_ty(ctx, ty)}) →"
              end)

            "def #{f.muro} : run #{pi_prefix}#{ret_str} :=\n  #{lam_prefix}\n#{indent(term_text(body_term), 4)}"
        end

      {:ok, src}
    end
  end

  defp base_env(ctx, ret_ty, tail?) do
    %{
      ctx: ctx,
      locals: %{},
      taken: ctx.top_names,
      tail?: tail?,
      ret_ty: ret_ty
    }
  end

  # -- Pass 2: bidirectional expression type checking and lowering ------------

  defp lower_expr(env, {:paren, inner, _span}, expected) do
    lower_expr(env, inner, expected)
  end

  defp lower_expr(_env, {:bool_lit, b, span}, expected) do
    with :ok <- expect_ty(expected, :bool, span) do
      {:ok, {{:atom, if(b, do: "wtrue", else: "wfalse")}, :bool}}
    end
  end

  defp lower_expr(_env, {:unit_lit, span}, expected) do
    with :ok <- expect_ty(expected, :unit, span) do
      {:ok, {{:atom, "tt"}, :unit}}
    end
  end

  defp lower_expr(_env, {:int_lit, n, suf, span}, expected) do
    with {:ok, ty} <- resolve_int_lit_ty(n, suf, expected, span),
         {:ok, term} <- emit_pos_int(n, ty, span) do
      {:ok, {term, ty}}
    end
  end

  defp lower_expr(_env, {:neg_lit, n, suf, span}, expected) do
    with {:ok, ty} <- resolve_neg_lit_ty(n, suf, expected, span),
         {:ok, term} <- emit_neg_i64(n, span) do
      {:ok, {term, ty}}
    end
  end

  defp lower_expr(env, {:var, name, span}, expected) do
    cond do
      Map.has_key?(env.locals, name) ->
        %{muro: mv, ty: ty} = Map.fetch!(env.locals, name)
        with :ok <- expect_ty(expected, ty, span), do: {:ok, {{:atom, mv}, ty}}

      Map.has_key?(env.ctx.consts, name) ->
        %{muro: mv, ty: ty} = Map.fetch!(env.ctx.consts, name)
        with :ok <- expect_ty(expected, ty, span), do: {:ok, {{:atom, mv}, ty}}

      unit_struct?(env.ctx, name) ->
        s = Map.fetch!(env.ctx.types, name)
        ty = {:struct, name}
        with :ok <- expect_ty(expected, ty, span), do: {:ok, {{:atom, s.ctor_muro}, ty}}

      name == "None" and not Map.has_key?(env.ctx.types, "Option") ->
        lower_none(env, expected, span)

      Map.has_key?(env.ctx.fns, name) ->
        err(
          span,
          "function '#{name}' cannot be used as a first-class value; call it with '(...)'"
        )

      true ->
        err(span, "unknown variable '#{name}'")
    end
  end

  defp lower_expr(env, {:path, "Option", "None", span}, expected) do
    if Map.has_key?(env.ctx.types, "Option") do
      lower_enum_unit_path(env, "Option", "None", expected, span)
    else
      lower_none(env, expected, span)
    end
  end

  defp lower_expr(env, {:path, ename, vname, span}, expected) do
    lower_enum_unit_path(env, ename, vname, expected, span)
  end

  defp lower_expr(env, {:call, name, args, span}, expected) do
    arg_env = %{env | tail?: false}

    cond do
      name == "Some" and not Map.has_key?(env.ctx.types, "Option") ->
        lower_some(arg_env, args, expected, span)

      tuple_struct?(env.ctx, name) ->
        s = Map.fetch!(env.ctx.types, name)
        ty = {:struct, name}

        with :ok <- expect_ty(expected, ty, span),
             {:ok, lowered_args} <-
               check_args(arg_env, args, Enum.map(s.fields, & &1.ty), name, span) do
          {:ok, {apply_ctor(s.ctor_muro, lowered_args), ty}}
        end

      Map.has_key?(env.ctx.fns, name) ->
        f = Map.fetch!(env.ctx.fns, name)

        with :ok <- expect_ty(expected, f.ret, span),
             {:ok, lowered_args} <-
               check_args(arg_env, args, Enum.map(f.params, & &1.ty), name, span) do
          {:ok, {apply_term(f.muro, lowered_args), f.ret}}
        end

      Map.has_key?(env.ctx.types, name) ->
        err(span, "'#{name}' is not a tuple struct")

      true ->
        err(span, "unknown function '#{name}'")
    end
  end

  defp lower_expr(env, {:path_call, "Box", "new", args, span}, expected) do
    arg_env = %{env | tail?: false}

    if length(args) != 1 do
      err(span, "Box::new expects 1 argument, got #{length(args)}")
    else
      [arg] = args

      case expected do
        {:box, inner_exp} ->
          with {:ok, {tm, inner_ty}} <- lower_expr(arg_env, arg, inner_exp) do
            {:ok, {tm, {:box, inner_ty}}}
          end

        nil ->
          with {:ok, {tm, inner_ty}} <- lower_expr(arg_env, arg, nil) do
            {:ok, {tm, {:box, inner_ty}}}
          end

        other ->
          err(span, "type mismatch: expected #{format_ty(other)}, got Box<...>")
      end
    end
  end

  defp lower_expr(env, {:path_call, "Option", "Some", args, span}, expected) do
    arg_env = %{env | tail?: false}

    if Map.has_key?(env.ctx.types, "Option") do
      lower_enum_tuple_path(arg_env, "Option", "Some", args, expected, span)
    else
      lower_some(arg_env, args, expected, span)
    end
  end

  defp lower_expr(env, {:path_call, ename, vname, args, span}, expected) do
    lower_enum_tuple_path(%{env | tail?: false}, ename, vname, args, expected, span)
  end

  defp lower_expr(env, {:struct_lit, name, fields, base, span}, expected) do
    arg_env = %{env | tail?: false}

    case Map.get(env.ctx.types, name) do
      %{tag: :struct, kind: :unit} = s when fields == [] and base == nil ->
        ty = {:struct, name}
        with :ok <- expect_ty(expected, ty, span), do: {:ok, {{:atom, s.ctor_muro}, ty}}

      %{tag: :struct, kind: :named} = s ->
        ty = {:struct, name}

        with :ok <- expect_ty(expected, ty, span) do
          lower_struct_fields_lit(arg_env, s, fields, base, ty, span)
        end

      %{tag: :struct} ->
        err(span, "struct '#{name}' does not have named fields")

      _ ->
        err(span, "unknown struct '#{name}'")
    end
  end

  defp lower_expr(env, {:variant_struct_lit, ename, vname, fields, span}, expected) do
    arg_env = %{env | tail?: false}

    with {:ok, v} <- lookup_enum_variant(env.ctx, ename, vname, span),
         :ok <-
           if(v.kind == :named,
             do: :ok,
             else: err(span, "variant '#{ename}::#{vname}' does not have named fields")
           ),
         ty = {:enum, ename},
         :ok <- expect_ty(expected, ty, span),
         {:ok, lowered} <-
           lower_exact_named_fields(arg_env, v.fields, fields, "#{ename}::#{vname}", span) do
      {:ok, {apply_ctor(v.ctor_muro, lowered), ty}}
    end
  end

  defp lower_expr(env, {:tuple_lit, elems, span}, expected) do
    arg_env = %{env | tail?: false}

    exp_elems =
      case expected do
        {:tuple, tys} when length(tys) == length(elems) ->
          {:ok, tys}

        {:tuple, tys} ->
          err(span, "tuple arity mismatch: expected #{length(tys)}, got #{length(elems)}")

        nil ->
          {:ok, List.duplicate(nil, length(elems))}

        other ->
          err(span, "type mismatch: expected #{format_ty(other)}, got tuple")
      end

    with {:ok, exp_list} <- exp_elems,
         {:ok, pairs} <- lower_tuple_elems(arg_env, elems, exp_list) do
      terms = Enum.map(pairs, &elem(&1, 0))
      tys = Enum.map(pairs, &elem(&1, 1))
      {:ok, {build_pair_lit(terms), {:tuple, tys}}}
    end
  end

  defp lower_expr(env, {:field, recv, fname, span}, expected) do
    with {:ok, {recv_tm, recv_ty}} <- lower_expr(%{env | tail?: false}, recv, nil) do
      case unwrap_box(recv_ty) do
        {:struct, sname} ->
          s = Map.fetch!(env.ctx.types, sname)

          if s.kind != :named do
            err(span, "struct '#{sname}' has no named field '#{fname}'")
          else
            case Enum.find(s.fields, &(&1.name == fname)) do
              nil ->
                err(span, "struct '#{sname}' has no field '#{fname}'")

              field ->
                with :ok <- expect_ty(expected, field.ty, span) do
                  recv_inf = ensure_infer(recv_tm, env.ctx, recv_ty, env.taken)
                  {:ok, {project_struct_field(env, recv_inf, s, field.index, field.ty), field.ty}}
                end
            end
          end

        other ->
          err(span, "field access '.#{fname}' is not valid on type '#{format_ty(other)}'")
      end
    end
  end

  defp lower_expr(env, {:tuple_index, recv, idx, span}, expected) do
    with {:ok, {recv_tm, recv_ty}} <- lower_expr(%{env | tail?: false}, recv, nil) do
      case unwrap_box(recv_ty) do
        {:tuple, tys} ->
          if idx >= length(tys) do
            err(span, "tuple index '.#{idx}' is out of bounds for #{length(tys)}-tuple")
          else
            elem_ty = Enum.at(tys, idx)

            with :ok <- expect_ty(expected, elem_ty, span) do
              recv_inf = ensure_infer(recv_tm, env.ctx, recv_ty, env.taken)
              {:ok, {project_tuple_index(recv_inf, idx, length(tys)), elem_ty}}
            end
          end

        {:struct, sname} ->
          s = Map.fetch!(env.ctx.types, sname)

          if s.kind != :tuple do
            err(span, "struct '#{sname}' is not a tuple struct")
          else
            if idx >= length(s.fields) do
              err(span, "tuple struct index '.#{idx}' is out of bounds for '#{sname}'")
            else
              field = Enum.at(s.fields, idx)

              with :ok <- expect_ty(expected, field.ty, span) do
                recv_inf = ensure_infer(recv_tm, env.ctx, recv_ty, env.taken)
                {:ok, {project_struct_field(env, recv_inf, s, idx, field.ty), field.ty}}
              end
            end
          end

        other ->
          err(span, "tuple indexing '.#{idx}' is not valid on type '#{format_ty(other)}'")
      end
    end
  end

  defp lower_expr(env, {:deref, inner, span}, expected) do
    inner_exp = if expected != nil, do: {:box, expected}, else: nil

    case lower_expr(%{env | tail?: false}, inner, inner_exp) do
      {:ok, {tm, {:box, target_ty}}} ->
        with :ok <- expect_ty(expected, target_ty, span) do
          {:ok, {tm, target_ty}}
        end

      {:ok, {_tm, other}} ->
        err(
          span,
          "dereference ('*') is not supported on '#{format_ty(other)}' (only unboxing owned Box<T> is allowed)"
        )

      {:error, _} = e ->
        # Try inferring inner when expected check failed so non-Box deref gets a precise message.
        if inner_exp != nil do
          case lower_expr(%{env | tail?: false}, inner, nil) do
            {:ok, {_tm, other}} when not is_tuple(other) or elem(other, 0) != :box ->
              err(
                span,
                "dereference ('*') is not supported on '#{format_ty(other)}' (only unboxing owned Box<T> is allowed)"
              )

            _ ->
              e
          end
        else
          e
        end
    end
  end

  defp lower_expr(env, {:not, inner, span}, expected) do
    inner_exp = if expected in [:bool | @int_types], do: expected, else: nil

    with {:ok, {tm, ty}} <- lower_expr(%{env | tail?: false}, inner, inner_exp) do
      cond do
        ty == :bool ->
          with :ok <- expect_ty(expected, :bool, span) do
            {:ok, {wbool_not(tm), :bool}}
          end

        ty in @int_types ->
          with :ok <- expect_ty(expected, ty, span) do
            {:ok, {{:expr, "noti #{as_atom(tm)}"}, ty}}
          end

        true ->
          err(span, "operator '!' is not supported on type '#{format_ty(ty)}'")
      end
    end
  end

  defp lower_expr(env, {:bin, op, lhs, rhs, span}, expected) when op in [:and, :or] do
    arg_env = %{env | tail?: false}

    with :ok <- expect_ty(expected, :bool, span),
         {:ok, {ltm, :bool}} <- lower_expr(arg_env, lhs, :bool),
         {:ok, {rtm, :bool}} <- lower_expr(arg_env, rhs, :bool) do
      out =
        case op do
          :and ->
            {:match,
             "match #{as_atom(ltm)} motive (λ _ → WBool)\n  | wtrue => #{arm_text(rtm)}\n  | wfalse => wfalse"}

          :or ->
            {:match,
             "match #{as_atom(ltm)} motive (λ _ → WBool)\n  | wtrue => wtrue\n  | wfalse => #{arm_text(rtm)}"}
        end

      {:ok, {out, :bool}}
    end
  end

  defp lower_expr(env, {:bin, op, lhs, rhs, span}, expected)
       when op in [:bitand, :bitor, :bitxor] do
    arg_env = %{env | tail?: false}
    hint = if expected in @int_types, do: expected, else: nil

    with {:ok, {ltm, rtm, wty}} <- lower_int_pair(arg_env, lhs, rhs, hint, span),
         :ok <- expect_ty(expected, wty, span) do
      muro_op = %{bitand: "andi", bitor: "ori", bitxor: "xori"}[op]
      {:ok, {{:expr, "#{muro_op} #{as_atom(ltm)} #{as_atom(rtm)}"}, wty}}
    end
  end

  defp lower_expr(env, {:bin, op, lhs, rhs, span}, expected)
       when op in [:eq, :ne, :lt, :le, :gt, :ge] do
    arg_env = %{env | tail?: false}

    with :ok <- expect_ty(expected, :bool, span),
         {:ok, {ltm, rtm, ty}} <- lower_comparable_pair(arg_env, lhs, rhs, op, span) do
      {:ok, {emit_cmp(op, ty, ltm, rtm), :bool}}
    end
  end

  defp lower_expr(env, {:method_call, recv, mname, args, span}, expected) do
    arg_env = %{env | tail?: false}

    cond do
      Map.has_key?(@wrapping_bin_methods, mname) ->
        muro_op = Map.fetch!(@wrapping_bin_methods, mname)

        if length(args) != 1 do
          err(span, "method '#{mname}' expects 1 argument, got #{length(args)}")
        else
          [arg] = args
          hint = if expected in @int_types, do: expected, else: nil

          with {:ok, {ltm, rtm, wty}} <- lower_int_pair(arg_env, recv, arg, hint, span),
               :ok <- expect_ty(expected, wty, span) do
            {:ok, {{:expr, "#{muro_op} #{as_atom(ltm)} #{as_atom(rtm)}"}, wty}}
          end
        end

      mname == "wrapping_neg" ->
        if args != [] do
          err(span, "method 'wrapping_neg' expects 0 arguments, got #{length(args)}")
        else
          hint = if expected in @int_types, do: expected, else: nil

          with {:ok, {tm, wty}} <- lower_int_single(arg_env, recv, hint, span),
               :ok <- expect_ty(expected, wty, span) do
            zero = {:expr, "#{word_ctor(wty)} 0"}
            {:ok, {{:expr, "subi #{as_atom(zero)} #{as_atom(tm)}"}, wty}}
          end
        end

      Map.has_key?(@checked_bin_methods, mname) ->
        muro_op = Map.fetch!(@checked_bin_methods, mname)

        if length(args) != 1 do
          err(span, "method '#{mname}' expects 1 argument, got #{length(args)}")
        else
          [arg] = args

          hint =
            case expected do
              {:option, w} when w in @int_types -> w
              _ -> nil
            end

          with {:ok, {ltm, rtm, wty}} <- lower_int_pair(arg_env, recv, arg, hint, span),
               res_ty = {:option, wty},
               :ok <- expect_ty(expected, res_ty, span) do
            {:ok, {{:expr, "#{muro_op} #{as_atom(ltm)} #{as_atom(rtm)}"}, res_ty}}
          end
        end

      true ->
        err(
          span,
          "method call '.#{mname}(...)' is not supported (only integer wrapping_{add,sub,mul,neg} and checked_{add,sub,mul,div,rem} are supported)"
        )
    end
  end

  defp lower_expr(env, {:return, expr_or_nil, span}, expected) do
    if not env.tail? do
      err(span, "non-tail 'return' is not supported")
    else
      case expr_or_nil do
        nil ->
          with :ok <- expect_ty(env.ret_ty, :unit, span),
               :ok <- expect_ty(expected, :unit, span) do
            {:ok, {{:atom, "tt"}, :unit}}
          end

        expr ->
          with :ok <- expect_ty(expected, env.ret_ty, span),
               {:ok, {tm, ty}} <- lower_expr(%{env | tail?: false}, expr, env.ret_ty) do
            {:ok, {tm, ty}}
          end
      end
    end
  end

  defp lower_expr(env, {:if, cond_e, then_b, else_b, span}, expected) do
    with {:ok, {ctm, :bool}} <- lower_expr(%{env | tail?: false}, cond_e, :bool) do
      case else_b do
        nil ->
          if expected in [nil, :unit] do
            with {:ok, {ttm, :unit}} <- lower_expr(env, then_b, :unit) do
              out =
                {:match,
                 "match #{as_atom(ctm)} motive (λ _ → Unit)\n  | wtrue => #{arm_text(ttm)}\n  | wfalse => tt"}

              {:ok, {out, :unit}}
            end
          else
            err(
              span,
              "'if' without 'else' is not supported for non-unit type '#{format_ty(expected)}'"
            )
          end

        _ ->
          with {:ok, {ttm, etm, res_ty}} <- lower_if_branches(env, then_b, else_b, expected) do
            mot = muro_ty(env.ctx, res_ty)

            out =
              {:match,
               "match #{as_atom(ctm)} motive (λ _ → #{mot})\n  | wtrue => #{arm_text(ttm)}\n  | wfalse => #{arm_text(etm)}"}

            {:ok, {out, res_ty}}
          end
      end
    end
  end

  defp lower_expr(env, {:block, stmts, tail_expr, span}, expected) do
    {stmts, tail_expr} = promote_trailing_return(stmts, tail_expr)
    lower_block_stmts(env, stmts, tail_expr, expected, span)
  end

  defp lower_expr(env, {:match, scrut, arms, span}, expected) do
    lower_match(env, scrut, arms, expected, span)
  end

  defp lower_if_branches(env, then_b, else_b, nil) do
    case lower_expr(env, then_b, nil) do
      {:ok, {ttm, res_ty}} ->
        with {:ok, {etm, _}} <- lower_expr(env, else_b, res_ty) do
          {:ok, {ttm, etm, res_ty}}
        end

      {:error, _} = err1 ->
        case lower_expr(env, else_b, nil) do
          {:ok, {etm, res_ty}} ->
            with {:ok, {ttm, _}} <- lower_expr(env, then_b, res_ty) do
              {:ok, {ttm, etm, res_ty}}
            end

          {:error, _} ->
            err1
        end
    end
  end

  defp lower_if_branches(env, then_b, else_b, expected) do
    with {:ok, {ttm, res_ty}} <- lower_expr(env, then_b, expected),
         {:ok, {etm, _}} <- lower_expr(env, else_b, res_ty) do
      {:ok, {ttm, etm, res_ty}}
    end
  end

  # -- Block statement lowering -----------------------------------------------

  # Allow `return expr;` as the final statement in a block.
  defp promote_trailing_return(stmts, nil) when stmts != [] do
    case List.last(stmts) do
      {:expr_stmt, {:return, _, _} = ret_e, _} ->
        {Enum.drop(stmts, -1), ret_e}

      _ ->
        {stmts, nil}
    end
  end

  defp promote_trailing_return(stmts, tail_expr), do: {stmts, tail_expr}

  defp lower_block_stmts(_env, [], nil, expected, span) do
    with :ok <- expect_ty(expected, :unit, span) do
      {:ok, {{:atom, "tt"}, :unit}}
    end
  end

  defp lower_block_stmts(env, [], tail_expr, expected, _span) do
    lower_expr(env, tail_expr, expected)
  end

  defp lower_block_stmts(
         env,
         [{:let, pat, ann_ast, rhs, lspan} | rest],
         tail_expr,
         expected,
         bspan
       ) do
    rhs_exp_res =
      case ann_ast do
        nil -> {:ok, nil}
        ast -> resolve_type(env.ctx, ast)
      end

    with {:ok, rhs_exp} <- rhs_exp_res,
         {:ok, {rhs_tm, rhs_ty}} <- lower_expr(%{env | tail?: false}, rhs, rhs_exp),
         {:ok, norm_pat} <- validate_pattern(env.ctx, pat, rhs_ty),
         :ok <- require_irrefutable(env.ctx, norm_pat, rhs_ty, lspan) do
      bind_irrefutable(env, norm_pat, rhs_tm, rhs_ty, fn env2 ->
        lower_block_stmts(env2, rest, tail_expr, expected, bspan)
      end)
    end
  end

  defp lower_block_stmts(
         _env,
         [{:expr_stmt, {:return, _, rspan}, _} | _rest],
         _tail,
         _exp,
         _bspan
       ) do
    err(rspan, "non-tail 'return' is not supported")
  end

  defp lower_block_stmts(env, [{:expr_stmt, expr, _espan} | rest], tail_expr, expected, bspan) do
    with {:ok, {etm, ety}} <- lower_expr(%{env | tail?: false}, expr, nil),
         {:ok, {rest_tm, res_ty}} <- lower_block_stmts(env, rest, tail_expr, expected, bspan) do
      rest_inf = ensure_infer(rest_tm, env.ctx, res_ty, env.taken)

      wrapped =
        {:atom, "((λ (_ : #{muro_ty(env.ctx, ety)}) → #{term_text(rest_inf)}) #{as_atom(etm)})"}

      {:ok, {wrapped, res_ty}}
    end
  end

  defp bind_irrefutable(env, :wild, rhs_tm, rhs_ty, cont) do
    with {:ok, {body_tm, res_ty}} <- cont.(env) do
      body_inf = ensure_infer(body_tm, env.ctx, res_ty, env.taken)

      wrapped =
        {:atom,
         "((λ (_ : #{muro_ty(env.ctx, rhs_ty)}) → #{term_text(body_inf)}) #{as_atom(rhs_tm)})"}

      {:ok, {wrapped, res_ty}}
    end
  end

  defp bind_irrefutable(env, {:var, name}, rhs_tm, rhs_ty, cont) do
    {mv, taken2} = Names.claim_var(name, env.taken)
    env2 = %{env | locals: Map.put(env.locals, name, %{muro: mv, ty: rhs_ty}), taken: taken2}

    with {:ok, {body_tm, res_ty}} <- cont.(env2) do
      body_inf = ensure_infer(body_tm, env.ctx, res_ty, env2.taken)

      wrapped =
        {:atom,
         "((λ (+ #{mv} : #{muro_ty(env.ctx, rhs_ty)}) → #{term_text(body_inf)}) #{as_atom(rhs_tm)})"}

      {:ok, {wrapped, res_ty}}
    end
  end

  defp bind_irrefutable(env, pat, rhs_tm, rhs_ty, cont) do
    {sv, taken2} = Names.claim("v", env.taken)
    env2 = %{env | taken: taken2}

    with {:ok, {inner_tm, res_ty}} <- bind_irrefutable_var(env2, pat, sv, rhs_ty, cont) do
      inner_inf = ensure_infer(inner_tm, env.ctx, res_ty, env2.taken)

      wrapped =
        {:atom,
         "((λ (+ #{sv} : #{muro_ty(env.ctx, rhs_ty)}) → #{term_text(inner_inf)}) #{as_atom(rhs_tm)})"}

      {:ok, {wrapped, res_ty}}
    end
  end

  defp bind_irrefutable_var(env, :wild, _mvar, _ty, cont), do: cont.(env)

  defp bind_irrefutable_var(env, {:var, name}, mvar, ty, cont) do
    env2 = %{env | locals: Map.put(env.locals, name, %{muro: mvar, ty: ty})}
    cont.(env2)
  end

  defp bind_irrefutable_var(env, :unit, _mvar, _ty, cont), do: cont.(env)

  defp bind_irrefutable_var(env, {:tuple, pats}, mvar, {:tuple, tys}, cont) do
    peel_tuple_binders(env, mvar, tys, fn env2, elem_vars ->
      bind_irrefutable_list(env2, Enum.zip(pats, elem_vars), cont)
    end)
  end

  defp bind_irrefutable_var(env, {:ctor, sname, _ctor, subpats}, mvar, {:struct, sname}, cont) do
    s = Map.fetch!(env.ctx.types, sname)

    {binders, env2} =
      Enum.map_reduce(Enum.zip(subpats, s.fields), env, fn {sp, f}, e ->
        base =
          case sp do
            {:var, n} -> n
            :wild -> "_"
            _ -> f.name
          end

        if base == "_" do
          {{"_", f.ty}, e}
        else
          {mv, tk2} = Names.claim_var(base, e.taken)
          {{mv, f.ty}, %{e | taken: tk2}}
        end
      end)

    pairs = Enum.zip(subpats, binders)

    with {:ok, {body_tm, res_ty}} <- bind_irrefutable_list(env2, pairs, cont) do
      bstr =
        case binders do
          [] -> ""
          _ -> " " <> Enum.map_join(binders, " ", &elem(&1, 0))
        end

      mot = muro_ty(env.ctx, res_ty)

      tm =
        {:match,
         "match #{mvar} motive (λ _ → #{mot})\n  | #{s.ctor_muro}#{bstr} => #{arm_text(body_tm)}"}

      {:ok, {tm, res_ty}}
    end
  end

  defp bind_irrefutable_list(env, [], cont), do: cont.(env)

  defp bind_irrefutable_list(env, [{pat, {mvar, ty}} | rest], cont) do
    bind_irrefutable_var(env, pat, mvar, ty, fn env2 ->
      bind_irrefutable_list(env2, rest, cont)
    end)
  end

  # Peel right-nested pair `mvar : T1 × (T2 × ...)` into reusable `+` variables.
  # Wrap the `let` body in `((λ (+ r : ResTy) → r) ...)` so `⇒-letp`'s
  # `Subst.strengthen2` sees the clean return type `ResTy` instead of an
  # unreduced motive application `((λ _ → ResTy) p)` referencing a pair component.
  defp peel_tuple_binders(env, mvar, [t1, t2], cont) do
    {a_aff, tk1} = Names.claim("p", env.taken)
    {b_aff, tk2} = Names.claim("p", tk1)
    {a_var, tk3} = Names.claim("t", tk2)
    {b_var, tk4} = Names.claim("t", tk3)
    {r_var, tk5} = Names.claim("r", tk4)
    env2 = %{env | taken: tk5}

    with {:ok, {body_tm, res_ty}} <- cont.(env2, [{a_var, t1}, {b_var, t2}]) do
      t1s = muro_ty(env.ctx, t1)
      t2s = muro_ty(env.ctx, t2)
      rs = muro_ty(env.ctx, res_ty)
      body_inf = ensure_infer(body_tm, env.ctx, res_ty, env2.taken)

      inner =
        "((λ (+ #{a_var} : #{t1s}) → ((λ (+ #{b_var} : #{t2s}) → #{term_text(body_inf)}) #{b_aff})) #{a_aff})"

      tm =
        {:match,
         "let (#{a_aff}, #{b_aff}) = #{mvar} in ((λ (+ #{r_var} : #{rs}) → #{r_var}) #{inner})"}

      {:ok, {tm, res_ty}}
    end
  end

  defp peel_tuple_binders(env, mvar, [t1 | rest_tys], cont) do
    {a_aff, tk1} = Names.claim("p", env.taken)
    {rest_aff, tk2} = Names.claim("p", tk1)
    {a_var, tk3} = Names.claim("t", tk2)
    {r_var, tk4} = Names.claim("r", tk3)
    env2 = %{env | taken: tk4}

    with {:ok, {inner_tm, res_ty}} <-
           peel_tuple_binders(env2, rest_aff, rest_tys, fn env3, rest_vars ->
             cont.(env3, [{a_var, t1} | rest_vars])
           end) do
      t1s = muro_ty(env.ctx, t1)
      rs = muro_ty(env.ctx, res_ty)
      inner_inf = ensure_infer(inner_tm, env.ctx, res_ty, env2.taken)
      inner = "((λ (+ #{a_var} : #{t1s}) → #{term_text(inner_inf)}) #{a_aff})"

      tm =
        {:match,
         "let (#{a_aff}, #{rest_aff}) = #{mvar} in ((λ (+ #{r_var} : #{rs}) → #{r_var}) #{inner})"}

      {:ok, {tm, res_ty}}
    end
  end

  # -- Match lowering and Maranget pattern compilation ------------------------

  defp lower_match(env, {:tuple_lit, elems, _} = scrut, arms, expected, span) do
    with {:ok, {scrut_tm, {:tuple, elem_tys} = scrut_ty}} <-
           lower_expr(%{env | tail?: false}, scrut, nil),
         {:ok, rows} <- build_match_rows(env.ctx, arms, scrut_ty) do
      # When no arm binds the tuple as a whole, match the elements directly as
      # separate columns so Muro sees direct variable scrutinees (preserving
      # structural recursion) and avoids an intermediate pair allocation.
      can_unbox? =
        Enum.all?(rows, fn %{pats: [p]} ->
          match?(:wild, p) or match?({:tuple, _}, p)
        end)

      if can_unbox? do
        lower_multi_col_match(env, elems, elem_tys, rows, expected, span)
      else
        lower_single_col_match(env, scrut, scrut_tm, scrut_ty, rows, expected, span)
      end
    end
  end

  defp lower_match(env, scrut, arms, expected, span) do
    with {:ok, {scrut_tm, scrut_ty}} <- lower_expr(%{env | tail?: false}, scrut, nil),
         {:ok, rows} <- build_match_rows(env.ctx, arms, scrut_ty) do
      lower_single_col_match(env, scrut, scrut_tm, scrut_ty, rows, expected, span)
    end
  end

  defp lower_multi_col_match(env, elems, elem_tys, rows, expected, span) do
    arity = length(elems)

    expanded_rows =
      Enum.map(rows, fn %{pats: [p]} = row ->
        subpats =
          case p do
            {:tuple, ps} -> ps
            :wild -> List.duplicate(:wild, arity)
          end

        %{row | pats: subpats}
      end)

    bind_multi_scruts(env, Enum.zip(elems, elem_tys), [], fn env2, cols ->
      compile_match_matrix(env2, cols, expanded_rows, expected, span)
    end)
  end

  defp bind_multi_scruts(env, [], cols_rev, cont) do
    cont.(env, Enum.reverse(cols_rev))
  end

  defp bind_multi_scruts(env, [{expr, ty} | rest], cols_rev, cont) do
    case direct_local_scrutinee(env, expr, ty) do
      {:ok, mvar} ->
        bind_multi_scruts(env, rest, [{mvar, ty} | cols_rev], cont)

      :none ->
        with {:ok, {etm, _}} <- lower_expr(%{env | tail?: false}, expr, ty) do
          {sv, tk2} = Names.claim("scrut", env.taken)
          env2 = %{env | taken: tk2}

          with {:ok, {body_tm, res_ty}} <-
                 bind_multi_scruts(env2, rest, [{sv, ty} | cols_rev], cont) do
            body_inf = ensure_infer(body_tm, env.ctx, res_ty, env2.taken)

            wrapped =
              {:atom,
               "((λ (+ #{sv} : #{muro_ty(env.ctx, ty)}) → #{term_text(body_inf)}) #{as_atom(etm)})"}

            {:ok, {wrapped, res_ty}}
          end
        end
    end
  end

  defp lower_single_col_match(env, scrut, scrut_tm, scrut_ty, rows, expected, span) do
    case direct_local_scrutinee(env, scrut, scrut_ty) do
      {:ok, mvar} ->
        compile_match_matrix(env, [{mvar, scrut_ty}], rows, expected, span)

      :none ->
        {sv, tk2} = Names.claim("scrut", env.taken)
        env2 = %{env | taken: tk2}

        with {:ok, {body_tm, res_ty}} <-
               compile_match_matrix(env2, [{sv, scrut_ty}], rows, expected, span) do
          body_inf = ensure_infer(body_tm, env.ctx, res_ty, env2.taken)

          wrapped =
            {:atom,
             "((λ (+ #{sv} : #{muro_ty(env.ctx, scrut_ty)}) → #{term_text(body_inf)}) #{as_atom(scrut_tm)})"}

          {:ok, {wrapped, res_ty}}
        end
    end
  end

  # Preserve direct match on local variables (and `*local` on `Box<T>`) so
  # Muro's structural recursion checker recognizes smaller constructor fields.
  defp direct_local_scrutinee(env, {:paren, inner, _}, ty),
    do: direct_local_scrutinee(env, inner, ty)

  defp direct_local_scrutinee(env, {:var, name, _}, _ty) do
    case Map.get(env.locals, name) do
      %{muro: mv} -> {:ok, mv}
      nil -> :none
    end
  end

  defp direct_local_scrutinee(env, {:deref, {:var, name, _}, _}, _ty) do
    case Map.get(env.locals, name) do
      %{muro: mv, ty: {:box, _}} -> {:ok, mv}
      _ -> :none
    end
  end

  defp direct_local_scrutinee(_env, _scrut, _ty), do: :none

  defp build_match_rows(ctx, arms, scrut_ty) do
    Enum.reduce_while(arms, {:ok, []}, fn %{pat: pat, body: body, span: aspan}, {:ok, acc} ->
      case validate_pattern(ctx, pat, scrut_ty) do
        {:ok, norm_pat} ->
          row = %{pats: [norm_pat], bindings: [], body: body, span: aspan}
          {:cont, {:ok, [row | acc]}}

        {:error, _} = e ->
          {:halt, e}
      end
    end)
    |> case do
      {:ok, list} -> {:ok, Enum.reverse(list)}
      err -> err
    end
  end

  defp compile_match_matrix(_env, _cols, [], _expected, span) do
    err(span, "non-exhaustive match")
  end

  defp compile_match_matrix(env, cols, [first | _] = rows, expected, span) do
    case find_split_column(first.pats) do
      nil ->
        # First row matches unconditionally: bind any variable patterns in first row.
        row_bindings =
          Enum.zip(first.pats, cols)
          |> Enum.reduce(first.bindings, fn
            {{:var, name}, {mvar, ty}}, acc -> [{name, mvar, ty} | acc]
            _, acc -> acc
          end)

        locals2 =
          Enum.reduce(row_bindings, env.locals, fn {name, mvar, ty}, loc ->
            Map.put(loc, name, %{muro: mvar, ty: ty})
          end)

        lower_expr(%{env | locals: locals2}, first.body, expected)

      col_idx ->
        {col_var, col_ty} = Enum.at(cols, col_idx)
        rows = expand_or_in_col(rows, col_idx)
        split_column(env, cols, col_idx, col_var, col_ty, rows, expected, span)
    end
  end

  defp find_split_column(pats) do
    Enum.find_index(pats, fn
      :wild -> false
      {:var, _} -> false
      _ -> true
    end)
  end

  defp expand_or_in_col(rows, col_idx) do
    Enum.flat_map(rows, fn row ->
      case Enum.at(row.pats, col_idx) do
        {:or, alts} ->
          Enum.map(alts, fn alt -> %{row | pats: List.replace_at(row.pats, col_idx, alt)} end)

        _ ->
          [row]
      end
    end)
  end

  defp split_column(env, cols, col_idx, col_var, :unit, rows, expected, span) do
    rest_cols = List.delete_at(cols, col_idx)

    rows2 =
      Enum.map(rows, fn row ->
        bindings =
          case Enum.at(row.pats, col_idx) do
            {:var, name} -> [{name, col_var, :unit} | row.bindings]
            _ -> row.bindings
          end

        %{row | pats: List.delete_at(row.pats, col_idx), bindings: bindings}
      end)

    compile_match_matrix(env, rest_cols, rows2, expected, span)
  end

  defp split_column(env, cols, col_idx, col_var, {:tuple, tys}, rows, expected, span) do
    {before_cols, [_ | after_cols]} = Enum.split(cols, col_idx)
    arity = length(tys)

    peel_tuple_binders(env, col_var, tys, fn env2, elem_cols ->
      new_cols = before_cols ++ elem_cols ++ after_cols

      rows2 =
        Enum.map(rows, fn row ->
          {before_p, [p | after_p]} = Enum.split(row.pats, col_idx)

          {subpats, bindings} =
            case p do
              {:tuple, ps} ->
                {ps, row.bindings}

              :wild ->
                {List.duplicate(:wild, arity), row.bindings}

              {:var, name} ->
                {List.duplicate(:wild, arity), [{name, col_var, {:tuple, tys}} | row.bindings]}
            end

          %{row | pats: before_p ++ subpats ++ after_p, bindings: bindings}
        end)

      compile_match_matrix(env2, new_cols, rows2, expected, span)
    end)
  end

  defp split_column(env, cols, col_idx, col_var, :bool, rows, expected, span) do
    rest_cols = List.delete_at(cols, col_idx)
    true_rows = specialize_nullary(rows, col_idx, col_var, :bool, {:bool, true})
    false_rows = specialize_nullary(rows, col_idx, col_var, :bool, {:bool, false})

    with {:ok, {t_tm, res_ty}} <- compile_match_matrix(env, rest_cols, true_rows, expected, span),
         {:ok, {f_tm, _}} <- compile_match_matrix(env, rest_cols, false_rows, res_ty, span) do
      mot = muro_ty(env.ctx, res_ty)

      tm =
        {:match,
         "match #{col_var} motive (λ _ → #{mot})\n  | wtrue => #{arm_text(t_tm)}\n  | wfalse => #{arm_text(f_tm)}"}

      {:ok, {tm, res_ty}}
    end
  end

  defp split_column(
         env,
         cols,
         col_idx,
         col_var,
         {:option, inner_ty} = opt_ty,
         rows,
         expected,
         span
       ) do
    {before_cols, [_ | after_cols]} = Enum.split(cols, col_idx)
    some_base = preferred_single_binder(rows, col_idx, :opt_some, "v")
    {some_var, tk2} = Names.claim_var(some_base, env.taken)
    env_some = %{env | taken: tk2}

    some_cols = before_cols ++ [{some_var, inner_ty}] ++ after_cols
    some_rows = specialize_ctor(rows, col_idx, col_var, opt_ty, :opt_some, 1)
    none_rows = specialize_nullary(rows, col_idx, col_var, opt_ty, :opt_none)

    with {:ok, {s_tm, res_ty}} <-
           compile_match_matrix(env_some, some_cols, some_rows, expected, span),
         {:ok, {n_tm, _}} <-
           compile_match_matrix(env, before_cols ++ after_cols, none_rows, res_ty, span) do
      mot = muro_ty(env.ctx, res_ty)

      tm =
        {:match,
         "match #{col_var} motive (λ _ → #{mot})\n  | wsome #{some_var} => #{arm_text(s_tm)}\n  | wnone => #{arm_text(n_tm)}"}

      {:ok, {tm, res_ty}}
    end
  end

  defp split_column(env, cols, col_idx, col_var, {:struct, sname} = ty, rows, expected, span) do
    s = Map.fetch!(env.ctx.types, sname)
    ctors = [%{key: {:ctor, sname, s.ctor_muro}, ctor_muro: s.ctor_muro, fields: s.fields}]
    split_data_ctors(env, cols, col_idx, col_var, ty, ctors, rows, expected, span)
  end

  defp split_column(env, cols, col_idx, col_var, {:enum, ename} = ty, rows, expected, span) do
    e = Map.fetch!(env.ctx.types, ename)

    ctors =
      Enum.map(e.variants, fn v ->
        %{key: {:ctor, ename, v.ctor_muro}, ctor_muro: v.ctor_muro, fields: v.fields}
      end)

    split_data_ctors(env, cols, col_idx, col_var, ty, ctors, rows, expected, span)
  end

  defp split_column(env, cols, col_idx, col_var, wty, rows, expected, span)
       when wty in @int_types do
    rest_cols = List.delete_at(cols, col_idx)

    lits =
      rows
      |> Enum.flat_map(fn row ->
        case Enum.at(row.pats, col_idx) do
          {:int, res} -> [res]
          _ -> []
        end
      end)
      |> Enum.uniq()

    default_rows =
      Enum.flat_map(rows, fn row ->
        case Enum.at(row.pats, col_idx) do
          :wild ->
            [%{row | pats: List.delete_at(row.pats, col_idx)}]

          {:var, name} ->
            [
              %{
                row
                | pats: List.delete_at(row.pats, col_idx),
                  bindings: [{name, col_var, wty} | row.bindings]
              }
            ]

          _ ->
            []
        end
      end)

    if default_rows == [] do
      err(
        span,
        "non-exhaustive match on integer type '#{format_ty(wty)}'; add a wildcard '_' or binding arm"
      )
    else
      with {:ok, {def_tm, res_ty}} <-
             compile_match_matrix(env, rest_cols, default_rows, expected, span),
           {:ok, compiled_lits} <-
             compile_int_lit_arms(env, rest_cols, col_idx, col_var, wty, rows, lits, res_ty, span) do
        mot = muro_ty(env.ctx, res_ty)

        folded =
          compiled_lits
          |> Enum.reverse()
          |> Enum.reduce(def_tm, fn {res, arm_tm}, else_tm ->
            lit_atom = "(#{word_ctor(wty)} #{res})"

            {:match,
             "match (eqi #{col_var} #{lit_atom}) motive (λ _ → #{mot})\n  | wtrue => #{arm_text(arm_tm)}\n  | wfalse => #{arm_text(else_tm)}"}
          end)

        {:ok, {folded, res_ty}}
      end
    end
  end

  defp compile_int_lit_arms(env, rest_cols, col_idx, col_var, wty, rows, lits, res_ty, span) do
    Enum.reduce_while(lits, {:ok, []}, fn res, {:ok, acc} ->
      spec_rows = specialize_nullary(rows, col_idx, col_var, wty, {:int, res})

      case compile_match_matrix(env, rest_cols, spec_rows, res_ty, span) do
        {:ok, {arm_tm, _}} -> {:cont, {:ok, [{res, arm_tm} | acc]}}
        {:error, _} = e -> {:halt, e}
      end
    end)
    |> case do
      {:ok, list} -> {:ok, Enum.reverse(list)}
      err -> err
    end
  end

  defp split_data_ctors(env, cols, col_idx, col_var, ty, ctors, rows, expected, span) do
    {before_cols, [_ | after_cols]} = Enum.split(cols, col_idx)

    Enum.reduce_while(ctors, {:ok, {[], expected}}, fn ctor, {:ok, {arms_acc, cur_exp}} ->
      arity = length(ctor.fields)
      spec_rows = specialize_ctor(rows, col_idx, col_var, ty, ctor.key, arity)

      {binders, env_arm} = claim_ctor_binders(env, ctor.fields, spec_rows, length(before_cols))
      new_cols = before_cols ++ binders ++ after_cols

      case compile_match_matrix(env_arm, new_cols, spec_rows, cur_exp, span) do
        {:ok, {arm_tm, res_ty}} ->
          bstr =
            case binders do
              [] -> ""
              _ -> " " <> Enum.map_join(binders, " ", &elem(&1, 0))
            end

          arm_line = "  | #{ctor.ctor_muro}#{bstr} => #{arm_text(arm_tm)}"
          {:cont, {:ok, {[arm_line | arms_acc], res_ty}}}

        {:error, _} = e ->
          {:halt, e}
      end
    end)
    |> case do
      {:ok, {arms_rev, res_ty}} ->
        mot = muro_ty(env.ctx, res_ty)
        arms_str = arms_rev |> Enum.reverse() |> Enum.join("\n")
        {:ok, {{:match, "match #{col_var} motive (λ _ → #{mot})\n#{arms_str}"}, res_ty}}

      {:error, _} = e ->
        e
    end
  end

  defp claim_ctor_binders(env, fields, spec_rows, offset) do
    fields
    |> Enum.with_index()
    |> Enum.map_reduce(env, fn {f, i}, e ->
      col_pats = Enum.map(spec_rows, &Enum.at(&1.pats, offset + i))
      all_wild? = Enum.all?(col_pats, &(&1 == :wild))

      if all_wild? do
        {{"_", f.ty}, e}
      else
        base =
          case Enum.find(col_pats, &match?({:var, _}, &1)) do
            {:var, n} -> n
            _ -> f.name
          end

        {mv, tk2} = Names.claim_var(base, e.taken)
        {{mv, f.ty}, %{e | taken: tk2}}
      end
    end)
  end

  defp preferred_single_binder(rows, col_idx, tag, fallback) do
    Enum.find_value(rows, fallback, fn row ->
      case Enum.at(row.pats, col_idx) do
        {^tag, [{:var, n}]} -> n
        _ -> nil
      end
    end)
  end

  defp specialize_nullary(rows, col_idx, col_var, col_ty, match_pat) do
    Enum.flat_map(rows, fn row ->
      case Enum.at(row.pats, col_idx) do
        ^match_pat ->
          [%{row | pats: List.delete_at(row.pats, col_idx)}]

        :wild ->
          [%{row | pats: List.delete_at(row.pats, col_idx)}]

        {:var, name} ->
          [
            %{
              row
              | pats: List.delete_at(row.pats, col_idx),
                bindings: [{name, col_var, col_ty} | row.bindings]
            }
          ]

        _ ->
          []
      end
    end)
  end

  defp specialize_ctor(rows, col_idx, col_var, col_ty, key, arity) do
    Enum.flat_map(rows, fn row ->
      {before_p, [p | after_p]} = Enum.split(row.pats, col_idx)

      case p do
        {:opt_some, [sub]} when key == :opt_some ->
          [%{row | pats: before_p ++ [sub] ++ after_p}]

        {:ctor, tname, cname, subpats} when key == {:ctor, tname, cname} ->
          [%{row | pats: before_p ++ subpats ++ after_p}]

        :wild ->
          [%{row | pats: before_p ++ List.duplicate(:wild, arity) ++ after_p}]

        {:var, name} ->
          [
            %{
              row
              | pats: before_p ++ List.duplicate(:wild, arity) ++ after_p,
                bindings: [{name, col_var, col_ty} | row.bindings]
            }
          ]

        _ ->
          []
      end
    end)
  end

  # -- Pattern validation & normalization -------------------------------------

  defp validate_pattern(ctx, pat, ty) do
    with {:ok, norm, _bound} <- validate_pat(ctx, pat, ty, MapSet.new()) do
      {:ok, norm}
    end
  end

  defp validate_pat(_ctx, {:wild, _}, _ty, bound), do: {:ok, :wild, bound}

  defp validate_pat(_ctx, {:unit_pat, _span}, :unit, bound), do: {:ok, :unit, bound}

  defp validate_pat(_ctx, {:unit_pat, span}, ty, _bound),
    do: err(span, "unit pattern '()' does not match type '#{format_ty(ty)}'")

  defp validate_pat(_ctx, {:bool_pat, b, _span}, :bool, bound), do: {:ok, {:bool, b}, bound}

  defp validate_pat(_ctx, {:bool_pat, b, span}, ty, _bound),
    do: err(span, "boolean pattern '#{b}' does not match type '#{format_ty(ty)}'")

  defp validate_pat(_ctx, {:int_pat, n, suf, span}, ty, bound) do
    with {:ok, ity} <- resolve_int_lit_ty(n, suf, ty, span),
         {:ok, res} <- int_pos_residue(n, ity, span) do
      {:ok, {:int, res}, bound}
    end
  end

  defp validate_pat(_ctx, {:neg_int_pat, n, suf, span}, ty, bound) do
    with {:ok, :i64} <- resolve_neg_lit_ty(n, suf, ty, span),
         {:ok, res} <- int_neg_i64_residue(n, span) do
      {:ok, {:int, res}, bound}
    end
  end

  defp validate_pat(ctx, {:or_pat, alts, span}, ty, bound) do
    Enum.reduce_while(alts, {:ok, []}, fn alt, {:ok, acc} ->
      case validate_pat(ctx, alt, ty, MapSet.new()) do
        {:ok, norm, alt_bound} ->
          if MapSet.size(alt_bound) > 0 do
            {:halt, err(span, "or-patterns ('|') with variable bindings are not supported")}
          else
            {:cont, {:ok, [norm | acc]}}
          end

        {:error, _} = e ->
          {:halt, e}
      end
    end)
    |> case do
      {:ok, list} -> {:ok, {:or, Enum.reverse(list)}, bound}
      err -> err
    end
  end

  defp validate_pat(ctx, {:tuple_pat, pats, span}, {:tuple, tys}, bound) do
    if length(pats) != length(tys) do
      err(span, "tuple pattern arity mismatch: expected #{length(tys)}, got #{length(pats)}")
    else
      with {:ok, norm_pats, bound2} <- validate_pat_list(ctx, Enum.zip(pats, tys), bound) do
        {:ok, {:tuple, norm_pats}, bound2}
      end
    end
  end

  defp validate_pat(_ctx, {:tuple_pat, _, span}, ty, _bound),
    do: err(span, "tuple pattern does not match type '#{format_ty(ty)}'")

  defp validate_pat(ctx, {:ident_pat, name, span}, ty, bound) do
    cond do
      name == "None" and match?({:option, _}, ty) and not Map.has_key?(ctx.types, "Option") ->
        {:ok, :opt_none, bound}

      match?({:struct, ^name}, ty) and unit_struct?(ctx, name) ->
        s = Map.fetch!(ctx.types, name)
        {:ok, {:ctor, name, s.ctor_muro, []}, bound}

      MapSet.member?(bound, name) ->
        err(span, "duplicate binding '#{name}' in pattern")

      true ->
        {:ok, {:var, name}, MapSet.put(bound, name)}
    end
  end

  defp validate_pat(ctx, {:tuple_struct_pat, "Some", pats, span}, {:option, inner}, bound)
       when not is_map_key(ctx.types, "Option") do
    if length(pats) != 1 do
      err(span, "Some pattern expects 1 sub-pattern, got #{length(pats)}")
    else
      with {:ok, sub, bound2} <- validate_pat(ctx, hd(pats), inner, bound) do
        {:ok, {:opt_some, [sub]}, bound2}
      end
    end
  end

  defp validate_pat(ctx, {:tuple_struct_pat, name, pats, span}, {:struct, sname}, bound) do
    s = Map.fetch!(ctx.types, sname)

    cond do
      name != sname ->
        err(span, "pattern '#{name}(...)' does not match struct '#{sname}'")

      s.kind != :tuple ->
        err(span, "struct '#{sname}' is not a tuple struct")

      length(pats) != length(s.fields) ->
        err(span, "struct '#{sname}' expects #{length(s.fields)} fields, got #{length(pats)}")

      true ->
        with {:ok, subs, bound2} <-
               validate_pat_list(ctx, Enum.zip(pats, Enum.map(s.fields, & &1.ty)), bound) do
          {:ok, {:ctor, sname, s.ctor_muro, subs}, bound2}
        end
    end
  end

  defp validate_pat(_ctx, {:tuple_struct_pat, name, _, span}, ty, _bound),
    do: err(span, "pattern '#{name}(...)' does not match type '#{format_ty(ty)}'")

  defp validate_pat(ctx, {:struct_pat, name, field_pats, has_rest, span}, {:struct, sname}, bound) do
    s = Map.fetch!(ctx.types, sname)

    cond do
      name != sname ->
        err(span, "struct pattern '#{name}' does not match type '#{sname}'")

      s.kind == :unit and field_pats == [] ->
        {:ok, {:ctor, sname, s.ctor_muro, []}, bound}

      s.kind != :named ->
        err(span, "struct '#{sname}' does not have named fields")

      true ->
        with {:ok, subs, bound2} <-
               validate_named_pat_fields(ctx, s.fields, field_pats, has_rest, sname, bound, span) do
          {:ok, {:ctor, sname, s.ctor_muro, subs}, bound2}
        end
    end
  end

  defp validate_pat(_ctx, {:struct_pat, name, _, _, span}, ty, _bound),
    do: err(span, "struct pattern '#{name}' does not match type '#{format_ty(ty)}'")

  defp validate_pat(ctx, {:variant_unit_pat, "Option", "None", _span}, {:option, _}, bound)
       when not is_map_key(ctx.types, "Option") do
    {:ok, :opt_none, bound}
  end

  defp validate_pat(ctx, {:variant_unit_pat, ename, vname, span}, {:enum, ename2}, bound) do
    cond do
      ename != ename2 ->
        err(span, "variant pattern '#{ename}::#{vname}' does not match enum '#{ename2}'")

      true ->
        with {:ok, v} <- lookup_enum_variant(ctx, ename, vname, span) do
          if v.kind != :unit do
            err(span, "variant '#{ename}::#{vname}' carries fields")
          else
            {:ok, {:ctor, ename, v.ctor_muro, []}, bound}
          end
        end
    end
  end

  defp validate_pat(_ctx, {:variant_unit_pat, ename, vname, span}, ty, _bound),
    do: err(span, "variant pattern '#{ename}::#{vname}' does not match type '#{format_ty(ty)}'")

  defp validate_pat(
         ctx,
         {:variant_tuple_pat, "Option", "Some", pats, span},
         {:option, inner},
         bound
       )
       when not is_map_key(ctx.types, "Option") do
    if length(pats) != 1 do
      err(span, "Option::Some pattern expects 1 sub-pattern, got #{length(pats)}")
    else
      with {:ok, sub, bound2} <- validate_pat(ctx, hd(pats), inner, bound) do
        {:ok, {:opt_some, [sub]}, bound2}
      end
    end
  end

  defp validate_pat(ctx, {:variant_tuple_pat, ename, vname, pats, span}, {:enum, ename2}, bound) do
    cond do
      ename != ename2 ->
        err(span, "variant pattern '#{ename}::#{vname}' does not match enum '#{ename2}'")

      true ->
        with {:ok, v} <- lookup_enum_variant(ctx, ename, vname, span) do
          cond do
            v.kind != :tuple ->
              err(span, "variant '#{ename}::#{vname}' is not a tuple variant")

            length(pats) != length(v.fields) ->
              err(
                span,
                "variant '#{ename}::#{vname}' expects #{length(v.fields)} fields, got #{length(pats)}"
              )

            true ->
              with {:ok, subs, bound2} <-
                     validate_pat_list(ctx, Enum.zip(pats, Enum.map(v.fields, & &1.ty)), bound) do
                {:ok, {:ctor, ename, v.ctor_muro, subs}, bound2}
              end
          end
        end
    end
  end

  defp validate_pat(_ctx, {:variant_tuple_pat, ename, vname, _, span}, ty, _bound),
    do: err(span, "variant pattern '#{ename}::#{vname}' does not match type '#{format_ty(ty)}'")

  defp validate_pat(
         ctx,
         {:variant_struct_pat, ename, vname, field_pats, has_rest, span},
         {:enum, ename2},
         bound
       ) do
    cond do
      ename != ename2 ->
        err(span, "variant pattern '#{ename}::#{vname}' does not match enum '#{ename2}'")

      true ->
        with {:ok, v} <- lookup_enum_variant(ctx, ename, vname, span) do
          if v.kind != :named do
            err(span, "variant '#{ename}::#{vname}' does not have named fields")
          else
            with {:ok, subs, bound2} <-
                   validate_named_pat_fields(
                     ctx,
                     v.fields,
                     field_pats,
                     has_rest,
                     "#{ename}::#{vname}",
                     bound,
                     span
                   ) do
              {:ok, {:ctor, ename, v.ctor_muro, subs}, bound2}
            end
          end
        end
    end
  end

  defp validate_pat(_ctx, {:variant_struct_pat, ename, vname, _, _, span}, ty, _bound),
    do: err(span, "variant pattern '#{ename}::#{vname}' does not match type '#{format_ty(ty)}'")

  defp validate_pat_list(ctx, pairs, bound) do
    Enum.reduce_while(pairs, {:ok, [], bound}, fn {p, t}, {:ok, acc, b} ->
      case validate_pat(ctx, p, t, b) do
        {:ok, np, b2} -> {:cont, {:ok, [np | acc], b2}}
        {:error, _} = e -> {:halt, e}
      end
    end)
    |> case do
      {:ok, list, b} -> {:ok, Enum.reverse(list), b}
      err -> err
    end
  end

  defp validate_named_pat_fields(ctx, decl_fields, pat_fields, has_rest, owner, bound, span) do
    decl_map = Map.new(decl_fields, &{&1.name, &1})

    with {:ok, provided} <- collect_unique_field_pats(pat_fields, decl_map, owner) do
      Enum.reduce_while(decl_fields, {:ok, [], bound}, fn df, {:ok, acc, b} ->
        case Map.get(provided, df.name) do
          nil ->
            if has_rest do
              {:cont, {:ok, [:wild | acc], b}}
            else
              {:halt, err(span, "pattern for '#{owner}' is missing field '#{df.name}' (or '..')")}
            end

          p ->
            case validate_pat(ctx, p, df.ty, b) do
              {:ok, np, b2} -> {:cont, {:ok, [np | acc], b2}}
              {:error, _} = e -> {:halt, e}
            end
        end
      end)
      |> case do
        {:ok, list, b} -> {:ok, Enum.reverse(list), b}
        err -> err
      end
    end
  end

  defp collect_unique_field_pats(pat_fields, decl_map, owner) do
    Enum.reduce_while(pat_fields, {:ok, %{}}, fn {fname, pat, fspan}, {:ok, acc} ->
      cond do
        not Map.has_key?(decl_map, fname) ->
          {:halt, err(fspan, "'#{owner}' has no field '#{fname}'")}

        Map.has_key?(acc, fname) ->
          {:halt, err(fspan, "duplicate field '#{fname}' in pattern for '#{owner}'")}

        true ->
          {:cont, {:ok, Map.put(acc, fname, pat)}}
      end
    end)
  end

  defp require_irrefutable(_ctx, :wild, _ty, _span), do: :ok
  defp require_irrefutable(_ctx, {:var, _}, _ty, _span), do: :ok
  defp require_irrefutable(_ctx, :unit, :unit, _span), do: :ok

  defp require_irrefutable(ctx, {:tuple, pats}, {:tuple, tys}, span) do
    Enum.zip(pats, tys)
    |> Enum.reduce_while(:ok, fn {p, t}, :ok ->
      case require_irrefutable(ctx, p, t, span) do
        :ok -> {:cont, :ok}
        err -> {:halt, err}
      end
    end)
  end

  defp require_irrefutable(ctx, {:ctor, sname, _c, pats}, {:struct, sname}, span) do
    s = Map.fetch!(ctx.types, sname)

    Enum.zip(pats, Enum.map(s.fields, & &1.ty))
    |> Enum.reduce_while(:ok, fn {p, t}, :ok ->
      case require_irrefutable(ctx, p, t, span) do
        :ok -> {:cont, :ok}
        err -> {:halt, err}
      end
    end)
  end

  defp require_irrefutable(_ctx, _pat, _ty, span) do
    err(span, "refutable pattern in 'let' binding is not supported")
  end

  # -- Helpers for Option, Structs, Enums, Ints, Comparisons ------------------

  # Bind `wnone` at its concrete `Opt T` type so it is inferrable in Muro and
  # carries a concrete `Option::<T>::None` layout in `Muro.Emit.Rust`.
  defp lower_none(env, {:option, _} = ty, _span) do
    {ov, _} = Names.claim("o", env.taken)
    {:ok, {{:atom, "((λ (+ #{ov} : #{muro_ty(env.ctx, ty)}) → #{ov}) wnone)"}, ty}}
  end

  defp lower_none(_env, nil, span),
    do: err(span, "cannot infer type of 'None'; add a type annotation")

  defp lower_none(_env, other, span),
    do: err(span, "type mismatch: expected #{format_ty(other)}, got Option<...>")

  defp lower_some(env, args, expected, span) do
    if length(args) != 1 do
      err(span, "Some expects 1 argument, got #{length(args)}")
    else
      [arg] = args

      case expected do
        {:option, inner_exp} ->
          with {:ok, {tm, inner_ty}} <- lower_expr(env, arg, inner_exp) do
            tag = if inner_ty in @int_types, do: :expr, else: :check
            {:ok, {{tag, "wsome #{as_atom(tm)}"}, {:option, inner_ty}}}
          end

        nil ->
          with {:ok, {tm, inner_ty}} <- lower_expr(env, arg, nil) do
            if opt_elem_supported?(inner_ty) do
              tag = if inner_ty in @int_types, do: :expr, else: :check
              {:ok, {{tag, "wsome #{as_atom(tm)}"}, {:option, inner_ty}}}
            else
              err(
                span,
                "Option<#{format_ty(inner_ty)}> is not supported (supported element types: u8, u32, u64, i64, and declared structs/enums)"
              )
            end
          end

        other ->
          err(span, "type mismatch: expected #{format_ty(other)}, got Option<...>")
      end
    end
  end

  defp lower_enum_unit_path(env, ename, vname, expected, span) do
    with {:ok, v} <- lookup_enum_variant(env.ctx, ename, vname, span),
         :ok <-
           if(v.kind == :unit,
             do: :ok,
             else: err(span, "variant '#{ename}::#{vname}' requires arguments")
           ),
         ty = {:enum, ename},
         :ok <- expect_ty(expected, ty, span) do
      {:ok, {{:atom, v.ctor_muro}, ty}}
    end
  end

  defp lower_enum_tuple_path(env, ename, vname, args, expected, span) do
    with {:ok, v} <- lookup_enum_variant(env.ctx, ename, vname, span),
         :ok <-
           if(v.kind == :tuple,
             do: :ok,
             else: err(span, "variant '#{ename}::#{vname}' is not a tuple variant")
           ),
         ty = {:enum, ename},
         :ok <- expect_ty(expected, ty, span),
         {:ok, lowered} <-
           check_args(env, args, Enum.map(v.fields, & &1.ty), "#{ename}::#{vname}", span) do
      {:ok, {apply_ctor(v.ctor_muro, lowered), ty}}
    end
  end

  defp lookup_enum_variant(ctx, ename, vname, span) do
    case Map.get(ctx.types, ename) do
      %{tag: :enum, variant_map: vmap} ->
        case Map.get(vmap, vname) do
          nil -> err(span, "enum '#{ename}' has no variant '#{vname}'")
          v -> {:ok, v}
        end

      _ ->
        err(span, "unknown enum '#{ename}'")
    end
  end

  defp lower_struct_fields_lit(env, s, fields, nil, ty, span) do
    with {:ok, lowered} <- lower_exact_named_fields(env, s.fields, fields, s.name, span) do
      {:ok, {apply_ctor(s.ctor_muro, lowered), ty}}
    end
  end

  defp lower_struct_fields_lit(env, s, fields, base_expr, ty, _span) do
    decl_map = Map.new(s.fields, &{&1.name, &1})

    with {:ok, provided} <- collect_unique_field_exprs(fields, decl_map, s.name),
         {:ok, {base_tm, _}} <- lower_expr(env, base_expr, ty) do
      {bv, tk2} = Names.claim("base", env.taken)
      env2 = %{env | taken: tk2}

      lowered_res =
        Enum.reduce_while(s.fields, {:ok, []}, fn df, {:ok, acc} ->
          case Map.get(provided, df.name) do
            nil ->
              proj = project_struct_field(env2, {:atom, bv}, s, df.index, df.ty)
              {:cont, {:ok, [proj | acc]}}

            expr ->
              case lower_expr(env2, expr, df.ty) do
                {:ok, {ftm, _}} -> {:cont, {:ok, [ftm | acc]}}
                {:error, _} = e -> {:halt, e}
              end
          end
        end)

      with {:ok, rev_args} <- lowered_res do
        built = apply_ctor(s.ctor_muro, Enum.reverse(rev_args))
        built_inf = ensure_infer(built, env.ctx, ty, env2.taken)

        wrapped =
          {:atom, "((λ (+ #{bv} : #{s.muro}) → #{term_text(built_inf)}) #{as_atom(base_tm)})"}

        {:ok, {wrapped, ty}}
      end
    end
  end

  defp lower_exact_named_fields(env, decl_fields, fields, owner, span) do
    decl_map = Map.new(decl_fields, &{&1.name, &1})

    with {:ok, provided} <- collect_unique_field_exprs(fields, decl_map, owner) do
      Enum.reduce_while(decl_fields, {:ok, []}, fn df, {:ok, acc} ->
        case Map.get(provided, df.name) do
          nil ->
            {:halt, err(span, "missing field '#{df.name}' in '#{owner}'")}

          expr ->
            case lower_expr(env, expr, df.ty) do
              {:ok, {ftm, _}} -> {:cont, {:ok, [ftm | acc]}}
              {:error, _} = e -> {:halt, e}
            end
        end
      end)
      |> case do
        {:ok, list} -> {:ok, Enum.reverse(list)}
        err -> err
      end
    end
  end

  defp collect_unique_field_exprs(fields, decl_map, owner) do
    Enum.reduce_while(fields, {:ok, %{}}, fn {fname, expr, fspan}, {:ok, acc} ->
      cond do
        not Map.has_key?(decl_map, fname) ->
          {:halt, err(fspan, "'#{owner}' has no field '#{fname}'")}

        Map.has_key?(acc, fname) ->
          {:halt, err(fspan, "duplicate field '#{fname}' in '#{owner}'")}

        true ->
          {:cont, {:ok, Map.put(acc, fname, expr)}}
      end
    end)
  end

  defp check_args(env, args, param_tys, callee, span) do
    if length(args) != length(param_tys) do
      err(span, "'#{callee}' expects #{length(param_tys)} argument(s), got #{length(args)}")
    else
      Enum.zip(args, param_tys)
      |> Enum.reduce_while({:ok, []}, fn {arg, pty}, {:ok, acc} ->
        case lower_expr(env, arg, pty) do
          {:ok, {tm, _}} -> {:cont, {:ok, [tm | acc]}}
          {:error, _} = e -> {:halt, e}
        end
      end)
      |> case do
        {:ok, list} -> {:ok, Enum.reverse(list)}
        err -> err
      end
    end
  end

  defp lower_tuple_elems(env, elems, exp_list) do
    Enum.zip(elems, exp_list)
    |> Enum.reduce_while({:ok, []}, fn {el, exp}, {:ok, acc} ->
      case lower_expr(env, el, exp) do
        {:ok, pair} -> {:cont, {:ok, [pair | acc]}}
        {:error, _} = e -> {:halt, e}
      end
    end)
    |> case do
      {:ok, list} -> {:ok, Enum.reverse(list)}
      err -> err
    end
  end

  defp lower_int_single(env, expr, hint, span) do
    with {:ok, {tm, ty}} <- lower_expr(env, expr, hint) do
      if ty in @int_types do
        {:ok, {tm, ty}}
      else
        err(span, "expected integer type (u8, u32, u64, i64), got '#{format_ty(ty)}'")
      end
    end
  end

  defp lower_int_pair(env, lhs, rhs, hint, span) do
    cond do
      hint in @int_types ->
        with {:ok, {ltm, _}} <- lower_expr(env, lhs, hint),
             {:ok, {rtm, _}} <- lower_expr(env, rhs, hint) do
          {:ok, {ltm, rtm, hint}}
        end

      unsuffixed_int?(lhs) and not unsuffixed_int?(rhs) ->
        with {:ok, {rtm, wty}} <- lower_int_single(env, rhs, nil, span),
             {:ok, {ltm, _}} <- lower_expr(env, lhs, wty) do
          {:ok, {ltm, rtm, wty}}
        end

      true ->
        with {:ok, {ltm, wty}} <- lower_int_single(env, lhs, nil, span),
             {:ok, {rtm, _}} <- lower_expr(env, rhs, wty) do
          {:ok, {ltm, rtm, wty}}
        end
    end
  end

  defp lower_comparable_pair(env, lhs, rhs, op, span) do
    res =
      if unsuffixed_int?(lhs) and not unsuffixed_int?(rhs) do
        with {:ok, {rtm, ty}} <- lower_expr(env, rhs, nil),
             {:ok, {ltm, _}} <- lower_expr(env, lhs, ty) do
          {:ok, {ltm, rtm, ty}}
        end
      else
        with {:ok, {ltm, ty}} <- lower_expr(env, lhs, nil),
             {:ok, {rtm, _}} <- lower_expr(env, rhs, ty) do
          {:ok, {ltm, rtm, ty}}
        end
      end

    with {:ok, {_ltm, _rtm, ty} = ok_tuple} <- res do
      cond do
        ty in @int_types ->
          {:ok, ok_tuple}

        ty == :bool and op in [:eq, :ne] ->
          {:ok, ok_tuple}

        true ->
          op_str = %{eq: "==", ne: "!=", lt: "<", le: "<=", gt: ">", ge: ">="}[op]
          err(span, "comparison operator '#{op_str}' is not supported on type '#{format_ty(ty)}'")
      end
    end
  end

  defp unsuffixed_int?({:paren, inner, _}), do: unsuffixed_int?(inner)
  defp unsuffixed_int?({:int_lit, _, nil, _}), do: true
  defp unsuffixed_int?({:neg_lit, _, nil, _}), do: true
  defp unsuffixed_int?(_), do: false

  defp emit_cmp(:eq, :bool, ltm, rtm) do
    {:match,
     "match #{as_atom(ltm)} motive (λ _ → WBool)\n  | wtrue => #{arm_text(rtm)}\n  | wfalse => #{arm_text(wbool_not(rtm))}"}
  end

  defp emit_cmp(:ne, :bool, ltm, rtm) do
    {:match,
     "match #{as_atom(ltm)} motive (λ _ → WBool)\n  | wtrue => #{arm_text(wbool_not(rtm))}\n  | wfalse => #{arm_text(rtm)}"}
  end

  defp emit_cmp(:eq, _wty, ltm, rtm), do: {:expr, "eqi #{as_atom(ltm)} #{as_atom(rtm)}"}

  defp emit_cmp(:ne, _wty, ltm, rtm),
    do: wbool_not({:expr, "eqi #{as_atom(ltm)} #{as_atom(rtm)}"})

  defp emit_cmp(:lt, _wty, ltm, rtm), do: {:expr, "lti #{as_atom(ltm)} #{as_atom(rtm)}"}
  defp emit_cmp(:le, _wty, ltm, rtm), do: {:expr, "lei #{as_atom(ltm)} #{as_atom(rtm)}"}
  defp emit_cmp(:gt, _wty, ltm, rtm), do: {:expr, "lti #{as_atom(rtm)} #{as_atom(ltm)}"}
  defp emit_cmp(:ge, _wty, ltm, rtm), do: {:expr, "lei #{as_atom(rtm)} #{as_atom(ltm)}"}

  defp wbool_not(tm) do
    {:match,
     "match #{as_atom(tm)} motive (λ _ → WBool)\n  | wtrue => wfalse\n  | wfalse => wtrue"}
  end

  defp project_struct_field(env, recv_tm, s, idx, field_ty) do
    {fv, _} = Names.claim("f", env.taken)

    binders =
      s.fields
      |> Enum.with_index()
      |> Enum.map_join(" ", fn {_f, i} -> if i == idx, do: fv, else: "_" end)

    mot = muro_ty(env.ctx, field_ty)

    {:match,
     "match #{as_atom(recv_tm)} motive (λ _ → #{mot})\n  | #{s.ctor_muro} #{binders} => #{fv}"}
  end

  defp project_tuple_index(recv_tm, idx, total) do
    snds =
      Enum.reduce(0..(idx - 1)//1, recv_tm, fn _, acc ->
        {:expr, "snd #{as_atom(acc)}"}
      end)

    if idx == total - 1 do
      snds
    else
      {:expr, "fst #{as_atom(snds)}"}
    end
  end

  defp build_pair_lit([a, b]) do
    tag = if check_only?(a) or check_only?(b), do: :check_atom, else: :atom
    {tag, "(#{term_text(a)}, #{term_text(b)})"}
  end

  defp build_pair_lit([a | rest]) do
    b = build_pair_lit(rest)
    tag = if check_only?(a) or check_only?(b), do: :check_atom, else: :atom
    {tag, "(#{term_text(a)}, #{term_text(b)})"}
  end

  defp check_only?({:check, _}), do: true
  defp check_only?({:check_atom, _}), do: true
  defp check_only?(_), do: false

  # -- Integer literal typing & bounds ----------------------------------------

  defp resolve_int_lit_ty(_n, suf, expected, span) when is_binary(suf) do
    cond do
      suf == "u8" ->
        with(:ok <- expect_ty(expected, :u8, span), do: {:ok, :u8})

      suf == "u32" ->
        with(:ok <- expect_ty(expected, :u32, span), do: {:ok, :u32})

      suf == "u64" ->
        with(:ok <- expect_ty(expected, :u64, span), do: {:ok, :u64})

      suf == "i64" ->
        with(:ok <- expect_ty(expected, :i64, span), do: {:ok, :i64})

      MapSet.member?(@unsupported_int_suffixes, suf) ->
        err(span, "integer type '#{suf}' is not supported (supported: u8, u32, u64, i64)")

      true ->
        err(span, "unsupported integer literal suffix '#{suf}'")
    end
  end

  defp resolve_int_lit_ty(_n, nil, expected, _span) when expected in @int_types do
    {:ok, expected}
  end

  defp resolve_int_lit_ty(n, nil, nil, span) do
    err(
      span,
      "cannot infer type of integer literal '#{n}'; add a suffix (u8, u32, u64, or i64) or type annotation"
    )
  end

  defp resolve_int_lit_ty(n, nil, other, span) do
    err(span, "integer literal '#{n}' does not match expected type '#{format_ty(other)}'")
  end

  defp resolve_neg_lit_ty(_n, "i64", expected, span) do
    with :ok <- expect_ty(expected, :i64, span), do: {:ok, :i64}
  end

  defp resolve_neg_lit_ty(_n, suf, _expected, span) when suf in ["u8", "u32", "u64"] do
    err(span, "cannot negate unsigned integer literal '#{suf}'")
  end

  defp resolve_neg_lit_ty(_n, suf, _expected, span) when is_binary(suf) do
    if MapSet.member?(@unsupported_int_suffixes, suf) do
      err(span, "integer type '#{suf}' is not supported (supported: u8, u32, u64, i64)")
    else
      err(span, "unsupported integer literal suffix '#{suf}'")
    end
  end

  defp resolve_neg_lit_ty(_n, nil, :i64, _span), do: {:ok, :i64}

  defp resolve_neg_lit_ty(_n, nil, ty, span) when ty in [:u8, :u32, :u64] do
    err(span, "cannot negate unsigned integer type '#{format_ty(ty)}'")
  end

  defp resolve_neg_lit_ty(n, nil, nil, span) do
    err(
      span,
      "cannot infer type of integer literal '-#{n}'; add an 'i64' suffix or type annotation"
    )
  end

  defp resolve_neg_lit_ty(n, nil, other, span) do
    err(span, "integer literal '-#{n}' does not match expected type '#{format_ty(other)}'")
  end

  defp emit_pos_int(n, ty, span) do
    with {:ok, res} <- int_pos_residue(n, ty, span) do
      {:ok, {:expr, "#{word_ctor(ty)} #{res}"}}
    end
  end

  defp emit_neg_i64(n, span) do
    with {:ok, res} <- int_neg_i64_residue(n, span) do
      {:ok, {:expr, "toI64 #{res}"}}
    end
  end

  defp int_pos_residue(n, :u8, _span) when n >= 0 and n <= @u8_max, do: {:ok, n}
  defp int_pos_residue(n, :u32, _span) when n >= 0 and n <= @u32_max, do: {:ok, n}
  defp int_pos_residue(n, :u64, _span) when n >= 0 and n <= @u64_max, do: {:ok, n}
  defp int_pos_residue(n, :i64, _span) when n >= 0 and n <= @i64_max, do: {:ok, n}

  defp int_pos_residue(n, ty, span),
    do: err(span, "integer literal '#{n}' is out of range for #{format_ty(ty)}")

  defp int_neg_i64_residue(n, _span) when n >= 0 and n <= @i64_min_abs do
    {:ok, rem(@u64_mod - n, @u64_mod)}
  end

  defp int_neg_i64_residue(n, span),
    do: err(span, "integer literal '-#{n}' is out of range for i64")

  defp word_ctor(:u8), do: "toU8"
  defp word_ctor(:u32), do: "toU32"
  defp word_ctor(:u64), do: "toU64"
  defp word_ctor(:i64), do: "toI64"

  # -- Type formatting & equality ---------------------------------------------

  defp expect_ty(nil, _actual, _span), do: :ok
  defp expect_ty(same, same, _span), do: :ok

  defp expect_ty(expected, actual, span) do
    err(span, "type mismatch: expected '#{format_ty(expected)}', got '#{format_ty(actual)}'")
  end

  defp unwrap_box({:box, inner}), do: unwrap_box(inner)
  defp unwrap_box(ty), do: ty

  defp unit_struct?(ctx, name) do
    match?(%{tag: :struct, kind: :unit}, Map.get(ctx.types, name))
  end

  defp tuple_struct?(ctx, name) do
    match?(%{tag: :struct, kind: :tuple}, Map.get(ctx.types, name))
  end

  defp muro_ty(_ctx, :bool), do: "WBool"
  defp muro_ty(_ctx, :u8), do: "U8"
  defp muro_ty(_ctx, :u32), do: "U32"
  defp muro_ty(_ctx, :u64), do: "U64"
  defp muro_ty(_ctx, :i64), do: "I64"
  defp muro_ty(_ctx, :unit), do: "Unit"
  defp muro_ty(ctx, {:box, inner}), do: muro_ty(ctx, inner)
  defp muro_ty(ctx, {:struct, name}), do: Map.fetch!(ctx.type_names, name)
  defp muro_ty(ctx, {:enum, name}), do: Map.fetch!(ctx.type_names, name)

  defp muro_ty(ctx, {:option, inner}) do
    "Opt #{muro_ty_atom(ctx, inner)}"
  end

  defp muro_ty(ctx, {:tuple, [a, b]}) do
    "#{muro_ty_atom(ctx, a)} × #{muro_ty_atom(ctx, b)}"
  end

  defp muro_ty(ctx, {:tuple, [a | rest]}) do
    "#{muro_ty_atom(ctx, a)} × (#{muro_ty(ctx, {:tuple, rest})})"
  end

  defp muro_ty_atom(ctx, {:box, inner}), do: muro_ty_atom(ctx, inner)
  defp muro_ty_atom(ctx, {:tuple, _} = t), do: "(#{muro_ty(ctx, t)})"
  defp muro_ty_atom(ctx, {:option, _} = t), do: "(#{muro_ty(ctx, t)})"
  defp muro_ty_atom(ctx, ty), do: muro_ty(ctx, ty)

  defp format_ty(:bool), do: "bool"
  defp format_ty(:u8), do: "u8"
  defp format_ty(:u32), do: "u32"
  defp format_ty(:u64), do: "u64"
  defp format_ty(:i64), do: "i64"
  defp format_ty(:unit), do: "()"
  defp format_ty({:struct, name}), do: name
  defp format_ty({:enum, name}), do: name
  defp format_ty({:box, inner}), do: "Box<#{format_ty(inner)}>"
  defp format_ty({:option, inner}), do: "Option<#{format_ty(inner)}>"
  defp format_ty({:tuple, tys}), do: "(#{Enum.map_join(tys, ", ", &format_ty/1)})"

  # -- Muro term formatting helpers -------------------------------------------

  defp apply_term(head, []), do: {:atom, head}

  defp apply_term(head, args) do
    {:expr, head <> " " <> Enum.map_join(args, " ", &as_atom/1)}
  end

  # Non-nullary data constructors require a checking position in Muro.
  defp apply_ctor(head, []), do: {:atom, head}

  defp apply_ctor(head, args) do
    {:check, head <> " " <> Enum.map_join(args, " ", &as_atom/1)}
  end

  defp ensure_infer({:check, text}, ctx, ty, taken) do
    {rv, _} = Names.claim("r", taken)
    {:atom, "((λ (+ #{rv} : #{muro_ty(ctx, ty)}) → #{rv}) (#{text}))"}
  end

  defp ensure_infer({:check_atom, text}, ctx, ty, taken) do
    {rv, _} = Names.claim("r", taken)
    {:atom, "((λ (+ #{rv} : #{muro_ty(ctx, ty)}) → #{rv}) #{text})"}
  end

  defp ensure_infer(tm, _ctx, _ty, _taken), do: tm

  defp term_text({_tag, text}), do: text

  defp as_atom({:atom, text}), do: text
  defp as_atom({:check_atom, text}), do: text
  defp as_atom({:check, "wnone"}), do: "wnone"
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
