defmodule Muro.Emit.Gfold2 do
  @moduledoc """
  Recognize and lower `gfold2` runs from `std:gpu.muro` into a
  backend-neutral scalar IR for CPU backends.

  `gfold2` is an all-pairs sequential fold over two `Vec F32 n` vectors:
  each output lane `i` starts at `zero` and applies
  `step(xs[i], ys[i], xs[j], ys[j], acc)` for `j` from `0` through `n - 1`
  in that exact order.

  Each matched run produces a plan whose scalar expressions (`zero` and
  `step`) are alpha-renamed into unique integer variable identifiers,
  eliminating any variable shadowing or capture across curried applied
  lambdas, pair `let` bindings, and inlined non-recursive helper
  definitions. CPU backends lower the plan to a plain nested loop over
  their existing `Vec` representation and F32 helpers matching `Muro.F32`.
  """

  alias Muro.{Emit, Grade, Word}

  @backends [:c, :rust, :zig, :js, :go, :elixir]
  @library_defs MapSet.new([
                  "gfold2",
                  "gfold2-row",
                  "gfold2-acc",
                  "gfold2u32",
                  "gfold2u32-row",
                  "gfold2u32-acc"
                ])
  @word_kinds [:u8, :u32, :u64, :i64]
  @scalar_kinds [:f32, :wbool, :u8, :u32, :u64, :i64]
  @f32_un [:fneg, :frsqrt]
  @f32_bin [:fadd, :fsub, :fmul, :fdiv, :fmin, :fmax]
  @f32_cmp [:flt, :fle]
  @word_bin [:add, :sub, :mul, :and, :or, :xor]
  @word_cmp [:eq, :lt, :le]

  @doc "True when `kind` lowers `gfold2` runs to nested loops."
  def supported?(kind) when is_atom(kind), do: kind in @backends
  def supported?(_), do: false

  @doc "The list of CPU backends that lower `gfold2`."
  def backends, do: @backends

  @doc """
  Map from source run name to lowered `gfold2` plan for every recognized
  `gfold2` run in `book`. Returns `%{}` when `book` does not import
  `std:gpu.muro`'s `gfold2` or has no matching call.
  """
  def plans(book) when is_list(book) do
    defs = Map.new(Emit.run_defs(book), &{&1.name, &1})

    if has_std_gfold2?(defs) do
      specs = Muro.IR.spec_defs(book)

      Enum.reduce(Emit.run_defs(book), %{}, fn d, acc ->
        case match_def(d, defs, specs) do
          {:ok, plan} -> Map.put(acc, d.name, plan)
          :none -> acc
        end
      end)
    else
      %{}
    end
  end

  @doc """
  Match one run definition `d` against `defs` and `specs`.
  Returns `{:ok, plan}` or `:none`.
  """
  def match_def(%{name: name} = d, defs, specs \\ %{})
      when is_binary(name) and is_map(defs) and is_map(specs) do
    if MapSet.member?(@library_defs, name) or not has_std_gfold2?(defs) do
      :none
    else
      case peel_run(d.type, d.body, specs) do
        {:ok, params, binders, env, {:vec, elem}, body} when elem in [:f32, :u32] ->
          compile_gfold2(d, params, binders, env, elem, body, defs, specs)

        _ ->
          :none
      end
    end
  end

  @doc """
  Run names exempt from `Muro.Emit.F32Refuse` on backends that lower
  `gfold2`: every recognized `gfold2` run, plus any `run internal` helper
  inlined into a `gfold2` run that no non-`gfold2` run references.
  """
  def exempt_names(book) when is_list(book) do
    plans = plans(book)

    if map_size(plans) == 0 do
      MapSet.new()
    else
      gfold_names = MapSet.new(Map.keys(plans))
      MapSet.union(gfold_names, internal_only_helpers(book, plans))
    end
  end

  @doc """
  `run internal` helpers inlined into `plans` that are not reachable from
  any non-`gfold2` run in `book`.
  """
  def internal_only_helpers(book, plans) when is_list(book) and is_map(plans) do
    if map_size(plans) == 0 do
      MapSet.new()
    else
      gfold_names = MapSet.new(Map.keys(plans))

      inlined =
        plans
        |> Map.values()
        |> Enum.reduce(MapSet.new(), &MapSet.union(&2, &1.inlined_defs))

      runs_by_name = Map.new(Emit.run_defs(book), &{&1.name, &1})

      internal_candidates =
        inlined
        |> Enum.filter(fn name ->
          case Map.get(runs_by_name, name) do
            %{export: false} -> not MapSet.member?(gfold_names, name)
            _ -> false
          end
        end)
        |> MapSet.new()

      if MapSet.size(internal_candidates) == 0 do
        MapSet.new()
      else
        roots =
          book
          |> Emit.run_defs()
          |> Enum.reject(fn d ->
            MapSet.member?(gfold_names, d.name) or MapSet.member?(internal_candidates, d.name)
          end)
          |> Enum.map(& &1.name)

        reached = reachable_from(roots, runs_by_name, gfold_names)
        MapSet.difference(internal_candidates, reached)
      end
    end
  end

  @doc """
  Filter `book` when `plans` is non-empty so non-closure CPU backends do
  not choke on unreachable imported `std:gpu.muro` higher-order runs
  (`vlookup`, `gmap`, `gzip`, `gfold2-acc`, `gfold2-row`, `add32`, ...),
  and drop `run internal` F32 helpers that were only inlined into `gfold2`.

  When `drop_unused_gpu_imports: false` (closure backends such as JS),
  all `std:gpu.muro` runs are kept and only internal-only inlined F32
  helpers are dropped.
  """
  def filter_book(book, plans, opts \\ []) when is_list(book) and is_map(plans) do
    if map_size(plans) == 0 do
      book
    else
      drop_gpu? = Keyword.get(opts, :drop_unused_gpu_imports, true)
      gfold_names = MapSet.new(Map.keys(plans))
      drop_internal = internal_only_helpers(book, plans)

      filtered =
        if not drop_gpu? do
          Enum.reject(book, fn d ->
            Map.get(d, :mode) == :run and MapSet.member?(drop_internal, d.name)
          end)
        else
          runs_by_name = Map.new(Emit.run_defs(book), &{&1.name, &1})

          non_gpu_roots =
            book
            |> Emit.run_defs()
            |> Enum.reject(fn d ->
              std_gpu_file?(Map.get(d, :file)) or
                MapSet.member?(gfold_names, d.name) or
                MapSet.member?(drop_internal, d.name)
            end)
            |> Enum.map(& &1.name)

          keep_runs =
            non_gpu_roots
            |> reachable_from(runs_by_name, gfold_names)
            |> MapSet.union(gfold_names)
            |> MapSet.difference(drop_internal)

          Enum.filter(book, fn d ->
            if Map.get(d, :kind, :def) not in [:data, :axiom] and Map.get(d, :mode) == :run do
              MapSet.member?(keep_runs, d.name)
            else
              true
            end
          end)
        end

      normalize_gfold2_data_fields(filtered)
    end
  end

  @doc """
  Drop unreachable imported F32 type-only runs from `std:gpu.muro`
  (such as `gfold2`, `gfold2-row`, `gfold2-acc`, `ggatherf`) while
  keeping entry-file runs and any imported run reachable from them.
  """
  def drop_unreachable_std_gpu_f32(book) when is_list(book) do
    entry = Enum.find_value(book, &Map.get(&1, :file))
    runs_by_name = Map.new(Emit.run_defs(book), &{&1.name, &1})

    candidates =
      book
      |> Emit.run_defs()
      |> Enum.filter(fn d ->
        file = Map.get(d, :file)

        is_binary(file) and file != entry and std_gpu_file?(file) and
          mentions_f32_type?(d) and Emit.F32Refuse.note(d) == nil
      end)
      |> MapSet.new(& &1.name)

    if MapSet.size(candidates) == 0 do
      book
    else
      roots =
        book
        |> Emit.run_defs()
        |> Enum.reject(&MapSet.member?(candidates, &1.name))
        |> Enum.map(& &1.name)

      reached = reachable_from(roots, runs_by_name, MapSet.new())
      drop = MapSet.difference(candidates, reached)

      Enum.reject(book, fn d ->
        Map.get(d, :kind, :def) not in [:data, :axiom] and
          Map.get(d, :mode) == :run and
          MapSet.member?(drop, d.name)
      end)
    end
  end

  defp mentions_f32_type?(d) do
    has_f32_type?(Map.get(d, :type)) or has_f32_type?(Map.get(d, :body))
  end

  defp has_f32_type?(:f32ty), do: true
  defp has_f32_type?(t) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.any?(&has_f32_type?/1)
  defp has_f32_type?(t) when is_list(t), do: Enum.any?(t, &has_f32_type?/1)
  defp has_f32_type?(_), do: false

  # Resolve the exact gfold2 non-F32 scalar and Vec F32 spec-alias subset
  # inside data constructor field types so C, Rust, Zig, Go, and Muro.IR
  # agree on every constructor field layout when gfold2 runs are present.
  defp normalize_gfold2_data_fields(book) do
    all_specs = Muro.IR.spec_defs(book)

    if map_size(all_specs) == 0 do
      book
    else
      data_names =
        Enum.reduce(book, MapSet.new(), fn d, acc ->
          if Map.get(d, :kind) == :data and is_binary(Map.get(d, :name)),
            do: MapSet.put(acc, d.name),
            else: acc
        end)

      Enum.map(book, fn
        %{kind: :data, ctors: ctors} = d when is_list(ctors) ->
          base_env =
            Enum.reduce(Map.get(d, :params, []), %{}, fn
              {_q, x, _a}, acc when is_binary(x) -> Map.put(acc, x, :opaque)
              _, acc -> acc
            end)

          ctors =
            Enum.map(ctors, fn c ->
              %{c | type: rewrite_ctor_type(c.type, book, data_names, all_specs, base_env)}
            end)

          %{d | ctors: ctors}

        other ->
          other
      end)
    end
  end

  defp rewrite_ctor_type({:pi, q, a, x, b}, book, data_names, all_specs, env) do
    next_env = if is_binary(x), do: Map.put(env, x, :opaque), else: env

    if Muro.IR.erased_qty?(q) do
      {:pi, q, a, x, rewrite_ctor_type(b, book, data_names, all_specs, next_env)}
    else
      {:pi, q, rewrite_field_ty(a, book, data_names, all_specs, env), x,
       rewrite_ctor_type(b, book, data_names, all_specs, next_env)}
    end
  end

  defp rewrite_ctor_type({:ann, t, ann}, book, data_names, all_specs, env) do
    {:ann, rewrite_ctor_type(t, book, data_names, all_specs, env), ann}
  end

  defp rewrite_ctor_type(ty, _book, _data_names, _all_specs, _env), do: ty

  defp rewrite_field_ty({:ann, t, ann}, book, data_names, all_specs, env) do
    {:ann, rewrite_field_ty(t, book, data_names, all_specs, env), ann}
  end

  defp rewrite_field_ty({:rwt, a, b, c, t}, book, data_names, all_specs, env) do
    {:rwt, a, b, c, rewrite_field_ty(t, book, data_names, all_specs, env)}
  end

  defp rewrite_field_ty({:rwt, a, b, t}, book, data_names, all_specs, env) do
    {:rwt, a, b, rewrite_field_ty(t, book, data_names, all_specs, env)}
  end

  defp rewrite_field_ty({:prod, a, b}, book, data_names, all_specs, env) do
    {:prod, rewrite_field_ty(a, book, data_names, all_specs, env),
     rewrite_field_ty(b, book, data_names, all_specs, env)}
  end

  defp rewrite_field_ty({:word, :opt, [a]}, book, data_names, all_specs, env) do
    {:word, :opt, [rewrite_field_ty(a, book, data_names, all_specs, env)]}
  end

  defp rewrite_field_ty({:stream, a}, book, data_names, all_specs, env) do
    {:stream, rewrite_field_ty(a, book, data_names, all_specs, env)}
  end

  defp rewrite_field_ty({:nu, x, {:prod, a, {:var, x}}}, book, data_names, all_specs, env) do
    next_env = if is_binary(x), do: Map.put(env, x, :opaque), else: env
    {:nu, x, {:prod, rewrite_field_ty(a, book, data_names, all_specs, next_env), {:var, x}}}
  end

  defp rewrite_field_ty({:pi, q, a, x, b}, book, data_names, all_specs, env) do
    next_env = if is_binary(x), do: Map.put(env, x, :opaque), else: env

    if Muro.IR.erased_qty?(q) do
      {:pi, q, a, x, rewrite_field_ty(b, book, data_names, all_specs, next_env)}
    else
      {:pi, q, rewrite_field_ty(a, book, data_names, all_specs, env), x,
       rewrite_field_ty(b, book, data_names, all_specs, next_env)}
    end
  end

  defp rewrite_field_ty({tag, name} = ty, book, _data_names, all_specs, env)
       when tag in [:var, :def] do
    if not Map.has_key?(env, name) and Map.has_key?(all_specs, name) do
      case Muro.IR.gfold2_alias_ast(ty, book, all_specs, env) do
        {:ok, ast} -> ast
        :none -> ty
      end
    else
      ty
    end
  end

  defp rewrite_field_ty({:app, _, _} = ty, book, data_names, all_specs, env) do
    {head, args} = collect_apps(ty, [])

    case head do
      {tag, name} when tag in [:var, :def] ->
        cond do
          Map.has_key?(env, name) ->
            ty

          MapSet.member?(data_names, name) ->
            args2 = Enum.map(args, &rewrite_data_arg_ty(&1, book, data_names, all_specs, env))
            Enum.reduce(args2, head, fn a, acc -> {:app, acc, a} end)

          Map.has_key?(all_specs, name) ->
            case Muro.IR.gfold2_alias_ast(ty, book, all_specs, env) do
              {:ok, ast} -> ast
              :none -> ty
            end

          true ->
            ty
        end

      {:lam, _, _, _, _} ->
        case Muro.IR.gfold2_alias_ast(ty, book, all_specs, env) do
          {:ok, ast} -> ast
          :none -> ty
        end

      _ ->
        ty
    end
  end

  defp rewrite_field_ty(ty, _book, _data_names, _all_specs, _env), do: ty

  defp rewrite_data_arg_ty(arg, book, data_names, all_specs, env) do
    cond do
      Muro.IR.whnf_is_f32?(arg, env, all_specs) ->
        :f32ty

      Muro.IR.whnf_is_u32?(arg, env, all_specs) ->
        {:word, {:ty, :u32}, []}

      true ->
        rewrite_field_ty(arg, book, data_names, all_specs, env)
    end
  end

  @doc "Convert a `Gfold2` parameter layout into its `Muro.IR` layout."
  def ir_layout({:vec, elem}, true) when elem in [:f32, :u32], do: {:data, "Vec", [elem, :opaque]}
  def ir_layout({:vec, elem}, false) when elem in [:f32, :u32], do: {:data, "Vec"}
  def ir_layout(lay, _closures), do: lay

  @doc """
  Unfolded Π telescope AST for a matched `gfold2` plan. Used at call
  sites and metadata passes when the source definition's declared type
  is a `spec` Π alias.
  """
  def plan_type(%{binders: binders} = plan) when is_list(binders) do
    ret = plan_lay_ast({:vec, Map.get(plan, :elem, :f32)})

    binders
    |> Enum.with_index()
    |> Enum.reverse()
    |> Enum.reduce(ret, fn
      {{:erased, _name}, _idx}, acc ->
        {:pi, :erased, :unit, "_", acc}

      {{:live, grade, name, lay}, idx}, acc ->
        safe = if is_binary(name) and name != "Vec", do: name, else: "muro__p#{idx}"
        {:pi, grade, plan_lay_ast(lay), safe, acc}
    end)
  end

  @doc """
  Replace each matched `gfold2` run's declared type in `book` with its
  unfolded Π telescope (`plan_type/1`) so call-site lowering, arity
  checks, and outlines agree with the lowered function signature.
  """
  def unfold_plan_types(book, plans) when is_list(book) and is_map(plans) do
    if map_size(plans) == 0 do
      book
    else
      Enum.map(book, fn d ->
        if Map.get(d, :kind, :def) not in [:data, :axiom] and Map.get(d, :mode) == :run do
          case Map.fetch(plans, d.name) do
            {:ok, plan} -> %{d | type: plan_type(plan)}
            :error -> d
          end
        else
          d
        end
      end)
    end
  end

  defp plan_lay_ast(:f32), do: :f32ty
  defp plan_lay_ast(:nat), do: :nat
  defp plan_lay_ast(k) when k in [:u8, :u32, :u64], do: {:word, {:ty, k}, []}
  defp plan_lay_ast(:i64), do: :i64
  defp plan_lay_ast(:wbool), do: {:word, :bool, []}
  defp plan_lay_ast({:vec, :f32}), do: {:app, {:app, {:var, "Vec"}, :f32ty}, :ze}

  defp plan_lay_ast({:vec, :u32}),
    do: {:app, {:app, {:var, "Vec"}, {:word, {:ty, :u32}, []}}, :ze}

  @doc "Bit width of a Muro machine word kind."
  def word_width(:u8), do: 8
  def word_width(:u32), do: 32
  def word_width(:u64), do: 64
  def word_width(:i64), do: 64

  @doc "True when any elaborated function in `funs` has a `{:gfold2, _}` body."
  def any_in_funs?(funs) when is_list(funs) do
    Enum.any?(funs, &match?(%{body: {:gfold2, _}}, &1))
  end

  @doc "True when `plan` uses F32 values or operators."
  def plan_uses_f32?(plan) when is_map(plan) do
    Map.get(plan, :elem, :f32) == :f32 or
      MapSet.size(Map.get(plan, :f32_ops, MapSet.new())) > 0 or
      Enum.any?(Map.get(plan, :params, []), &(&1.lay in [:f32, {:vec, :f32}]))
  end

  @doc "True when any `{:gfold2, plan}` function in `funs` uses F32."
  def any_f32_in_funs?(funs) when is_list(funs) do
    Enum.any?(funs, fn
      %{body: {:gfold2, plan}} -> plan_uses_f32?(plan)
      _ -> false
    end)
  end

  @doc "True when any `{:gfold2, plan}` function in `funs` has `:u32` vector elements."
  def any_u32_in_funs?(funs) when is_list(funs) do
    Enum.any?(funs, fn
      %{body: {:gfold2, plan}} -> Map.get(plan, :elem, :f32) == :u32
      _ -> false
    end)
  end

  @doc "Union of `:f32_ops` across all `{:gfold2, plan}` functions in `funs`."
  def ops_in_funs(funs) when is_list(funs) do
    Enum.reduce(funs, MapSet.new(), fn
      %{body: {:gfold2, plan}}, acc -> MapSet.union(acc, plan.f32_ops)
      _, acc -> acc
    end)
  end

  @doc "Set of variable IDs referenced in a compiled scalar expression."
  def used_ids(expr), do: collect_used_ids(expr, MapSet.new())

  @doc "Set of parameter IDs used by a `gfold2` plan."
  def used_param_ids(plan) when is_map(plan) do
    MapSet.new([plan.xs_idx, plan.ys_idx])
    |> MapSet.union(used_ids(plan.zero))
    |> MapSet.union(used_ids(plan.step))
  end

  @doc "Set of source parameter names used by a `gfold2` plan."
  def used_param_names(plan) when is_map(plan) do
    used = used_param_ids(plan)

    plan.params
    |> Enum.filter(&MapSet.member?(used, &1.id))
    |> MapSet.new(& &1.name)
  end

  defp collect_used_ids({:var, id, _ty}, acc), do: MapSet.put(acc, id)
  defp collect_used_ids({:fop1, _, a}, acc), do: collect_used_ids(a, acc)
  defp collect_used_ids({:fop2, _, a, b}, acc), do: collect_used_ids(b, collect_used_ids(a, acc))
  defp collect_used_ids({:fcmp, _, a, b}, acc), do: collect_used_ids(b, collect_used_ids(a, acc))
  defp collect_used_ids({:wop1, _, _, a}, acc), do: collect_used_ids(a, acc)

  defp collect_used_ids({:wop2, _, _, a, b}, acc),
    do: collect_used_ids(b, collect_used_ids(a, acc))

  defp collect_used_ids({:wcmp, _, _, a, b}, acc),
    do: collect_used_ids(b, collect_used_ids(a, acc))

  defp collect_used_ids({:wshift, k, op, a, amt}, acc) do
    if amt < word_width(k) or (op == :shr and k == :i64) do
      collect_used_ids(a, acc)
    else
      acc
    end
  end

  defp collect_used_ids({:if, c, t, f, _}, acc) do
    acc
    |> then(&collect_used_ids(c, &1))
    |> then(&collect_used_ids(t, &1))
    |> then(&collect_used_ids(f, &1))
  end

  defp collect_used_ids({:let, id, _ty, rhs, body}, acc) do
    body_used = collect_used_ids(body, MapSet.new())

    if MapSet.member?(body_used, id) do
      collect_used_ids(rhs, MapSet.union(acc, MapSet.delete(body_used, id)))
    else
      MapSet.union(acc, body_used)
    end
  end

  defp collect_used_ids(_, acc), do: acc

  # --------------------------------------------------------------------
  # Detection helpers
  # --------------------------------------------------------------------

  defp has_std_gfold2?(defs) do
    case Map.get(defs, "gfold2") do
      %{file: file} -> std_gpu_file?(file)
      _ -> false
    end
  end

  defp std_gpu_file?("std:gpu.muro"), do: true

  defp std_gpu_file?(file) when is_binary(file) do
    String.ends_with?(file, "/std/gpu.muro") or file == "std/gpu.muro"
  end

  defp std_gpu_file?(_), do: false

  defp reachable_from(roots, runs_by_name, stop_names) do
    walk_reach(roots, MapSet.new(roots), runs_by_name, stop_names)
  end

  defp walk_reach([], seen, _runs_by_name, _stop_names), do: seen

  defp walk_reach([name | rest], seen, runs_by_name, stop_names) do
    if MapSet.member?(stop_names, name) do
      walk_reach(rest, seen, runs_by_name, stop_names)
    else
      case Map.get(runs_by_name, name) do
        nil ->
          walk_reach(rest, seen, runs_by_name, stop_names)

        decl ->
          {queue, seen} =
            Enum.reduce(Emit.F32Refuse.refs(decl), {rest, seen}, fn ref, {q, s} ->
              if Map.has_key?(runs_by_name, ref) and not MapSet.member?(s, ref) do
                {[ref | q], MapSet.put(s, ref)}
              else
                {q, s}
              end
            end)

          walk_reach(queue, seen, runs_by_name, stop_names)
      end
    end
  end

  # --------------------------------------------------------------------
  # Run telescope peeling
  # --------------------------------------------------------------------

  defp peel_run(ty, body, all_specs) do
    peel_run(ty, %{}, unwrap(body), all_specs, [], [], %{}, 0)
  end

  defp peel_run(ty, ty_env, body, all_specs, params, binders, env, idx) do
    case {Muro.IR.whnf_spec(ty, ty_env, all_specs), body} do
      {{:head, {:pi, q, dom, x, cod}, pi_env, [], _seen, _fuel}, {:lam, _lq, _lty, lname, lbody}} ->
        kq = Grade.kernel_qty(q)
        next_ty_env = if is_binary(x), do: Map.put(pi_env, x, :opaque), else: pi_env

        if kq == :erased do
          peel_run(
            cod,
            next_ty_env,
            unwrap(lbody),
            all_specs,
            params,
            [{:erased, lname} | binders],
            Map.delete(env, lname),
            idx
          )
        else
          case param_lay(dom, pi_env, all_specs) do
            {:ok, lay} ->
              entry = %{id: idx, name: lname, lay: lay, grade: kq}
              env = Map.put(env, lname, {:param, idx, lay})

              peel_run(
                cod,
                next_ty_env,
                unwrap(lbody),
                all_specs,
                [entry | params],
                [{:live, kq, lname, lay} | binders],
                env,
                idx + 1
              )

            :error ->
              :error
          end
        end

      _ ->
        case param_lay(ty, ty_env, all_specs) do
          {:ok, ret_lay} -> {:ok, Enum.reverse(params), Enum.reverse(binders), env, ret_lay, body}
          :error -> :error
        end
    end
  end

  defp param_lay(ty, ty_env, all_specs) do
    case Muro.IR.whnf_spec(ty, ty_env, all_specs) do
      {:head, :f32ty, _env, [], _seen, _fuel} ->
        {:ok, :f32}

      {:head, {:word, {:ty, k}, []}, _env, [], _seen, _fuel} when k in [:u8, :u32, :u64] ->
        {:ok, k}

      {:head, :i64, _env, [], _seen, _fuel} ->
        {:ok, :i64}

      {:head, {:word, :bool, []}, _env, [], _seen, _fuel} ->
        {:ok, :wbool}

      {:head, :nat, _env, [], _seen, _fuel} ->
        {:ok, :nat}

      {:free, "Vec", [{elem_t, elem_env, elem_seen}, _len], _seen, rem_fuel} ->
        cond do
          Muro.IR.whnf_is_f32?(elem_t, elem_env, all_specs, elem_seen, rem_fuel) ->
            {:ok, {:vec, :f32}}

          Muro.IR.whnf_is_u32?(elem_t, elem_env, all_specs, elem_seen, rem_fuel) ->
            {:ok, {:vec, :u32}}

          true ->
            :error
        end

      _ ->
        :error
    end
  end

  # --------------------------------------------------------------------
  # gfold2 body compilation into alpha-renamed scalar IR
  # --------------------------------------------------------------------

  defp compile_gfold2(d, params, binders, env, elem, body, defs, specs)
       when elem in [:f32, :u32] do
    expected_comb = if elem == :f32, do: "gfold2", else: "gfold2u32"

    case spine(body) do
      {^expected_comb, [_n, xs_tm, ys_tm, step_tm, zero_tm]} ->
        with {:ok, xs_idx} <- vec_param_idx(xs_tm, env, elem),
             {:ok, ys_idx} <- vec_param_idx(ys_tm, env, elem),
             {:ok, xi, yi, xj, yj, acc, step_body, step_env, step_inlined} <-
               extract_step(step_tm, env, defs, [d.name]) do
          next_id = length(params)
          xi_id = next_id
          yi_id = next_id + 1
          xj_id = next_id + 2
          yj_id = next_id + 3
          acc_id = next_id + 4

          st0 = %{
            next_id: next_id + 5,
            defs: defs,
            specs: specs,
            stack: [d.name],
            inlined: step_inlined,
            f32_ops: MapSet.new(),
            word_kinds: if(elem == :u32, do: MapSet.new([:u32]), else: MapSet.new())
          }

          step_env =
            step_env
            |> Map.put(xi, {:local, xi_id, elem})
            |> Map.put(yi, {:local, yi_id, elem})
            |> Map.put(xj, {:local, xj_id, elem})
            |> Map.put(yj, {:local, yj_id, elem})
            |> Map.put(acc, {:local, acc_id, elem})

          with {:ok, zero_ir, ^elem, st1} <- compile_expr(zero_tm, env, st0),
               {:ok, step_ir, ^elem, st2} <- compile_expr(step_body, step_env, st1) do
            {:ok,
             %{
               name: d.name,
               elem: elem,
               export: Map.get(d, :export, true),
               params: params,
               binders: binders,
               xs_idx: xs_idx,
               ys_idx: ys_idx,
               xi_id: xi_id,
               yi_id: yi_id,
               xj_id: xj_id,
               yj_id: yj_id,
               acc_id: acc_id,
               zero: zero_ir,
               step: step_ir,
               f32_ops: st2.f32_ops,
               word_kinds: st2.word_kinds,
               inlined_defs: st2.inlined
             }}
          else
            _ -> :none
          end
        else
          _ -> :none
        end

      _ ->
        :none
    end
  end

  defp vec_param_idx(tm, env, elem) do
    case unwrap(tm) do
      {:var, name} ->
        case Map.get(env, name) do
          {:param, idx, {:vec, ^elem}} -> {:ok, idx}
          _ -> :error
        end

      _ ->
        :error
    end
  end

  defp extract_step(tm, env, defs, stack) do
    case unwrap(tm) do
      {:lam, _, _, xi,
       {:lam, _, _, yi, {:lam, _, _, xj, {:lam, _, _, yj, {:lam, _, _, acc, body}}}}} ->
        {:ok, xi, yi, xj, yj, acc, body, env, MapSet.new()}

      {:var, name} ->
        extract_named_step(name, env, defs, stack)

      {:def, name} ->
        extract_named_step(name, env, defs, stack)

      _ ->
        :error
    end
  end

  defp extract_named_step(name, env, defs, stack) do
    cond do
      Map.has_key?(env, name) ->
        :error

      name in stack ->
        :error

      not Map.has_key?(defs, name) ->
        :error

      true ->
        case extract_step(defs[name].body, %{}, defs, [name | stack]) do
          {:ok, xi, yi, xj, yj, acc, body, body_env, inlined} ->
            {:ok, xi, yi, xj, yj, acc, body, body_env, MapSet.put(inlined, name)}

          :error ->
            :error
        end
    end
  end

  # --------------------------------------------------------------------
  # Scalar expression compiler (capture-avoiding, alpha-renamed)
  # --------------------------------------------------------------------

  defp compile_expr(term, env, st) do
    case unwrap(term) do
      {:var, name} ->
        case Map.get(env, name) do
          {:param, id, ty} when ty in @scalar_kinds ->
            {:ok, {:var, id, ty}, ty, note_word(st, ty)}

          {:local, id, ty} when ty in @scalar_kinds ->
            {:ok, {:var, id, ty}, ty, note_word(st, ty)}

          nil ->
            inline_def(name, [], env, st)

          _ ->
            :error
        end

      {:def, name} ->
        inline_def(name, [], env, st)

      {:f32, {:flit, bits}, []} when is_integer(bits) and bits >= 0 ->
        {:ok, {:flit, bits}, :f32, note_f32(st, :flit)}

      {:f32, op, [x]} when op in @f32_un ->
        with {:ok, xr, :f32, st1} <- compile_expr(x, env, st) do
          {:ok, {:fop1, op, xr}, :f32, note_f32(st1, op)}
        else
          _ -> :error
        end

      {:f32, op, [x, y]} when op in @f32_bin ->
        with {:ok, xr, :f32, st1} <- compile_expr(x, env, st),
             {:ok, yr, :f32, st2} <- compile_expr(y, env, st1) do
          {:ok, {:fop2, op, xr, yr}, :f32, note_f32(st2, op)}
        else
          _ -> :error
        end

      {:f32, op, [x, y]} when op in @f32_cmp ->
        with {:ok, xr, :f32, st1} <- compile_expr(x, env, st),
             {:ok, yr, :f32, st2} <- compile_expr(y, env, st1) do
          {:ok, {:fcmp, op, xr, yr}, :wbool, note_f32(st2, op)}
        else
          _ -> :error
        end

      {:word, true, []} ->
        {:ok, {:wbool, true}, :wbool, st}

      {:word, false, []} ->
        {:ok, {:wbool, false}, :wbool, st}

      {:word, {:lit, k, n}, []} when k in @word_kinds and is_integer(n) ->
        {:ok, {:wlit, k, Word.residue(k, n)}, k, note_word(st, k)}

      {:word, {:of, k}, [n]} when k in @word_kinds ->
        case nat_lit(n) do
          {:ok, v} -> {:ok, {:wlit, k, Word.residue(k, v)}, k, note_word(st, k)}
          :error -> :error
        end

      {:word, :not, [x]} ->
        with {:ok, xr, k, st1} <- compile_expr(x, env, st),
             true <- k in @word_kinds do
          {:ok, {:wop1, k, :not, xr}, k, note_word(st1, k)}
        else
          _ -> :error
        end

      {:word, op, [x, y]} when op in @word_bin ->
        with {:ok, xr, kx, st1} <- compile_expr(x, env, st),
             {:ok, yr, ky, st2} <- compile_expr(y, env, st1),
             true <- kx == ky and kx in @word_kinds do
          {:ok, {:wop2, kx, op, xr, yr}, kx, note_word(st2, kx)}
        else
          _ -> :error
        end

      {:word, op, [x, y]} when op in @word_cmp ->
        with {:ok, xr, kx, st1} <- compile_expr(x, env, st),
             {:ok, yr, ky, st2} <- compile_expr(y, env, st1),
             true <- kx == ky and kx in @word_kinds do
          {:ok, {:wcmp, kx, op, xr, yr}, :wbool, note_word(st2, kx)}
        else
          _ -> :error
        end

      {:word, op, [x, n]} when op in [:shl, :shr] ->
        with {:ok, xr, k, st1} <- compile_expr(x, env, st),
             true <- k in @word_kinds,
             {:ok, amt} <- nat_lit(n) do
          {:ok, {:wshift, k, op, xr, amt}, k, note_word(st1, k)}
        else
          _ -> :error
        end

      {:mwbool, scrut, _mv, _mot, branches} ->
        with {:ok, sr, :wbool, st1} <- compile_expr(scrut, env, st),
             {:ok, tr, tt, st2} <- compile_wbool_branch(branches, "wtrue", env, st1),
             {:ok, fr, ft, st3} <- compile_wbool_branch(branches, "wfalse", env, st2),
             true <- tt == ft do
          {:ok, {:if, sr, tr, fr, tt}, tt, st3}
        else
          _ -> :error
        end

      {:letp, scrut, px, py, body} ->
        case unwrap(scrut) do
          {:pair, a, b} ->
            with {:ok, ar, ta, st1} <- compile_expr(a, env, st),
                 {:ok, br, tb, st2} <- compile_expr(b, env, st1) do
              {id_x, st3} = fresh_id(st2)
              {id_y, st4} = fresh_id(st3)

              env2 =
                env
                |> Map.put(px, {:local, id_x, ta})
                |> Map.put(py, {:local, id_y, tb})

              with {:ok, body_r, tbod, st5} <- compile_expr(body, env2, st4) do
                {:ok, {:let, id_x, ta, ar, {:let, id_y, tb, br, body_r}}, tbod, st5}
              end
            end

          _ ->
            :error
        end

      {:app, _, _} = app ->
        compile_app(app, env, st)

      _ ->
        :error
    end
  end

  defp compile_wbool_branch(branches, ctor, env, st) do
    case Enum.find(branches, fn {c, _, _} -> c == ctor end) do
      {_, [], body} -> compile_expr(body, env, st)
      _ -> :error
    end
  end

  defp compile_app(app, env, st) do
    {head, args} = collect_apps(app, [])

    case unwrap(head) do
      {:lam, _, _, _, _} = lam ->
        compile_applied_lam(lam, args, env, st)

      {:var, name} ->
        if Map.has_key?(env, name), do: :error, else: inline_def(name, args, env, st)

      {:def, name} ->
        inline_def(name, args, env, st)

      _ ->
        :error
    end
  end

  # Compile `((λ a → λ b → body) e1) e2` capture-avoidingly:
  # all arguments `e1, e2, ...` are compiled in the caller `env`, then
  # bound to fresh unique IDs before compiling `body`.
  defp compile_applied_lam(lam, args, env, st) do
    with {:ok, binds, body} <- peel_lam_args(lam, args, []),
         {:ok, compiled_binds, st1} <- compile_bind_args(binds, env, st, []) do
      {env2, let_entries, st2} =
        Enum.reduce(compiled_binds, {env, [], st1}, fn
          {:erased, name}, {e, lets, s} ->
            {Map.delete(e, name), lets, s}

          {:live, name, ty, arg_ir}, {e, lets, s} ->
            {id, s1} = fresh_id(s)
            {Map.put(e, name, {:local, id, ty}), [{id, ty, arg_ir} | lets], s1}
        end)

      with {:ok, body_ir, ret_ty, st3} <- compile_expr(body, env2, st2) do
        {:ok, wrap_lets(Enum.reverse(let_entries), body_ir), ret_ty, st3}
      end
    end
  end

  defp peel_lam_args(body, [], acc), do: {:ok, Enum.reverse(acc), body}

  defp peel_lam_args({:lam, q, _ty, name, body}, [arg | rest], acc) do
    peel_lam_args(unwrap(body), rest, [{Grade.kernel_qty(q), name, arg} | acc])
  end

  defp peel_lam_args(_, _, _), do: :error

  defp compile_bind_args([], _env, st, acc), do: {:ok, Enum.reverse(acc), st}

  defp compile_bind_args([{:erased, name, _arg} | rest], env, st, acc) do
    compile_bind_args(rest, env, st, [{:erased, name} | acc])
  end

  defp compile_bind_args([{_qty, name, arg} | rest], env, st, acc) do
    with {:ok, arg_ir, ty, st1} <- compile_expr(arg, env, st) do
      compile_bind_args(rest, env, st1, [{:live, name, ty, arg_ir} | acc])
    end
  end

  # Inline a non-recursive scalar `run` definition in lexical scope
  # (only its own params and globals are visible inside its body).
  defp inline_def(name, args, env, st) do
    cond do
      name in st.stack ->
        :error

      not Map.has_key?(st.defs, name) ->
        :error

      true ->
        defn = Map.fetch!(st.defs, name)

        with {:ok, binds, body} <-
               peel_def_args(defn.type, %{}, unwrap(defn.body), args, st.specs, []),
             {:ok, compiled_binds, st1} <- compile_bind_args(binds, env, st, []) do
          {callee_env, let_entries, st2} =
            Enum.reduce(compiled_binds, {%{}, [], st1}, fn
              {:erased, _name}, {e, lets, s} ->
                {e, lets, s}

              {:live, pname, ty, arg_ir}, {e, lets, s} ->
                {id, s1} = fresh_id(s)
                {Map.put(e, pname, {:local, id, ty}), [{id, ty, arg_ir} | lets], s1}
            end)

          st3 = %{st2 | stack: [name | st2.stack], inlined: MapSet.put(st2.inlined, name)}

          with {:ok, body_ir, ret_ty, st4} <- compile_expr(body, callee_env, st3) do
            st5 = %{st4 | stack: st2.stack}
            {:ok, wrap_lets(Enum.reverse(let_entries), body_ir), ret_ty, st5}
          end
        end
    end
  end

  defp peel_def_args(_ty, _ty_env, body, [], _all_specs, acc), do: {:ok, Enum.reverse(acc), body}

  defp peel_def_args(ty, ty_env, {:lam, lq, _lty, name, body}, [arg | rest], all_specs, acc) do
    {qty, next_ty, next_ty_env} =
      case Muro.IR.whnf_spec(ty, ty_env, all_specs) do
        {:head, {:pi, pq, _dom, x, cod}, pi_env, [], _seen, _fuel} ->
          next_env = if is_binary(x), do: Map.put(pi_env, x, :opaque), else: pi_env
          {Grade.kernel_qty(pq), cod, next_env}

        _ ->
          {Grade.kernel_qty(lq), ty, ty_env}
      end

    peel_def_args(next_ty, next_ty_env, unwrap(body), rest, all_specs, [{qty, name, arg} | acc])
  end

  defp peel_def_args(_, _, _, _, _, _), do: :error

  defp wrap_lets([], body), do: body
  defp wrap_lets([{id, ty, rhs} | rest], body), do: {:let, id, ty, rhs, wrap_lets(rest, body)}

  defp fresh_id(st), do: {st.next_id, %{st | next_id: st.next_id + 1}}
  defp note_f32(st, op), do: %{st | f32_ops: MapSet.put(st.f32_ops, op)}

  defp note_word(st, k) when k in @word_kinds,
    do: %{st | word_kinds: MapSet.put(st.word_kinds, k)}

  defp note_word(st, _), do: st

  defp spine(term) do
    case collect_apps(term, []) do
      {{:var, name}, args} -> {name, args}
      {{:def, name}, args} -> {name, args}
      other -> other
    end
  end

  defp collect_apps(term, acc) do
    case unwrap(term) do
      {:app, fun, arg} -> collect_apps(fun, [arg | acc])
      head -> {head, acc}
    end
  end

  defp unwrap({:ann, t, _}), do: unwrap(t)
  defp unwrap({:rwt, _, _, _, t}), do: unwrap(t)
  defp unwrap({:rwt, _, _, t}), do: unwrap(t)
  defp unwrap(t), do: t

  defp nat_lit(term) do
    case unwrap(term) do
      :ze -> {:ok, 0}
      {:nat, n} when is_integer(n) and n >= 0 -> {:ok, n}
      {:su, u} -> with {:ok, n} <- nat_lit(u), do: {:ok, n + 1}
      _ -> :error
    end
  end
end
