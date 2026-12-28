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
  @library_defs MapSet.new(["gfold2", "gfold2-row", "gfold2-acc"])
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
      specs = spec_defs(book)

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
        {:ok, params, env, {:vec, :f32}, body} ->
          compile_gfold2(d, params, env, body, defs, specs)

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
    end
  end

  @doc "Convert a `Gfold2` parameter layout into its `Muro.IR` layout."
  def ir_layout({:vec, :f32}, true), do: {:data, "Vec", [:f32, :opaque]}
  def ir_layout({:vec, :f32}, false), do: {:data, "Vec"}
  def ir_layout(lay, _closures), do: lay

  @doc "Bit width of a Muro machine word kind."
  def word_width(:u8), do: 8
  def word_width(:u32), do: 32
  def word_width(:u64), do: 64
  def word_width(:i64), do: 64

  @doc "True when any elaborated function in `funs` has a `{:gfold2, _}` body."
  def any_in_funs?(funs) when is_list(funs) do
    Enum.any?(funs, &match?(%{body: {:gfold2, _}}, &1))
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

  defp spec_defs(book) do
    Enum.reduce(book, %{}, fn d, acc ->
      if Map.get(d, :kind, :def) == :def and Map.get(d, :mode) == :spec and Map.has_key?(d, :body) do
        Map.put(acc, d.name, d.body)
      else
        acc
      end
    end)
  end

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

  defp peel_run(ty, body, specs) do
    peel_run(unwrap(ty), unwrap(body), specs, [], %{}, 0)
  end

  defp peel_run({:pi, q, dom, x, cod}, {:lam, _lq, _lty, lname, lbody}, specs, params, env, idx) do
    kq = Grade.kernel_qty(q)
    next_specs = Map.delete(specs, x)

    if kq == :erased do
      peel_run(
        unwrap(cod),
        unwrap(lbody),
        next_specs,
        params,
        Map.delete(env, lname),
        idx
      )
    else
      case param_lay(dom, specs) do
        {:ok, lay} ->
          entry = %{id: idx, name: lname, lay: lay, grade: kq}
          env = Map.put(env, lname, {:param, idx, lay})

          peel_run(
            unwrap(cod),
            unwrap(lbody),
            next_specs,
            [entry | params],
            env,
            idx + 1
          )

        :error ->
          :error
      end
    end
  end

  defp peel_run(ret_ty, body, specs, rev_params, env, _idx) do
    case param_lay(ret_ty, specs) do
      {:ok, ret_lay} -> {:ok, Enum.reverse(rev_params), env, ret_lay, body}
      :error -> :error
    end
  end

  defp unfold_ty({:var, name}, specs, seen) do
    if not MapSet.member?(seen, name) and Map.has_key?(specs, name) do
      unfold_ty(Map.fetch!(specs, name), specs, MapSet.put(seen, name))
    else
      {:var, name}
    end
  end

  defp unfold_ty({:def, name}, specs, seen), do: unfold_ty({:var, name}, specs, seen)
  defp unfold_ty({:ann, t, _}, specs, seen), do: unfold_ty(t, specs, seen)
  defp unfold_ty({:rwt, _, _, _, t}, specs, seen), do: unfold_ty(t, specs, seen)
  defp unfold_ty({:rwt, _, _, t}, specs, seen), do: unfold_ty(t, specs, seen)
  defp unfold_ty(t, _specs, _seen), do: t

  defp unfold_app(ty, specs), do: unfold_app(ty, specs, MapSet.new())

  defp unfold_app(ty, specs, seen) do
    case unwrap(ty) do
      {:var, name} ->
        if not MapSet.member?(seen, name) and Map.has_key?(specs, name) do
          unfold_app(Map.fetch!(specs, name), specs, MapSet.put(seen, name))
        else
          {{:var, name}, []}
        end

      {:def, name} ->
        unfold_app({:var, name}, specs, seen)

      {:app, f, a} ->
        {head, args} = unfold_app(f, specs, seen)
        {head, args ++ [a]}

      other ->
        {other, []}
    end
  end

  defp param_lay(ty, specs) do
    case unfold_app(ty, specs) do
      {:f32ty, []} ->
        {:ok, :f32}

      {{:word, {:ty, k}, []}, []} when k in [:u8, :u32, :u64] ->
        {:ok, k}

      {:i64, []} ->
        {:ok, :i64}

      {{:word, :bool, []}, []} ->
        {:ok, :wbool}

      {:nat, []} ->
        {:ok, :nat}

      {head, [elem, _len]} when head in [{:var, "Vec"}, {:def, "Vec"}] ->
        case unfold_ty(elem, specs, MapSet.new()) do
          :f32ty -> {:ok, {:vec, :f32}}
          _ -> :error
        end

      _ ->
        :error
    end
  end

  # --------------------------------------------------------------------
  # gfold2 body compilation into alpha-renamed scalar IR
  # --------------------------------------------------------------------

  defp compile_gfold2(d, params, env, body, defs, specs) do
    case spine(body) do
      {"gfold2", [_n, xs_tm, ys_tm, step_tm, zero_tm]} ->
        with {:ok, xs_idx} <- vec_param_idx(xs_tm, env),
             {:ok, ys_idx} <- vec_param_idx(ys_tm, env),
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
            word_kinds: MapSet.new()
          }

          step_env =
            step_env
            |> Map.put(xi, {:local, xi_id, :f32})
            |> Map.put(yi, {:local, yi_id, :f32})
            |> Map.put(xj, {:local, xj_id, :f32})
            |> Map.put(yj, {:local, yj_id, :f32})
            |> Map.put(acc, {:local, acc_id, :f32})

          with {:ok, zero_ir, :f32, st1} <- compile_expr(zero_tm, env, st0),
               {:ok, step_ir, :f32, st2} <- compile_expr(step_body, step_env, st1) do
            {:ok,
             %{
               name: d.name,
               export: Map.get(d, :export, true),
               params: params,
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

  defp vec_param_idx(tm, env) do
    case unwrap(tm) do
      {:var, name} ->
        case Map.get(env, name) do
          {:param, idx, {:vec, :f32}} -> {:ok, idx}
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
               peel_def_args(defn.type, unwrap(defn.body), args, st.specs, []),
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

  defp peel_def_args(_ty, body, [], _specs, acc), do: {:ok, Enum.reverse(acc), body}

  defp peel_def_args(ty, {:lam, lq, _lty, name, body}, [arg | rest], specs, acc) do
    {qty, next_ty, next_specs} =
      case unfold_ty(ty, specs, MapSet.new()) do
        {:pi, pq, _dom, x, cod} -> {Grade.kernel_qty(pq), cod, Map.delete(specs, x)}
        other -> {Grade.kernel_qty(lq), other, specs}
      end

    peel_def_args(next_ty, unwrap(body), rest, next_specs, [{qty, name, arg} | acc])
  end

  defp peel_def_args(_, _, _, _, _), do: :error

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
