defmodule Muro.Synth.Numeric.GpuEval do
  @moduledoc false

  # Generic GPU-batched concrete rollout evaluator for numeric synthesis
  # (`mix muro.synth --on numeric`), running candidate policies in parallel
  # (pufferlib style: one GPU lane per `(candidate, start_state)` pair)
  # exclusively through Muro-emitted WGSL compute shaders via
  # `Muro.Emit.Wgsl.write/3` and `wgpu`.
  #
  # Both the environment transition/reward kernels (extracted generically from
  # the input book's `BatchState`, `batchStep`, and `batchStepReward`) and the
  # rollout control, safe-box bounds-checking, and widened 64-bit reward
  # accumulation kernels (`lib/muro/synth/numeric/gpu_eval_kernels.muro`) are
  # checked Muro books emitted verbatim via `Muro.Emit.Wgsl.write/3`. Zero
  # hand-written WGSL shaders appear anywhere in the search path.
  #
  # Automatically falls back to `:unavailable` (so `Cegis` uses Muro's emitted
  # Elixir module bit-for-bit identically) when the environment does not export
  # a compatible batched `U32` SoA step DAG, `cargo` is missing,
  # `MURO_SYNTH_NO_GPU=1` is set, no GPU driver/adapter is present, or bounds
  # exceed `U32`.

  import Bitwise
  alias Muro.Synth.Numeric.Cegar

  @max_sched_period 64
  @u32_max 0xFFFF_FFFF
  @lock_grace_s 60

  @eval_kernels_path Path.join(__DIR__, "gpu_eval_kernels.muro")
  @external_resource @eval_kernels_path
  @eval_kernels_source File.read!(@eval_kernels_path)

  @eval_kernel_names ~w(
    batchCopy
    batchInBounds
    batchCheckDim
    batchInitFail
    batchUpdateFail
    batchMaskReward
    batchAddLo
    batchAddCarry
  )

  @type buf_ref ::
          {:cur_field, non_neg_integer()}
          | {:nxt_field, non_neg_integer()}
          | {:scratch, non_neg_integer()}
          | :acts

  @type plan :: %{
          num_state_fields: pos_integer(),
          field_mutated: [boolean()],
          field_defaults: [non_neg_integer()],
          num_dims: pos_integer(),
          dim_to_state: [non_neg_integer()],
          safe_box: Cegar.box(),
          num_scratch: non_neg_integer(),
          reward_buf: buf_ref(),
          env_kernels: [{String.t(), non_neg_integer()}],
          ops: [
            %{
              kernel: String.t(),
              inputs: [buf_ref()],
              scalars: [non_neg_integer()],
              out: buf_ref()
            }
          ],
          post_copies: [{buf_ref(), non_neg_integer()}]
        }

  @type handle :: %{
          bin: String.t(),
          plan_path: String.t(),
          adapter: String.t(),
          plan: plan(),
          env_kernels: [String.t()],
          eval_kernels: [String.t()],
          action_u32: %{required(String.t()) => non_neg_integer()},
          target_rate_num: non_neg_integer(),
          target_rate_den: pos_integer()
        }

  @doc false
  def max_sched_period, do: @max_sched_period

  @doc false
  def eval_kernels_path, do: @eval_kernels_path

  @doc false
  def eval_kernel_names, do: @eval_kernel_names

  @doc """
  Open a GPU-batched evaluator backed solely by Muro-emitted WGSL kernels for
  `host` (both the environment's `batchStep`/`batchStepReward` DAG and the
  checked `gpu_eval_kernels.muro` rollout kernels).

  Options:
    * `:gpu` - boolean (default `true`)
    * `:build_runner` - whether to compile the Rust `wgpu` runner when not yet
      cached (default `true`)
    * `:driver_probe` - optional zero-arity function overriding the fast OS
      GPU-driver pre-probe before cold compilation

  Returns `{:ok, handle}` or `:unavailable`.
  """
  @spec open(map(), keyword()) :: {:ok, handle()} | :unavailable
  def open(host, opts \\ []) when is_map(host) and is_list(opts) do
    enabled? =
      Keyword.get(opts, :gpu, true) and
        System.get_env("MURO_SYNTH_NO_GPU") != "1" and
        host.gpu.enabled and
        System.find_executable("cargo") != nil

    if not enabled? do
      :unavailable
    else
      with {:ok, plan} <- extract_plan(host) do
        prepare_runner(host, plan, opts)
      else
        _ -> :unavailable
      end
    end
  end

  @doc """
  Evaluate a list of `{policy_prog, start_coords, steps}` jobs in parallel on
  the GPU using only Muro-emitted WGSL compute shaders.

  Returns `{:ok, results}` where each element corresponds in order to an input
  job and matches `Cegar.simulate_graded/5` bit-for-bit (with exact 64-bit
  reward accumulation):
    * `{:ok, total_rew, tail_rew, tail_n}`
    * `{:fail_safe, fail_step}`
    * `{:fail_rate, tail_rew, tail_n}`
  """
  @spec eval_graded_batch(handle(), [
          {Cegar.policy_prog(), [non_neg_integer()], non_neg_integer()}
        ]) ::
          {:ok, [term()]} | {:error, term()}
  def eval_graded_batch(_handle, []), do: {:ok, []}

  def eval_graded_batch(handle, jobs) when is_list(jobs) do
    num_dims = handle.plan.num_dims

    valid? =
      Enum.all?(jobs, fn {pol, coords, steps} ->
        per = Cegar.policy_period(pol)

        per >= 1 and per <= @max_sched_period and
          Cegar.policy_used_dims(pol) == [] and
          is_integer(steps) and steps >= 0 and steps < @u32_max and
          length(coords) == num_dims and
          Enum.all?(coords, &(is_integer(&1) and &1 >= 0 and &1 <= @u32_max))
      end)

    if valid? do
      run_gpu_batch(handle, jobs)
    else
      {:error, :unsupported_policy}
    end
  end

  # ---------------------------------------------------------------------------
  # Generic Input-Book GPU Step/Reward DAG Extraction
  # ---------------------------------------------------------------------------

  @doc false
  @spec extract_plan(map()) :: {:ok, plan()} | {:error, term()}
  def extract_plan(host) when is_map(host) do
    with :ok <- check_u32_host_bounds(host),
         {:ok, batch_info} <- inspect_batch_state(host.book),
         {:ok, step_def} <- find_run_def(host.book, "batchStep"),
         {:ok, rew_def} <- find_run_def(host.book, "batchStepReward"),
         {:ok, kernel_map} <- collect_u32_element_kernels(host.book),
         {:ok, dim_to_field, default_vals} <-
           discover_field_mapping(host, batch_info, step_def, rew_def),
         {:ok, raw_dag} <-
           extract_step_dag(host.book, batch_info, step_def, rew_def, kernel_map),
         :ok <-
           verify_batch_semantics(host, batch_info, step_def, rew_def, dim_to_field, default_vals) do
      build_compact_plan(host, batch_info, dim_to_field, default_vals, raw_dag, kernel_map)
    end
  end

  defp check_u32_host_bounds(host) do
    box_ok? = fn box ->
      Enum.all?(box, fn {lo, hi} ->
        is_integer(lo) and is_integer(hi) and lo >= 0 and lo <= hi and hi <= @u32_max
      end)
    end

    cond do
      not host.gpu.enabled ->
        {:error, :gpu_not_enabled}

      not box_ok?.(host.safe_box) or not box_ok?.(host.init_box) ->
        {:error, :bounds_exceed_u32}

      not (is_integer(host.horizon) and host.horizon >= 1 and host.horizon < @u32_max) ->
        {:error, :horizon_exceeds_u32}

      not Enum.all?(
        Map.values(host.gpu.action_u32),
        &(is_integer(&1) and &1 >= 0 and &1 <= @u32_max)
      ) ->
        {:error, :action_code_exceeds_u32}

      true ->
        :ok
    end
  end

  defp inspect_batch_state(book) do
    case Enum.find(book, &(Map.get(&1, :kind) == :data and Map.get(&1, :name) == "BatchState")) do
      %{ctors: [%{name: ctor_name, type: ty}]} ->
        case peel_batch_ctor_pis(ty, []) do
          {:ok, n_qty, n_name, field_count} when field_count >= 1 ->
            {:ok,
             %{
               ctor_name: ctor_name,
               ctor_atom: String.to_atom(Muro.Emit.elixir_atom_name(ctor_name)),
               n_qty: n_qty,
               n_name: n_name,
               field_count: field_count
             }}

          _ ->
            {:error, :unsupported_batch_state}
        end

      _ ->
        {:error, :no_batch_state}
    end
  end

  defp peel_batch_ctor_pis({:pi, n_qty, :nat, n_name, rest}, []) do
    peel_batch_vec_fields(rest, n_qty, n_name, 0)
  end

  defp peel_batch_ctor_pis(_, _), do: :error

  defp peel_batch_vec_fields({:pi, qty, dom, _fname, rest}, n_qty, n_name, count)
       when qty != :erased do
    if vec_u32_type?(dom) do
      peel_batch_vec_fields(rest, n_qty, n_name, count + 1)
    else
      :error
    end
  end

  defp peel_batch_vec_fields({:app, {:var, "BatchState"}, _}, n_qty, n_name, count) do
    {:ok, n_qty, n_name, count}
  end

  defp peel_batch_vec_fields(_, _, _, _), do: :error

  defp vec_u32_type?({:app, {:app, {:var, "Vec"}, elem}, _len}) do
    elem == {:word, {:ty, :u32}, []} or elem == {:var, "U32"}
  end

  defp vec_u32_type?(_), do: false

  defp find_run_def(book, name) do
    case Enum.find(book, &(Map.get(&1, :mode) == :run and Map.get(&1, :name) == name)) do
      nil -> {:error, {:missing_def, name}}
      defn -> {:ok, defn}
    end
  end

  defp collect_u32_element_kernels(book) do
    defs = Map.new(Muro.Emit.run_defs(book), &{&1.name, &1})

    map =
      Muro.Emit.Wgsl.kernels(book)
      |> Enum.reduce(%{}, fn
        %{status: :ok, form: :element, elem: :u32, name: name, spec: spec} = k, acc ->
          case Map.fetch(defs, name) do
            {:ok, defn} ->
              {params, _body} = peel_lams(defn.body)

              param_index =
                params
                |> Enum.with_index()
                |> Enum.reduce(%{}, fn {{_q, _t, pname}, idx}, m -> Map.put(m, pname, idx) end)

              # Unique storage inputs in WGSL @binding(1..) order.
              unique_inputs = Enum.uniq_by(spec.inputs, &elem(&1, 0))

              input_indices =
                Enum.map(unique_inputs, fn {iname, _} -> Map.fetch!(param_index, iname) end)

              # Scalar U32 parameters in WGSL Params struct order.
              scalar_entries =
                Map.get(
                  k,
                  :scalar_entries,
                  Enum.with_index(k.scalars, fn {sn, sk}, i -> %{id: i, name: sn, kind: sk} end)
                )

              scalar_indices =
                Enum.map(scalar_entries, fn %{name: sname} -> Map.fetch!(param_index, sname) end)

              if Enum.all?(k.scalars, fn {_n, sk} -> sk == :u32 end) and
                   Enum.all?(unique_inputs, fn {_n, ik} -> ik == :u32 end) do
                Map.put(acc, name, %{
                  name: name,
                  arity: length(params),
                  ro_count: length(unique_inputs),
                  input_indices: input_indices,
                  scalar_indices: scalar_indices
                })
              else
                acc
              end

            :error ->
              acc
          end

        _, acc ->
          acc
      end)

    if map_size(map) > 0, do: {:ok, map}, else: {:error, :no_u32_kernels}
  end

  defp discover_field_mapping(host, batch_info, _step_def, _rew_def) do
    k = batch_info.field_count
    d = host.num_dims
    center = Enum.map(host.init_box, fn {lo, hi} -> div(lo + hi, 2) end)

    with {:ok, encode_def} <- find_run_def(host.book, "encodeState"),
         true <- Map.get(encode_def, :export, true),
         {:ok, lane_def} <- find_run_def(host.book, "batchLaneState"),
         {:ok, u32_to_batch} <- extract_lane_field_order(lane_def, batch_info) do
      probe_encoded_mapping(host, k, d, center, u32_to_batch)
    else
      _ ->
        if k == d do
          {:ok, Enum.to_list(0..(d - 1)), center}
        else
          {:error, :cannot_map_state_fields}
        end
    end
  end

  defp extract_lane_field_order(lane_def, %{ctor_name: batch_ctor, field_count: k}) do
    {params, body} = peel_lams(lane_def.body)
    # Expect (n, i, bs) or (-n, i, bs)
    case params do
      [{_, _, _n}, {_, _, _i}, {_, _, _bs}] ->
        extract_lane_match(body, batch_ctor, k)

      _ ->
        :error
    end
  end

  defp extract_lane_match({:app, {:mdata, _scrut, _mv, _mot, branches}, _i_arg}, batch_ctor, k) do
    extract_lane_branch(branches, batch_ctor, k)
  end

  defp extract_lane_match({:mdata, _scrut, _mv, _mot, branches}, batch_ctor, k) do
    extract_lane_branch(branches, batch_ctor, k)
  end

  defp extract_lane_match(_, _, _), do: :error

  defp extract_lane_branch(branches, batch_ctor, k) do
    case Enum.find(branches, fn {c, _, _} -> c == batch_ctor end) do
      {^batch_ctor, [_m | field_names], arm_body} when length(field_names) == k ->
        {_lams, inner} = peel_lams(arm_body)
        field_idx = field_names |> Enum.with_index() |> Map.new()

        case spine(inner) do
          {_u32_ctor, args} when args != [] ->
            indices =
              Enum.map(args, fn arg ->
                case spine(arg) do
                  {"vlookup", [_ty, _len, _idx, {:var, fname}]} -> Map.get(field_idx, fname)
                  _ -> nil
                end
              end)

            if Enum.all?(indices, &is_integer/1) do
              {:ok, indices}
            else
              :error
            end

          _ ->
            :error
        end

      _ ->
        :error
    end
  end

  defp probe_encoded_mapping(host, k, d, center, u32_to_batch) do
    enc_fun = String.to_atom(Muro.Emit.elixir_base("encodeState"))

    encode_fields = fn coords ->
      res = apply(host.module, enc_fun, [host.mk_state.(coords)])

      if is_tuple(res) and tuple_size(res) == length(u32_to_batch) + 1 do
        vals = res |> Tuple.to_list() |> tl()

        if Enum.all?(vals, &(is_integer(&1) and &1 >= 0 and &1 <= @u32_max)) do
          by_batch =
            Enum.zip(u32_to_batch, vals)
            |> Enum.reduce(%{}, fn {bidx, v}, acc -> Map.put(acc, bidx, v) end)

          if map_size(by_batch) == k do
            {:ok, Enum.map(0..(k - 1), &Map.fetch!(by_batch, &1))}
          else
            :error
          end
        else
          :error
        end
      else
        :error
      end
    end

    with {:ok, base_vals} <- encode_fields.(center),
         {:ok, dim_to_field} <-
           Enum.reduce_while(0..(d - 1), {:ok, []}, fn dim, {:ok, acc} ->
             {slo, shi} = Enum.at(host.safe_box, dim)
             c = Enum.at(center, dim)

             alt =
               cond do
                 c + 1 <= shi -> c + 1
                 c - 1 >= slo -> c - 1
                 c < @u32_max -> c + 1
                 true -> c - 1
               end

             case encode_fields.(List.replace_at(center, dim, alt)) do
               {:ok, alt_vals} ->
                 changed =
                   0..(k - 1)
                   |> Enum.filter(fn f -> Enum.at(alt_vals, f) != Enum.at(base_vals, f) end)

                 case changed do
                   [f] ->
                     if Enum.at(base_vals, f) == c and Enum.at(alt_vals, f) == alt do
                       {:cont, {:ok, acc ++ [f]}}
                     else
                       {:halt, {:error, :non_identity_coord_encoding}}
                     end

                   _ ->
                     {:halt, {:error, :ambiguous_coord_encoding}}
                 end

               :error ->
                 {:halt, {:error, :encode_failed}}
             end
           end) do
      lo_pt = Enum.map(host.init_box, &elem(&1, 0))
      hi_pt = Enum.map(host.init_box, &elem(&1, 1))

      consistent? =
        length(Enum.uniq(dim_to_field)) == d and
          Enum.all?([lo_pt, hi_pt], fn pt ->
            case encode_fields.(pt) do
              {:ok, got_vals} ->
                expected =
                  Enum.with_index(dim_to_field)
                  |> Enum.reduce(base_vals, fn {f, dim}, vals ->
                    List.replace_at(vals, f, Enum.at(pt, dim))
                  end)

                got_vals == expected

              :error ->
                false
            end
          end)

      if consistent? do
        {:ok, dim_to_field, base_vals}
      else
        {:error, :inconsistent_coord_encoding}
      end
    end
  end

  defp extract_step_dag(book, batch_info, step_def, rew_def, kernel_map) do
    defs = Map.new(Muro.Emit.run_defs(book), &{&1.name, &1})
    k = batch_info.field_count
    ctor = batch_info.ctor_name

    init_fields = Enum.map(0..(k - 1), &{:ref, {:field, &1}})
    init_bs = {:batch_state, ctor, init_fields}
    init_args = [:erased_nat, init_bs, {:ref, :acts}]
    dag0 = %{nodes: [], by_key: %{}}

    with {:ok, {:batch_state, ^ctor, next_fields}, dag1} <-
           apply_def_sym(step_def, init_args, defs, kernel_map, batch_info, dag0, 0),
         true <- length(next_fields) == k,
         true <- Enum.all?(next_fields, &match?({:ref, _}, &1)),
         {:ok, {:ref, rew_ref}, dag2} <-
           apply_def_sym(rew_def, init_args, defs, kernel_map, batch_info, dag1, 0) do
      {:ok,
       %{
         nodes: Enum.reverse(dag2.nodes),
         next_fields: Enum.map(next_fields, fn {:ref, r} -> r end),
         reward_ref: rew_ref
       }}
    else
      {:error, _} = err -> err
      _ -> {:error, :dag_extraction_failed}
    end
  end

  defp apply_def_sym(_defn, _args, _defs, _kernels, _batch, _dag, depth) when depth > 64 do
    {:error, :recursion_depth_exceeded}
  end

  defp apply_def_sym(defn, args, defs, kernels, batch, dag, depth) do
    {params, body} = peel_lams(defn.body)

    if length(params) == length(args) do
      env =
        Enum.zip(params, args)
        |> Enum.reduce(%{}, fn {{_q, _ty, pname}, val}, acc -> Map.put(acc, pname, val) end)

      sym_eval(body, env, defs, kernels, batch, dag, depth + 1)
    else
      {:error, {:arity_mismatch, defn.name}}
    end
  end

  defp sym_eval(_term, _env, _defs, _kernels, _batch, _dag, depth) when depth > 128 do
    {:error, :eval_depth_exceeded}
  end

  defp sym_eval({:var, name}, env, defs, kernels, batch, dag, depth) do
    case Map.fetch(env, name) do
      {:ok, val} ->
        {:ok, val, dag}

      :error ->
        case Map.fetch(defs, name) do
          {:ok, defn} -> sym_eval(defn.body, %{}, defs, kernels, batch, dag, depth + 1)
          :error -> {:error, {:unbound_var, name}}
        end
    end
  end

  defp sym_eval({:def, name}, _env, defs, kernels, batch, dag, depth) do
    case Map.fetch(defs, name) do
      {:ok, defn} -> sym_eval(defn.body, %{}, defs, kernels, batch, dag, depth + 1)
      :error -> {:error, {:unbound_def, name}}
    end
  end

  defp sym_eval({:ann, expr, _ty}, env, defs, kernels, batch, dag, depth) do
    sym_eval(expr, env, defs, kernels, batch, dag, depth + 1)
  end

  defp sym_eval({:word, {:of, :u32}, [n]}, _env, _defs, _kernels, _batch, dag, _depth) do
    case nat_lit(n) do
      {:ok, v} -> {:ok, {:u32, rem(v, 0x1_0000_0000)}, dag}
      :error -> {:error, :non_const_u32}
    end
  end

  defp sym_eval({:word, {:lit, :u32, v}, []}, _env, _defs, _kernels, _batch, dag, _depth)
       when is_integer(v) do
    {:ok, {:u32, rem(v, 0x1_0000_0000)}, dag}
  end

  defp sym_eval({:lam, _q, _ty, param, body}, env, _defs, _kernels, _batch, dag, _depth) do
    {:ok, {:closure, param, body, env}, dag}
  end

  defp sym_eval({:letp, {:pair, a, b}, x, y, body}, env, defs, kernels, batch, dag, depth) do
    with {:ok, va, dag1} <- sym_eval(a, env, defs, kernels, batch, dag, depth + 1),
         {:ok, vb, dag2} <- sym_eval(b, env, defs, kernels, batch, dag1, depth + 1) do
      env2 = env |> Map.put(x, va) |> Map.put(y, vb)
      sym_eval(body, env2, defs, kernels, batch, dag2, depth + 1)
    end
  end

  defp sym_eval({:mdata, scrut, _mv, _mot, branches}, env, defs, kernels, batch, dag, depth) do
    with {:ok, val, dag1} <- sym_eval(scrut, env, defs, kernels, batch, dag, depth + 1) do
      case val do
        {:batch_state, ctor, field_vals} ->
          case Enum.find(branches, fn {c, _, _} -> c == ctor end) do
            {^ctor, [_m_name | field_names], arm_body}
            when length(field_names) == length(field_vals) ->
              env2 =
                Enum.zip(field_names, field_vals)
                |> Enum.reduce(env, fn {fname, fval}, acc -> Map.put(acc, fname, fval) end)

              sym_eval(arm_body, env2, defs, kernels, batch, dag1, depth + 1)

            _ ->
              {:error, {:missing_match_branch, ctor}}
          end

        _ ->
          {:error, :unsupported_match_scrutinee}
      end
    end
  end

  defp sym_eval({:app, _, _} = app, env, defs, kernels, batch, dag, depth) do
    case spine(app) do
      {name, args} when is_binary(name) ->
        cond do
          name == batch.ctor_name and length(args) == batch.field_count + 1 ->
            [_n_arg | vec_args] = args

            with {:ok, vals, dag1} <-
                   eval_arg_list(vec_args, env, defs, kernels, batch, dag, depth + 1) do
              {:ok, {:batch_state, name, vals}, dag1}
            end

          is_map_key(kernels, name) ->
            k = Map.fetch!(kernels, name)

            if length(args) == k.arity do
              with {:ok, scalars, dag1} <-
                     eval_indices_u32(
                       args,
                       k.scalar_indices,
                       env,
                       defs,
                       kernels,
                       batch,
                       dag,
                       depth + 1
                     ),
                   {:ok, vec_refs, dag2} <-
                     eval_indices_ref(
                       args,
                       k.input_indices,
                       env,
                       defs,
                       kernels,
                       batch,
                       dag1,
                       depth + 1
                     ) do
                intern_dag_node(dag2, name, scalars, vec_refs)
              end
            else
              {:error, {:kernel_arity_mismatch, name}}
            end

          is_map_key(defs, name) and sync_identity_def?(defs[name]) and length(args) == 3 ->
            [_n_arg, xs_arg, _ys_arg] = args
            sym_eval(xs_arg, env, defs, kernels, batch, dag, depth + 1)

          is_map_key(defs, name) ->
            defn = Map.fetch!(defs, name)
            {params, _} = peel_lams(defn.body)

            if length(params) == length(args) do
              with {:ok, vals, dag1} <-
                     eval_typed_args(params, args, env, defs, kernels, batch, dag, depth + 1) do
                apply_def_sym(defn, vals, defs, kernels, batch, dag1, depth + 1)
              end
            else
              {:error, {:def_arity_mismatch, name}}
            end

          true ->
            {:error, {:unknown_call, name}}
        end

      _ ->
        {:app, fun_term, arg_term} = app

        with {:ok, {:closure, param, body, cap_env}, dag1} <-
               sym_eval(fun_term, env, defs, kernels, batch, dag, depth + 1),
             {:ok, arg_val, dag2} <-
               sym_eval(arg_term, env, defs, kernels, batch, dag1, depth + 1) do
          sym_eval(body, Map.put(cap_env, param, arg_val), defs, kernels, batch, dag2, depth + 1)
        else
          {:error, _} = err -> err
          _ -> {:error, :unsupported_application}
        end
    end
  end

  defp sym_eval(_other, _env, _defs, _kernels, _batch, _dag, _depth) do
    {:error, :unsupported_term}
  end

  # Recognizes structural length-synchronization identity combinators of the
  # form `def vecSync : Π (-n : Nat) → Vec U32 n → Vec U32 n → Vec U32 n` that
  # match `xs` returning `vnil` on `vnil` and `vcons _ x (self _ xs1 ys2)` on
  # `vcons` (used in RL books for strict/lazy IR differential agreement).
  defp sync_identity_def?(%{name: self_name, body: body}) do
    case peel_lams(body) do
      {[{:erased, :nat, _n}, {_q1, t1, xs}, {_q2, t2, ys}],
       {:app, {:mdata, {:var, xs}, _mv, _mot, branches}, {:var, ys}}} ->
        vec_u32_type?(t1) and vec_u32_type?(t2) and
          match?(
            [
              {"vnil", [], _},
              {"vcons", [_m, x, xs1],
               {:lam, _, _, _ys1,
                {:letp, {:app, {:app, {:app, {:var, "vsplit"}, _}, _}, _}, _, ys2,
                 {:app, {:app, {:app, {:var, "vcons"}, _}, {:var, x}},
                  {:app, {:app, {:app, {:var, ^self_name}, _}, {:var, xs1}}, {:var, ys2}}}}}}
            ],
            branches
          )

      _ ->
        false
    end
  end

  defp eval_typed_args(params, args, env, defs, kernels, batch, dag, depth) do
    Enum.zip(params, args)
    |> Enum.reduce_while({:ok, [], dag}, fn {{qty, ty, _pname}, arg}, {:ok, acc, d} ->
      if qty == :erased or ty == :nat do
        {:cont, {:ok, acc ++ [:erased_nat], d}}
      else
        case sym_eval(arg, env, defs, kernels, batch, d, depth) do
          {:ok, v, d2} -> {:cont, {:ok, acc ++ [v], d2}}
          {:error, _} = err -> {:halt, err}
        end
      end
    end)
  end

  defp eval_arg_list(args, env, defs, kernels, batch, dag, depth) do
    Enum.reduce_while(args, {:ok, [], dag}, fn arg, {:ok, acc, d} ->
      case sym_eval(arg, env, defs, kernels, batch, d, depth) do
        {:ok, v, d2} -> {:cont, {:ok, acc ++ [v], d2}}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp eval_indices_u32(args, indices, env, defs, kernels, batch, dag, depth) do
    Enum.reduce_while(indices, {:ok, [], dag}, fn idx, {:ok, acc, d} ->
      case sym_eval(Enum.at(args, idx), env, defs, kernels, batch, d, depth) do
        {:ok, {:u32, v}, d2} -> {:cont, {:ok, acc ++ [v], d2}}
        {:error, _} = err -> {:halt, err}
        _ -> {:halt, {:error, :expected_u32_scalar}}
      end
    end)
  end

  defp eval_indices_ref(args, indices, env, defs, kernels, batch, dag, depth) do
    Enum.reduce_while(indices, {:ok, [], dag}, fn idx, {:ok, acc, d} ->
      case sym_eval(Enum.at(args, idx), env, defs, kernels, batch, d, depth) do
        {:ok, {:ref, r}, d2} -> {:cont, {:ok, acc ++ [r], d2}}
        {:error, _} = err -> {:halt, err}
        _ -> {:halt, {:error, :expected_vec_ref}}
      end
    end)
  end

  defp intern_dag_node(dag, kernel_name, scalars, vec_refs) do
    key = {kernel_name, scalars, vec_refs}

    case Map.fetch(dag.by_key, key) do
      {:ok, existing_id} ->
        {:ok, {:ref, {:node, existing_id}}, dag}

      :error ->
        id = length(dag.nodes)
        node = %{id: id, kernel: kernel_name, scalars: scalars, inputs: vec_refs}
        dag2 = %{nodes: [node | dag.nodes], by_key: Map.put(dag.by_key, key, id)}
        {:ok, {:ref, {:node, id}}, dag2}
    end
  end

  # Cross-check that 1-lane execution of the book's compiled Elixir `batchStep`
  # and `batchStepReward` agrees identically with `host.step` on concrete sample
  # states and actions. Refuses GPU acceleration if a book's U32 batch step
  # diverges from its exact `step`.
  defp verify_batch_semantics(host, batch_info, step_def, rew_def, dim_to_field, default_vals) do
    step_fun = String.to_atom(Muro.Emit.elixir_base("batchStep"))
    rew_fun = String.to_atom(Muro.Emit.elixir_base("batchStepReward"))
    step_arity = erased_call_arity(step_def)
    rew_arity = erased_call_arity(rew_def)

    if function_exported?(host.module, step_fun, step_arity) and
         function_exported?(host.module, rew_fun, rew_arity) do
      center = Enum.map(host.init_box, fn {lo, hi} -> div(lo + hi, 2) end)
      lo_pt = Enum.map(host.init_box, &elem(&1, 0))
      sample_pts = Enum.uniq([center, lo_pt])
      sample_acts = Enum.uniq([hd(host.actions), List.last(host.actions)])

      ok? =
        Enum.all?(sample_pts, fn coords ->
          fields =
            Enum.with_index(dim_to_field)
            |> Enum.reduce(default_vals, fn {f, dim}, acc ->
              List.replace_at(acc, f, Enum.at(coords, dim))
            end)

          vec_fields = Enum.map(fields, fn v -> {:vcons, 0, v, :vnil} end)

          bs =
            if batch_info.n_qty == :erased do
              List.to_tuple([batch_info.ctor_atom | vec_fields])
            else
              List.to_tuple([batch_info.ctor_atom, 1 | vec_fields])
            end

          s = host.mk_state.(coords)

          Enum.all?(sample_acts, fn act_key ->
            act_u32 = Map.fetch!(host.gpu.action_u32, act_key)
            act_vec = {:vcons, 0, act_u32, :vnil}
            step_args = if step_arity == 3, do: [1, bs, act_vec], else: [bs, act_vec]
            rew_args = if rew_arity == 3, do: [1, bs, act_vec], else: [bs, act_vec]

            bs2 = apply(host.module, step_fun, step_args)
            rew_vec = apply(host.module, rew_fun, rew_args)
            {s2, exact_rew} = host.step.(s, act_key)
            exact_next = host.get_coords.(s2)

            next_field_vals = decode_batch_state_lane0(bs2, batch_info)

            case rew_vec do
              {:vcons, 0, gpu_rew, :vnil} when is_list(next_field_vals) ->
                gpu_next = Enum.map(dim_to_field, &Enum.at(next_field_vals, &1))
                gpu_rew == exact_rew and gpu_next == exact_next

              _ ->
                false
            end
          end)
        end)

      if ok?, do: :ok, else: {:error, :batch_step_mismatch}
    else
      {:error, :batch_step_not_exported}
    end
  end

  defp erased_call_arity(defn) do
    {params, _} = peel_lams(defn.body)
    Enum.count(params, fn {qty, _ty, _name} -> qty != :erased end)
  end

  defp decode_batch_state_lane0(tuple, batch_info) when is_tuple(tuple) do
    list = Tuple.to_list(tuple)

    vec_elems =
      case {batch_info.n_qty, list} do
        {:erased, [ctor | rest]} when ctor == batch_info.ctor_atom -> rest
        {_, [ctor, _n | rest]} when ctor == batch_info.ctor_atom -> rest
        _ -> nil
      end

    if is_list(vec_elems) and length(vec_elems) == batch_info.field_count and
         Enum.all?(vec_elems, &match?({:vcons, 0, v, :vnil} when is_integer(v), &1)) do
      Enum.map(vec_elems, fn {:vcons, 0, v, :vnil} -> v end)
    else
      nil
    end
  end

  defp decode_batch_state_lane0(_, _), do: nil

  defp build_compact_plan(host, _batch_info, dim_to_field, default_vals, raw_dag, kernel_map) do
    nodes_by_id = Map.new(raw_dag.nodes, &{&1.id, &1})

    # Fixed point of needed BatchState fields starting from active dimensions
    # and any fields read by reward_ref.
    init_needed_fields =
      MapSet.new(dim_to_field)
      |> MapSet.union(collect_ref_fields(raw_dag.reward_ref, nodes_by_id))

    needed_fields =
      close_needed_fields(init_needed_fields, raw_dag.next_fields, nodes_by_id)
      |> Enum.sort()

    field_remap = needed_fields |> Enum.with_index() |> Map.new()
    dim_to_state = Enum.map(dim_to_field, &Map.fetch!(field_remap, &1))
    field_defaults = Enum.map(needed_fields, &Enum.at(default_vals, &1))

    # Collect all reachable DAG nodes needed for next state of needed_fields and reward_ref.
    roots =
      [raw_dag.reward_ref | Enum.map(needed_fields, &Enum.at(raw_dag.next_fields, &1))]

    needed_node_ids =
      roots
      |> Enum.reduce(MapSet.new(), &collect_ref_nodes(&1, nodes_by_id, &2))
      |> Enum.sort()

    # Determine which needed state fields are mutated vs invariant, and assign
    # direct-write outputs when a state field's next value is a unique DAG node.
    next_for_state = Enum.map(needed_fields, &Enum.at(raw_dag.next_fields, &1))

    field_mutated =
      Enum.with_index(next_for_state)
      |> Enum.map(fn {next_ref, sidx} ->
        orig_f = Enum.at(needed_fields, sidx)
        next_ref != {:field, orig_f}
      end)

    # First state field claiming a given node_id gets direct write into NxtField(sidx);
    # any additional state field referencing the same node (or another field / acts)
    # uses a trailing Muro-emitted batchCopy.
    {node_to_nxt_field, post_copies_raw} =
      Enum.with_index(next_for_state)
      |> Enum.reduce({%{}, []}, fn {next_ref, sidx}, {claimed, copies} ->
        if not Enum.at(field_mutated, sidx) do
          {claimed, copies}
        else
          case next_ref do
            {:node, nid} when not is_map_key(claimed, nid) ->
              {Map.put(claimed, nid, sidx), copies}

            other ->
              {claimed, copies ++ [{other, sidx}]}
          end
        end
      end)

    # Scratch slots for nodes not directly written to a NxtField.
    scratch_nodes = Enum.reject(needed_node_ids, &Map.has_key?(node_to_nxt_field, &1))
    node_to_scratch = scratch_nodes |> Enum.with_index() |> Map.new()

    resolve_ref = fn
      {:field, orig_f} ->
        {:cur_field, Map.fetch!(field_remap, orig_f)}

      :acts ->
        :acts

      {:node, nid} ->
        case Map.fetch(node_to_nxt_field, nid) do
          {:ok, sidx} -> {:nxt_field, sidx}
          :error -> {:scratch, Map.fetch!(node_to_scratch, nid)}
        end
    end

    ops =
      Enum.map(needed_node_ids, fn nid ->
        node = Map.fetch!(nodes_by_id, nid)

        %{
          kernel: node.kernel,
          inputs: Enum.map(node.inputs, resolve_ref),
          scalars: node.scalars,
          out: resolve_ref.({:node, nid})
        }
      end)

    post_copies =
      Enum.map(post_copies_raw, fn {src, dst_sidx} ->
        {resolve_ref.(src), dst_sidx}
      end)

    env_kernels =
      ops
      |> Enum.map(& &1.kernel)
      |> Enum.uniq()
      |> Enum.map(fn kname -> {kname, Map.fetch!(kernel_map, kname).ro_count} end)

    {:ok,
     %{
       num_state_fields: length(needed_fields),
       field_mutated: field_mutated,
       field_defaults: field_defaults,
       num_dims: host.num_dims,
       dim_to_state: dim_to_state,
       safe_box: host.safe_box,
       num_scratch: length(scratch_nodes),
       reward_buf: resolve_ref.(raw_dag.reward_ref),
       env_kernels: env_kernels,
       ops: ops,
       post_copies: post_copies
     }}
  end

  defp close_needed_fields(fields, next_fields, nodes_by_id) do
    added =
      Enum.reduce(fields, fields, fn f, acc ->
        ref = Enum.at(next_fields, f)
        MapSet.union(acc, collect_ref_fields(ref, nodes_by_id))
      end)

    if MapSet.size(added) == MapSet.size(fields) do
      fields
    else
      close_needed_fields(added, next_fields, nodes_by_id)
    end
  end

  defp collect_ref_fields(ref, nodes_by_id) do
    do_collect_ref_fields(ref, nodes_by_id, MapSet.new(), MapSet.new()) |> elem(0)
  end

  defp do_collect_ref_fields({:field, f}, _nodes, fields, seen),
    do: {MapSet.put(fields, f), seen}

  defp do_collect_ref_fields(:acts, _nodes, fields, seen), do: {fields, seen}

  defp do_collect_ref_fields({:node, nid}, nodes_by_id, fields, seen) do
    if MapSet.member?(seen, nid) do
      {fields, seen}
    else
      node = Map.fetch!(nodes_by_id, nid)
      seen1 = MapSet.put(seen, nid)

      Enum.reduce(node.inputs, {fields, seen1}, fn inp, {fs, sn} ->
        do_collect_ref_fields(inp, nodes_by_id, fs, sn)
      end)
    end
  end

  defp collect_ref_nodes({:node, nid}, nodes_by_id, acc) do
    if MapSet.member?(acc, nid) do
      acc
    else
      node = Map.fetch!(nodes_by_id, nid)
      acc1 = Enum.reduce(node.inputs, acc, &collect_ref_nodes(&1, nodes_by_id, &2))
      MapSet.put(acc1, nid)
    end
  end

  defp collect_ref_nodes(_, _nodes_by_id, acc), do: acc

  defp peel_lams(term, acc \\ [])
  defp peel_lams({:lam, q, ty, name, body}, acc), do: peel_lams(body, [{q, ty, name} | acc])
  defp peel_lams(body, acc), do: {Enum.reverse(acc), body}

  defp spine(term, acc \\ [])
  defp spine({:app, f, a}, acc), do: spine(f, [a | acc])
  defp spine({:var, name}, acc), do: {name, acc}
  defp spine({:def, name}, acc), do: {name, acc}
  defp spine(_, _), do: nil

  defp nat_lit(:ze), do: {:ok, 0}
  defp nat_lit(n) when is_integer(n) and n >= 0, do: {:ok, n}
  defp nat_lit({:nat, n}) when is_integer(n) and n >= 0, do: {:ok, n}

  defp nat_lit({:su, n}) do
    case nat_lit(n) do
      {:ok, k} -> {:ok, k + 1}
      :error -> :error
    end
  end

  defp nat_lit(_), do: :error

  # ---------------------------------------------------------------------------
  # Muro-Emitted WGSL Staging, Concurrent-Safe Crate Build, and Adapter Probe
  # ---------------------------------------------------------------------------

  defp prepare_runner(host, plan, opts) do
    shared = shared_tmp_dir()
    runner_src = rust_runner_source()

    runner_hash =
      :crypto.hash(:sha256, runner_src)
      |> Base.encode16(case: :lower)
      |> String.slice(0, 16)

    bin_name = "muro_synth_gpu_eval_#{runner_hash}"
    crate_dir = Path.join(shared, "muro_synth_gpu_crate_#{runner_hash}")
    target_dir = Path.join(shared, "muro_gpu_target")
    bin_path = Path.join([target_dir, "release", bin_name])

    with {:ok, bin} <-
           ensure_runner_binary(crate_dir, target_dir, bin_name, bin_path, runner_src, opts),
         {:ok, adapter} <- probe_adapter(bin),
         {:ok, plan_path} <- stage_wgsl_and_plan(host, plan, shared) do
      {:ok,
       %{
         bin: bin,
         plan_path: plan_path,
         adapter: adapter,
         plan: plan,
         env_kernels: Enum.map(plan.env_kernels, &elem(&1, 0)),
         eval_kernels: @eval_kernel_names,
         action_u32: host.gpu.action_u32,
         target_rate_num: host.target_rate_num,
         target_rate_den: host.target_rate_den
       }}
    else
      _ -> :unavailable
    end
  end

  defp ensure_runner_binary(crate_dir, target_dir, bin_name, bin_path, runner_src, opts) do
    cond do
      File.regular?(bin_path) ->
        {:ok, bin_path}

      not Keyword.get(opts, :build_runner, true) ->
        :unavailable

      not gpu_driver_likely_available?(opts) ->
        :unavailable

      true ->
        File.mkdir_p!(target_dir)

        case with_file_lock(crate_dir, fn ->
               if File.regular?(bin_path) do
                 true
               else
                 build_runner_crate_atomic(crate_dir, target_dir, bin_name, runner_src)
               end
             end) do
          true ->
            if File.regular?(bin_path), do: {:ok, bin_path}, else: :unavailable

          _ ->
            :unavailable
        end
    end
  end

  @doc false
  def gpu_driver_likely_available?(opts \\ []) do
    case Keyword.get(opts, :driver_probe) do
      fun when is_function(fun, 0) ->
        fun.()

      _ ->
        case :os.type() do
          {:unix, :linux} -> linux_gpu_driver_present?()
          _ -> true
        end
    end
  end

  defp linux_gpu_driver_present? do
    env_icd? =
      Enum.any?(~w(VK_ICD_FILENAMES VK_DRIVER_FILES), fn var ->
        case System.get_env(var) do
          val when is_binary(val) and val != "" -> true
          _ -> false
        end
      end)

    icd_dirs = [
      "/usr/share/vulkan/icd.d",
      "/etc/vulkan/icd.d",
      "/usr/local/share/vulkan/icd.d",
      Path.expand("~/.config/vulkan/icd.d")
    ]

    icd_file? =
      Enum.any?(icd_dirs, fn dir ->
        case File.ls(dir) do
          {:ok, files} -> Enum.any?(files, &String.ends_with?(&1, ".json"))
          _ -> false
        end
      end)

    dri_device? =
      case File.ls("/dev/dri") do
        {:ok, entries} ->
          Enum.any?(
            entries,
            &(String.starts_with?(&1, "renderD") or String.starts_with?(&1, "card"))
          )

        _ ->
          false
      end

    env_icd? or icd_file? or dri_device?
  end

  defp build_runner_crate_atomic(crate_dir, target_dir, bin_name, runner_src) do
    staging = "#{crate_dir}.stage-#{System.pid()}-#{System.unique_integer([:positive])}"

    try do
      File.mkdir_p!(Path.join(staging, "src/bin"))
      File.write!(Path.join(staging, "Cargo.toml"), runner_cargo_toml(bin_name))
      File.write!(Path.join(staging, "src/lib.rs"), "")
      File.write!(Path.join([staging, "src/bin", "#{bin_name}.rs"]), runner_src)

      case publish_dir(staging, crate_dir) do
        :ok ->
          env =
            System.get_env()
            |> Map.put("CARGO_TARGET_DIR", target_dir)
            |> Map.to_list()

          case System.cmd(
                 "cargo",
                 ["build", "--quiet", "--release", "--bin", bin_name],
                 cd: crate_dir,
                 stderr_to_stdout: true,
                 env: env
               ) do
            {_, 0} -> true
            _ -> false
          end

        {:error, _} ->
          false
      end
    after
      File.rm_rf(staging)
    end
  end

  defp probe_adapter(bin_path) do
    case System.cmd(bin_path, ["--probe"], stderr_to_stdout: true) do
      {out, 0} ->
        adapter =
          out
          |> String.split("\n", trim: true)
          |> Enum.find_value("wgpu", fn line ->
            case String.split(line, "GPU_ADAPTER=", parts: 2) do
              [_, name] -> String.trim(name)
              _ -> nil
            end
          end)

        {:ok, adapter}

      _ ->
        :unavailable
    end
  end

  defp stage_wgsl_and_plan(host, plan, shared) do
    tmp_stage =
      Path.join(
        shared,
        "muro_synth_wgsl_stage_#{System.pid()}_#{System.unique_integer([:positive])}"
      )

    try do
      env_stage = Path.join(tmp_stage, "env")
      eval_stage = Path.join(tmp_stage, "eval")
      File.mkdir_p!(env_stage)
      File.mkdir_p!(eval_stage)

      # 1. Emit the environment book's WGSL kernels via Muro.Emit.Wgsl.write/3.
      {:ok, _} = Muro.Emit.Wgsl.write(host.book, "muro_synth_env", env_stage)

      # 2. Check and emit the generic rollout control/bounds/64-bit-accum book
      #    via Muro.Load.file/1 and Muro.Emit.Wgsl.write/3.
      eval_muro = Path.join(tmp_stage, "gpu_eval_kernels.muro")
      File.write!(eval_muro, @eval_kernels_source)

      with {:ok, eval_book} <- Muro.Load.file(eval_muro),
           {:ok, _} <- Muro.Emit.Wgsl.write(eval_book, "muro_synth_eval", eval_stage) do
        env_kdir = Path.join(env_stage, "kernels")
        eval_kdir = Path.join(eval_stage, "kernels")

        env_names = Enum.map(plan.env_kernels, &elem(&1, 0))

        all_exist? =
          Enum.all?(env_names, &File.regular?(Path.join(env_kdir, &1 <> ".wgsl"))) and
            Enum.all?(@eval_kernel_names, &File.regular?(Path.join(eval_kdir, &1 <> ".wgsl")))

        if not all_exist? do
          :unavailable
        else
          # Content hash over all emitted WGSL shaders + plan structure.
          hash_ctx =
            Enum.reduce(env_names, :crypto.hash_init(:sha256), fn name, h ->
              body = File.read!(Path.join(env_kdir, name <> ".wgsl"))
              :crypto.hash_update(h, "env:" <> name <> "\0" <> body <> "\0")
            end)

          hash_ctx =
            Enum.reduce(@eval_kernel_names, hash_ctx, fn name, h ->
              body = File.read!(Path.join(eval_kdir, name <> ".wgsl"))
              :crypto.hash_update(h, "eval:" <> name <> "\0" <> body <> "\0")
            end)

          plan_hash =
            hash_ctx
            |> :crypto.hash_update(:erlang.term_to_binary(plan, [:deterministic]))
            |> :crypto.hash_final()
            |> Base.encode16(case: :lower)
            |> String.slice(0, 16)

          cache_dir = Path.join(shared, "muro_synth_wgsl_cache_#{plan_hash}")
          plan_path = Path.join(cache_dir, "plan.bin")

          case with_file_lock(cache_dir, fn ->
                 if File.regular?(plan_path) do
                   :ok
                 else
                   stage_pub =
                     "#{cache_dir}.stage-#{System.pid()}-#{System.unique_integer([:positive])}"

                   try do
                     pub_env = Path.join(stage_pub, "env")
                     pub_eval = Path.join(stage_pub, "eval")
                     File.mkdir_p!(pub_env)
                     File.mkdir_p!(pub_eval)

                     for name <- env_names do
                       File.cp!(
                         Path.join(env_kdir, name <> ".wgsl"),
                         Path.join(pub_env, name <> ".wgsl")
                       )
                     end

                     for name <- @eval_kernel_names do
                       File.cp!(
                         Path.join(eval_kdir, name <> ".wgsl"),
                         Path.join(pub_eval, name <> ".wgsl")
                       )
                     end

                     plan_bin =
                       encode_plan_bin(
                         plan,
                         Path.join(cache_dir, "env"),
                         Path.join(cache_dir, "eval")
                       )

                     File.write!(Path.join(stage_pub, "plan.bin"), plan_bin)

                     publish_dir(stage_pub, cache_dir)
                   after
                     File.rm_rf(stage_pub)
                   end
                 end
               end) do
            :ok -> {:ok, plan_path}
            _ -> :unavailable
          end
        end
      else
        _ -> :unavailable
      end
    after
      File.rm_rf(tmp_stage)
    end
  end

  defp encode_plan_bin(plan, env_dir, eval_dir) do
    eval_ro = %{
      "batchCopy" => 1,
      "batchInBounds" => 1,
      "batchCheckDim" => 2,
      "batchInitFail" => 1,
      "batchUpdateFail" => 2,
      "batchMaskReward" => 2,
      "batchAddLo" => 2,
      "batchAddCarry" => 2
    }

    env_entries =
      Enum.map(plan.env_kernels, fn {name, ro} ->
        {name, ro, Path.join(env_dir, name <> ".wgsl")}
      end)

    eval_entries =
      Enum.map(@eval_kernel_names, fn name ->
        {"eval:" <> name, Map.fetch!(eval_ro, name), Path.join(eval_dir, name <> ".wgsl")}
      end)

    all_entries = env_entries ++ eval_entries
    kernel_idx = all_entries |> Enum.with_index() |> Map.new(fn {{k, _, _}, i} -> {k, i} end)

    kernels_bin = [
      <<length(all_entries)::little-unsigned-32>>,
      Enum.map(all_entries, fn {_name, ro, path} ->
        <<ro::little-unsigned-32, byte_size(path)::little-unsigned-32, path::binary>>
      end)
    ]

    eval_ids_bin =
      for name <- @eval_kernel_names, into: <<>> do
        idx = Map.fetch!(kernel_idx, "eval:" <> name)
        <<idx::little-unsigned-32>>
      end

    state_bin = [
      <<plan.num_state_fields::little-unsigned-32>>,
      for(m <- plan.field_mutated, into: <<>>, do: <<if(m, do: 1, else: 0)::little-unsigned-32>>),
      for(v <- plan.field_defaults, into: <<>>, do: <<v::little-unsigned-32>>),
      <<plan.num_dims::little-unsigned-32>>,
      for(s <- plan.dim_to_state, into: <<>>, do: <<s::little-unsigned-32>>),
      for(
        {lo, hi} <- plan.safe_box,
        into: <<>>,
        do: <<lo::little-unsigned-32, hi::little-unsigned-32>>
      ),
      <<plan.num_scratch::little-unsigned-32>>,
      encode_buf_ref(plan.reward_buf)
    ]

    ops_bin = [
      <<length(plan.ops)::little-unsigned-32>>,
      Enum.map(plan.ops, fn op ->
        kidx = Map.fetch!(kernel_idx, op.kernel)

        [
          <<kidx::little-unsigned-32>>,
          <<length(op.inputs)::little-unsigned-32>>,
          Enum.map(op.inputs, &encode_buf_ref/1),
          <<length(op.scalars)::little-unsigned-32>>,
          for(sc <- op.scalars, into: <<>>, do: <<sc::little-unsigned-32>>),
          encode_buf_ref(op.out)
        ]
      end)
    ]

    copies_bin = [
      <<length(plan.post_copies)::little-unsigned-32>>,
      Enum.map(plan.post_copies, fn {src_ref, dst_field} ->
        [encode_buf_ref(src_ref), <<dst_field::little-unsigned-32>>]
      end)
    ]

    IO.iodata_to_binary([kernels_bin, eval_ids_bin, state_bin, ops_bin, copies_bin])
  end

  defp encode_buf_ref({:cur_field, idx}), do: <<0::little-unsigned-32, idx::little-unsigned-32>>
  defp encode_buf_ref({:nxt_field, idx}), do: <<1::little-unsigned-32, idx::little-unsigned-32>>
  defp encode_buf_ref({:scratch, idx}), do: <<2::little-unsigned-32, idx::little-unsigned-32>>
  defp encode_buf_ref(:acts), do: <<3::little-unsigned-32, 0::little-unsigned-32>>

  # ---------------------------------------------------------------------------
  # Atomic Directory Lock & Publish (Concurrent-Process Safe)
  # ---------------------------------------------------------------------------

  @doc false
  def with_file_lock(path, fun, wait_ms \\ 300_000)
      when is_binary(path) and is_function(fun, 0) do
    File.mkdir_p!(Path.dirname(path))
    lock = path <> ".lock"
    deadline = System.monotonic_time(:millisecond) + wait_ms
    acquire_lock(lock, fun, deadline)
  end

  defp acquire_lock(lock, fun, deadline) do
    case File.mkdir(lock) do
      :ok ->
        File.write(Path.join(lock, "pid"), System.pid())

        try do
          fun.()
        after
          File.rm_rf(lock)
        end

      {:error, :eexist} ->
        maybe_break_stale_lock(lock)

        if System.monotonic_time(:millisecond) >= deadline do
          :timeout
        else
          Process.sleep(100)
          acquire_lock(lock, fun, deadline)
        end

      {:error, _} ->
        :timeout
    end
  end

  defp maybe_break_stale_lock(lock) do
    content =
      case File.read(Path.join(lock, "pid")) do
        {:ok, pid} -> String.trim(pid)
        {:error, _} -> ""
      end

    if Regex.match?(~r/\A\d+\z/, content) do
      if not os_process_alive?(content), do: File.rm_rf(lock)
    else
      case File.lstat(lock, time: :posix) do
        {:ok, %File.Stat{mtime: mtime}} when mtime != nil ->
          if System.os_time(:second) - mtime > @lock_grace_s, do: File.rm_rf(lock)

        _ ->
          :ok
      end
    end

    :ok
  end

  defp os_process_alive?(pid) do
    kill = System.find_executable("kill") || "/bin/kill"

    case System.cmd(kill, ["-0", pid], stderr_to_stdout: true, env: [{"LC_ALL", "C"}]) do
      {_, 0} -> true
      {out, _} -> not String.contains?(String.downcase(out), "no such process")
    end
  rescue
    _ -> true
  end

  @doc false
  def publish_dir(staging, target) do
    case File.rename(staging, target) do
      :ok ->
        :ok

      {:error, _first} ->
        case File.rm_rf(target) do
          {:ok, _} -> File.rename(staging, target)
          {:error, reason, _} -> {:error, reason}
        end
    end
  end

  # ---------------------------------------------------------------------------
  # Batch Execution (Bucketed by {period, steps} with Transposed SoA Schedules)
  # ---------------------------------------------------------------------------

  defp run_gpu_batch(handle, jobs) do
    num_dims = handle.plan.num_dims

    # Precompute each policy's periodic u32 action schedule once (deduplicated).
    sched_cache =
      jobs
      |> Enum.map(&elem(&1, 0))
      |> Enum.uniq()
      |> Map.new(fn pol ->
        per = Cegar.policy_period(pol)

        codes =
          for phi <- 0..(per - 1) do
            act = Cegar.eval_policy_at(pol, phi, [])
            Map.fetch!(handle.action_u32, act)
          end

        {pol, {per, List.to_tuple(codes)}}
      end)

    # Group jobs by {period, steps} while preserving original job index so
    # every bucket has uniform phase `phi` (stepped without `%`) and uniform
    # `tail_start`.
    buckets =
      jobs
      |> Enum.with_index()
      |> Enum.group_by(fn {{pol, _coords, steps}, _idx} ->
        {elem(Map.fetch!(sched_cache, pol), 0), steps}
      end)
      |> Enum.sort_by(fn {{per, steps}, _} -> {per, steps} end)

    {bucket_meta, in_iodata} =
      Enum.map_reduce(buckets, [<<length(buckets)::little-unsigned-32>>], fn {{per, steps},
                                                                              entries},
                                                                             acc ->
        bucket_n = length(entries)
        tail_len = compute_tail_len(steps, per)
        tail_start = max(steps - tail_len, 0)
        tail_n = max(steps - tail_start, 1)

        coords_cols =
          for d <- 0..(num_dims - 1) do
            for {{_pol, coords, _steps}, _idx} <- entries, into: <<>> do
              <<Enum.at(coords, d)::little-unsigned-32>>
            end
          end

        sched_cols =
          for phi <- 0..(per - 1) do
            for {{pol, _coords, _steps}, _idx} <- entries, into: <<>> do
              {_per, tup} = Map.fetch!(sched_cache, pol)
              <<elem(tup, phi)::little-unsigned-32>>
            end
          end

        chunk = [
          <<bucket_n::little-unsigned-32, per::little-unsigned-32, steps::little-unsigned-32,
            tail_start::little-unsigned-32>>,
          coords_cols,
          sched_cols
        ]

        indices = Enum.map(entries, &elem(&1, 1))
        {{indices, tail_n}, [acc, chunk]}
      end)

    tmp_base =
      Path.join(System.tmp_dir!(), "muro_gpu_eval_#{System.unique_integer([:positive])}")

    in_path = tmp_base <> ".in"
    out_path = tmp_base <> ".out"

    try do
      File.write!(in_path, in_iodata)

      case System.cmd(handle.bin, [handle.plan_path, in_path, out_path], stderr_to_stdout: true) do
        {_, 0} ->
          raw = File.read!(out_path)

          parse_gpu_results(
            raw,
            bucket_meta,
            length(jobs),
            handle.target_rate_num,
            handle.target_rate_den
          )

        {err_out, code} ->
          {:error, {:gpu_exit, code, err_out}}
      end
    after
      File.rm(in_path)
      File.rm(out_path)
    end
  end

  defp parse_gpu_results(raw, bucket_meta, total_jobs, target_num, target_den) do
    expected_bytes = total_jobs * 20

    if byte_size(raw) != expected_bytes do
      {:error, {:bad_output_size, byte_size(raw), expected_bytes}}
    else
      flat_meta =
        Enum.flat_map(bucket_meta, fn {indices, tail_n} ->
          Enum.map(indices, fn orig_idx -> {orig_idx, tail_n} end)
        end)

      by_idx = decode_stats(raw, flat_meta, target_num, target_den, %{})
      results = Enum.map(0..(total_jobs - 1), &Map.fetch!(by_idx, &1))
      {:ok, results}
    end
  end

  defp decode_stats(<<>>, [], _tnum, _tden, acc), do: acc

  defp decode_stats(
         <<failed::little-unsigned-32, tot_lo::little-unsigned-32, tot_hi::little-unsigned-32,
           tail_lo::little-unsigned-32, tail_hi::little-unsigned-32, rest::binary>>,
         [{orig_idx, tail_n} | meta_rest],
         tnum,
         tden,
         acc
       ) do
    total_rew = tot_hi <<< 32 ||| tot_lo
    tail_rew = tail_hi <<< 32 ||| tail_lo

    res =
      cond do
        failed != @u32_max ->
          {:fail_safe, failed}

        tail_rew * tden < tail_n * tnum ->
          {:fail_rate, tail_rew, tail_n}

        true ->
          {:ok, total_rew, tail_rew, tail_n}
      end

    decode_stats(rest, meta_rest, tnum, tden, Map.put(acc, orig_idx, res))
  end

  defp compute_tail_len(steps, period) do
    if steps >= 4 * period do
      periods_in_tail = max(2, div(div(steps, 4), period))
      periods_in_tail * period
    else
      if steps >= period, do: div(steps, period) * period, else: max(steps, 1)
    end
  end

  defp shared_tmp_dir do
    System.get_env("MURO_TEST_SHARED_TMP") ||
      System.get_env("TMPDIR") ||
      System.tmp_dir!()
  end

  defp runner_cargo_toml(bin_name) do
    """
    [package]
    name = "#{bin_name}"
    version = "0.0.0"
    edition = "2021"
    rust-version = "1.87"
    publish = false

    [dependencies]
    pollster = "=0.4.0"
    wgpu = "=31.0.1"
    """
  end

  # Generic wgpu host runner executing only Muro-emitted WGSL shader files
  # loaded from disk per `plan.bin`. Contains zero WGSL source code.
  defp rust_runner_source do
    """
    use std::env;
    use std::fs;
    use std::process;

    const CHUNK_LANES: usize = 4096;
    const WG_SIZE: usize = 64;
    const BATCH_STEPS: usize = 50;
    const SAFE_SENTINEL: u32 = 0xFFFF_FFFF;

    #[derive(Clone, Copy, Debug)]
    enum BufRef {
        CurField(usize),
        NxtField(usize),
        Scratch(usize),
        Acts,
    }

    struct KernelSpec {
        ro_count: usize,
        path: String,
    }

    struct DagOp {
        kernel_idx: usize,
        inputs: Vec<BufRef>,
        scalars: Vec<u32>,
        out: BufRef,
    }

    struct Plan {
        kernels: Vec<KernelSpec>,
        k_copy: usize,
        k_in_bounds: usize,
        k_check_dim: usize,
        k_init_fail: usize,
        k_update_fail: usize,
        k_mask_reward: usize,
        k_add_lo: usize,
        k_add_carry: usize,
        num_state_fields: usize,
        field_mutated: Vec<bool>,
        field_defaults: Vec<u32>,
        num_dims: usize,
        dim_to_state: Vec<usize>,
        safe_bounds: Vec<(u32, u32)>,
        num_scratch: usize,
        reward_buf: BufRef,
        ops: Vec<DagOp>,
        post_copies: Vec<(BufRef, usize)>,
    }

    struct Bucket {
        n: usize,
        period: usize,
        steps: usize,
        tail_start: usize,
        init_coords: Vec<Vec<u32>>,
        sched_cols: Vec<Vec<u32>>,
    }

    fn read_u32(bytes: &[u8], pos: &mut usize) -> u32 {
        let b = &bytes[*pos..*pos + 4];
        *pos += 4;
        u32::from_le_bytes([b[0], b[1], b[2], b[3]])
    }

    fn read_string(bytes: &[u8], pos: &mut usize) -> String {
        let len = read_u32(bytes, pos) as usize;
        let s = String::from_utf8(bytes[*pos..*pos + len].to_vec()).expect("utf8 path");
        *pos += len;
        s
    }

    fn read_buf_ref(bytes: &[u8], pos: &mut usize) -> BufRef {
        let tag = read_u32(bytes, pos);
        let idx = read_u32(bytes, pos) as usize;
        match tag {
            0 => BufRef::CurField(idx),
            1 => BufRef::NxtField(idx),
            2 => BufRef::Scratch(idx),
            3 => BufRef::Acts,
            _ => panic!("invalid buf_ref tag {tag}"),
        }
    }

    fn read_u32_vec(bytes: &[u8], pos: &mut usize, count: usize) -> Vec<u32> {
        let mut out = Vec::with_capacity(count);
        for _ in 0..count {
            out.push(read_u32(bytes, pos));
        }
        out
    }

    fn parse_plan(bytes: &[u8]) -> Plan {
        let mut pos = 0usize;
        let num_kernels = read_u32(bytes, &mut pos) as usize;
        let mut kernels = Vec::with_capacity(num_kernels);
        for _ in 0..num_kernels {
            let ro_count = read_u32(bytes, &mut pos) as usize;
            let path = read_string(bytes, &mut pos);
            kernels.push(KernelSpec { ro_count, path });
        }

        let k_copy = read_u32(bytes, &mut pos) as usize;
        let k_in_bounds = read_u32(bytes, &mut pos) as usize;
        let k_check_dim = read_u32(bytes, &mut pos) as usize;
        let k_init_fail = read_u32(bytes, &mut pos) as usize;
        let k_update_fail = read_u32(bytes, &mut pos) as usize;
        let k_mask_reward = read_u32(bytes, &mut pos) as usize;
        let k_add_lo = read_u32(bytes, &mut pos) as usize;
        let k_add_carry = read_u32(bytes, &mut pos) as usize;

        let num_state_fields = read_u32(bytes, &mut pos) as usize;
        let field_mutated: Vec<bool> = (0..num_state_fields)
            .map(|_| read_u32(bytes, &mut pos) != 0)
            .collect();
        let field_defaults = read_u32_vec(bytes, &mut pos, num_state_fields);

        let num_dims = read_u32(bytes, &mut pos) as usize;
        let dim_to_state: Vec<usize> = (0..num_dims)
            .map(|_| read_u32(bytes, &mut pos) as usize)
            .collect();
        let mut safe_bounds = Vec::with_capacity(num_dims);
        for _ in 0..num_dims {
            let lo = read_u32(bytes, &mut pos);
            let hi = read_u32(bytes, &mut pos);
            safe_bounds.push((lo, hi));
        }

        let num_scratch = read_u32(bytes, &mut pos) as usize;
        let reward_buf = read_buf_ref(bytes, &mut pos);

        let num_ops = read_u32(bytes, &mut pos) as usize;
        let mut ops = Vec::with_capacity(num_ops);
        for _ in 0..num_ops {
            let kernel_idx = read_u32(bytes, &mut pos) as usize;
            let num_inputs = read_u32(bytes, &mut pos) as usize;
            let mut inputs = Vec::with_capacity(num_inputs);
            for _ in 0..num_inputs {
                inputs.push(read_buf_ref(bytes, &mut pos));
            }
            let num_scalars = read_u32(bytes, &mut pos) as usize;
            let scalars = read_u32_vec(bytes, &mut pos, num_scalars);
            let out = read_buf_ref(bytes, &mut pos);
            ops.push(DagOp {
                kernel_idx,
                inputs,
                scalars,
                out,
            });
        }

        let num_post_copies = read_u32(bytes, &mut pos) as usize;
        let mut post_copies = Vec::with_capacity(num_post_copies);
        for _ in 0..num_post_copies {
            let src = read_buf_ref(bytes, &mut pos);
            let dst = read_u32(bytes, &mut pos) as usize;
            post_copies.push((src, dst));
        }

        Plan {
            kernels,
            k_copy,
            k_in_bounds,
            k_check_dim,
            k_init_fail,
            k_update_fail,
            k_mask_reward,
            k_add_lo,
            k_add_carry,
            num_state_fields,
            field_mutated,
            field_defaults,
            num_dims,
            dim_to_state,
            safe_bounds,
            num_scratch,
            reward_buf,
            ops,
            post_copies,
        }
    }

    fn parse_buckets(bytes: &[u8], num_dims: usize) -> Vec<Bucket> {
        let mut pos = 0usize;
        let num_buckets = read_u32(bytes, &mut pos) as usize;
        let mut buckets = Vec::with_capacity(num_buckets);
        for _ in 0..num_buckets {
            let n = read_u32(bytes, &mut pos) as usize;
            let period = read_u32(bytes, &mut pos) as usize;
            let steps = read_u32(bytes, &mut pos) as usize;
            let tail_start = read_u32(bytes, &mut pos) as usize;
            let mut init_coords = Vec::with_capacity(num_dims);
            for _ in 0..num_dims {
                init_coords.push(read_u32_vec(bytes, &mut pos, n));
            }
            let mut sched_cols = Vec::with_capacity(period);
            for _ in 0..period {
                sched_cols.push(read_u32_vec(bytes, &mut pos, n));
            }
            buckets.push(Bucket {
                n,
                period,
                steps,
                tail_start,
                init_coords,
                sched_cols,
            });
        }
        buckets
    }

    fn le_words(words: &[u32]) -> Vec<u8> {
        let mut out = Vec::with_capacity(words.len() * 4);
        for w in words {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out
    }

    fn read_u32_slice(bytes: &[u8]) -> Vec<u32> {
        bytes
            .chunks_exact(4)
            .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
            .collect()
    }

    fn open_device() -> Option<(wgpu::AdapterInfo, wgpu::Device, wgpu::Queue)> {
        pollster::block_on(async {
            let instance = wgpu::Instance::default();
            let adapter = instance
                .request_adapter(&wgpu::RequestAdapterOptions::default())
                .await
                .ok()?;
            let info = adapter.get_info();
            let (device, queue) = adapter
                .request_device(&wgpu::DeviceDescriptor::default())
                .await
                .ok()?;
            Some((info, device, queue))
        })
    }

    fn make_bgl(device: &wgpu::Device, label: &str, ro_count: usize) -> wgpu::BindGroupLayout {
        let mut entries = vec![wgpu::BindGroupLayoutEntry {
            binding: 0,
            visibility: wgpu::ShaderStages::COMPUTE,
            ty: wgpu::BindingType::Buffer {
                ty: wgpu::BufferBindingType::Uniform,
                has_dynamic_offset: false,
                min_binding_size: None,
            },
            count: None,
        }];
        for i in 0..ro_count {
            entries.push(wgpu::BindGroupLayoutEntry {
                binding: (i + 1) as u32,
                visibility: wgpu::ShaderStages::COMPUTE,
                ty: wgpu::BindingType::Buffer {
                    ty: wgpu::BufferBindingType::Storage { read_only: true },
                    has_dynamic_offset: false,
                    min_binding_size: None,
                },
                count: None,
            });
        }
        entries.push(wgpu::BindGroupLayoutEntry {
            binding: (ro_count + 1) as u32,
            visibility: wgpu::ShaderStages::COMPUTE,
            ty: wgpu::BindingType::Buffer {
                ty: wgpu::BufferBindingType::Storage { read_only: false },
                has_dynamic_offset: false,
                min_binding_size: None,
            },
            count: None,
        });
        device.create_bind_group_layout(&wgpu::BindGroupLayoutDescriptor {
            label: Some(label),
            entries: &entries,
        })
    }

    fn make_pipeline(
        device: &wgpu::Device,
        label: &str,
        wgsl: &str,
        bgl: &wgpu::BindGroupLayout,
    ) -> wgpu::ComputePipeline {
        let layout = device.create_pipeline_layout(&wgpu::PipelineLayoutDescriptor {
            label: Some(label),
            bind_group_layouts: &[Some(bgl)],
            immediate_size: 0,
        });
        let module = device.create_shader_module(wgpu::ShaderModuleDescriptor {
            label: Some(label),
            source: wgpu::ShaderSource::Wgsl(wgsl.into()),
        });
        device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
            label: Some(label),
            layout: Some(&layout),
            module: &module,
            entry_point: Some("main"),
            compilation_options: Default::default(),
            cache: None,
        })
    }

    fn make_uniform(
        device: &wgpu::Device,
        queue: &wgpu::Queue,
        label: &str,
        n: u32,
        scalars: &[u32],
    ) -> wgpu::Buffer {
        let mut words = Vec::with_capacity(scalars.len() + 4);
        words.push(n);
        words.extend_from_slice(scalars);
        while words.len() % 4 != 0 {
            words.push(0);
        }
        let buf = device.create_buffer(&wgpu::BufferDescriptor {
            label: Some(label),
            size: (words.len() * 4) as u64,
            usage: wgpu::BufferUsages::UNIFORM | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });
        queue.write_buffer(&buf, 0, &le_words(&words));
        buf
    }

    fn make_bg(
        device: &wgpu::Device,
        bgl: &wgpu::BindGroupLayout,
        uniform: &wgpu::Buffer,
        bufs: &[&wgpu::Buffer],
    ) -> wgpu::BindGroup {
        let mut entries = Vec::with_capacity(bufs.len() + 1);
        entries.push(wgpu::BindGroupEntry {
            binding: 0,
            resource: uniform.as_entire_binding(),
        });
        for (idx, b) in bufs.iter().enumerate() {
            entries.push(wgpu::BindGroupEntry {
                binding: (idx + 1) as u32,
                resource: b.as_entire_binding(),
            });
        }
        device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: None,
            layout: bgl,
            entries: &entries,
        })
    }

    fn read_buf(
        device: &wgpu::Device,
        queue: &wgpu::Queue,
        src: &wgpu::Buffer,
        len_u32: usize,
    ) -> Vec<u32> {
        let bytes = (len_u32 * 4) as u64;
        let staging = device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("staging"),
            size: bytes,
            usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });
        let mut enc = device.create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
        enc.copy_buffer_to_buffer(src, 0, &staging, 0, bytes);
        queue.submit(Some(enc.finish()));
        let slice = staging.slice(..);
        let (tx, rx) = std::sync::mpsc::channel();
        slice.map_async(wgpu::MapMode::Read, move |res| {
            let _ = tx.send(res);
        });
        let _ = device.poll(wgpu::PollType::Wait {
            submission_index: None,
            timeout: None,
        });
        rx.recv().expect("map recv").expect("map ok");
        let view = slice.get_mapped_range().expect("mapped range");
        let words = read_u32_slice(&view);
        drop(view);
        staging.unmap();
        words
    }

    fn resolve_buf<'a>(
        r: BufRef,
        parity: usize,
        field_mutated: &[bool],
        fields_a: &'a [wgpu::Buffer],
        fields_b: &'a [wgpu::Buffer],
        scratch: &'a [wgpu::Buffer],
        acts: &'a wgpu::Buffer,
    ) -> &'a wgpu::Buffer {
        match r {
            BufRef::CurField(f) => {
                if !field_mutated[f] || parity == 0 {
                    &fields_a[f]
                } else {
                    &fields_b[f]
                }
            }
            BufRef::NxtField(f) => {
                if !field_mutated[f] || parity == 1 {
                    &fields_a[f]
                } else {
                    &fields_b[f]
                }
            }
            BufRef::Scratch(s) => &scratch[s],
            BufRef::Acts => acts,
        }
    }

    fn main() {
        let args: Vec<String> = env::args().collect();
        if args.len() == 2 && args[1] == "--probe" {
            let Some((info, _dev, _q)) = open_device() else {
                eprintln!("skipped: no adapter found");
                process::exit(2);
            };
            println!("GPU_ADAPTER={} ({:?})", info.name, info.backend);
            return;
        }
        if args.len() != 4 {
            eprintln!("usage: {} <plan.bin> <in.bin> <out.bin>", args[0]);
            process::exit(1);
        }

        let Some((_info, device, queue)) = open_device() else {
            eprintln!("skipped: no adapter found");
            process::exit(2);
        };

        let plan_bytes = fs::read(&args[1]).expect("read plan");
        let plan = parse_plan(&plan_bytes);
        let in_bytes = fs::read(&args[2]).expect("read input");
        let buckets = parse_buckets(&in_bytes, plan.num_dims);

        let bgl0 = make_bgl(&device, "bgl0", 0);
        let bgl1 = make_bgl(&device, "bgl1", 1);
        let bgl2 = make_bgl(&device, "bgl2", 2);
        let bgl_for = |ro: usize| -> &wgpu::BindGroupLayout {
            match ro {
                0 => &bgl0,
                1 => &bgl1,
                2 => &bgl2,
                _ => panic!("unsupported ro_count {ro}"),
            }
        };

        // Load every WGSL shader emitted verbatim by Muro.Emit.Wgsl.write/3.
        let mut pipes: Vec<wgpu::ComputePipeline> = Vec::with_capacity(plan.kernels.len());
        for ks in &plan.kernels {
            let wgsl = fs::read_to_string(&ks.path)
                .unwrap_or_else(|e| panic!("failed to read Muro-emitted WGSL {}: {e}", ks.path));
            pipes.push(make_pipeline(&device, &ks.path, &wgsl, bgl_for(ks.ro_count)));
        }

        let rw = wgpu::BufferUsages::STORAGE
            | wgpu::BufferUsages::COPY_SRC
            | wgpu::BufferUsages::COPY_DST;

        let total_lanes: usize = buckets.iter().map(|b| b.n).sum();
        let mut all_out: Vec<u32> = Vec::with_capacity(total_lanes * 5);

        for bucket in &buckets {
            if bucket.steps == 0 {
                for _ in 0..bucket.n {
                    all_out.extend_from_slice(&[SAFE_SENTINEL, 0, 0, 0, 0]);
                }
                continue;
            }

            let mut base = 0usize;
            while base < bucket.n {
                let chunk_n = (bucket.n - base).min(CHUNK_LANES);
                let padded_n = chunk_n.div_ceil(WG_SIZE) * WG_SIZE;
                let groups = (padded_n / WG_SIZE) as u32;

                let mk_buf = |label: &str, init: Option<&[u32]>| -> wgpu::Buffer {
                    let b = device.create_buffer(&wgpu::BufferDescriptor {
                        label: Some(label),
                        size: (padded_n * 4) as u64,
                        usage: rw,
                        mapped_at_creation: false,
                    });
                    if let Some(data) = init {
                        queue.write_buffer(&b, 0, &le_words(data));
                    }
                    b
                };

                // Initialize state fields with each field's default padding, then fill active dims.
                let mut init_field_data: Vec<Vec<u32>> = plan
                    .field_defaults
                    .iter()
                    .map(|&def_val| vec![def_val; padded_n])
                    .collect();

                for d in 0..plan.num_dims {
                    let sf = plan.dim_to_state[d];
                    init_field_data[sf][..chunk_n]
                        .copy_from_slice(&bucket.init_coords[d][base..base + chunk_n]);
                }

                let fields_a: Vec<wgpu::Buffer> = (0..plan.num_state_fields)
                    .map(|f| mk_buf("fa", Some(&init_field_data[f])))
                    .collect();
                let fields_b: Vec<wgpu::Buffer> = (0..plan.num_state_fields)
                    .map(|f| {
                        if plan.field_mutated[f] {
                            mk_buf("fb", None)
                        } else {
                            // Unused placeholder for invariant fields (resolved to fields_a).
                            mk_buf("f_unused", None)
                        }
                    })
                    .collect();

                let scratch: Vec<wgpu::Buffer> = (0..plan.num_scratch)
                    .map(|_| mk_buf("sc", None))
                    .collect();

                let sched_bufs: Vec<wgpu::Buffer> = (0..bucket.period)
                    .map(|phi| {
                        let mut v = vec![0u32; padded_n];
                        v[..chunk_n].copy_from_slice(&bucket.sched_cols[phi][base..base + chunk_n]);
                        mk_buf("sched", Some(&v))
                    })
                    .collect();

                let zeros = vec![0u32; padded_n];
                let ok_a = mk_buf("ok_a", None);
                let ok_b = mk_buf("ok_b", None);
                let failed_a = mk_buf("failed_a", None);
                let failed_b = mk_buf("failed_b", None);
                let gated_rew = mk_buf("gated_rew", None);
                let carry_tot = mk_buf("carry_tot", None);
                let carry_tail = mk_buf("carry_tail", None);
                let tot_lo_a = mk_buf("tot_lo_a", Some(&zeros));
                let tot_lo_b = mk_buf("tot_lo_b", None);
                let tot_hi_a = mk_buf("tot_hi_a", Some(&zeros));
                let tot_hi_b = mk_buf("tot_hi_b", None);
                let tail_lo_a = mk_buf("tail_lo_a", Some(&zeros));
                let tail_lo_b = mk_buf("tail_lo_b", None);
                let tail_hi_a = mk_buf("tail_hi_a", Some(&zeros));
                let tail_hi_b = mk_buf("tail_hi_b", None);

                let u_plain = make_uniform(&device, &queue, "u_plain", padded_n as u32, &[]);
                let u_bounds: Vec<wgpu::Buffer> = plan
                    .safe_bounds
                    .iter()
                    .map(|&(lo, hi)| {
                        make_uniform(&device, &queue, "u_bounds", padded_n as u32, &[lo, hi])
                    })
                    .collect();
                let u_ops: Vec<Option<wgpu::Buffer>> = plan
                    .ops
                    .iter()
                    .map(|op| {
                        if op.scalars.is_empty() {
                            None
                        } else {
                            Some(make_uniform(
                                &device,
                                &queue,
                                "u_op",
                                padded_n as u32,
                                &op.scalars,
                            ))
                        }
                    })
                    .collect();
                let u_fail_steps: Vec<wgpu::Buffer> = (0..BATCH_STEPS)
                    .map(|_| make_uniform(&device, &queue, "u_fail", padded_n as u32, &[1]))
                    .collect();

                // Prebuild step-0 initial safe-box check bind groups.
                let mut init_safe_dispatches: Vec<(usize, wgpu::BindGroup)> =
                    Vec::with_capacity(plan.num_dims + 1);
                {
                    let d0_buf = &fields_a[plan.dim_to_state[0]];
                    init_safe_dispatches.push((
                        plan.k_in_bounds,
                        make_bg(&device, &bgl1, &u_bounds[0], &[d0_buf, &ok_a]),
                    ));
                    let mut ok_is_b = false;
                    for d in 1..plan.num_dims {
                        let dim_buf = &fields_a[plan.dim_to_state[d]];
                        let (ok_in, ok_out) = if ok_is_b { (&ok_b, &ok_a) } else { (&ok_a, &ok_b) };
                        init_safe_dispatches.push((
                            plan.k_check_dim,
                            make_bg(&device, &bgl2, &u_bounds[d], &[ok_in, dim_buf, ok_out]),
                        ));
                        ok_is_b = !ok_is_b;
                    }
                    let ok_final = if ok_is_b { &ok_b } else { &ok_a };
                    init_safe_dispatches.push((
                        plan.k_init_fail,
                        make_bg(&device, &bgl1, &u_plain, &[ok_final, &failed_a]),
                    ));
                }

                // Prebuild per-(parity, phi) env DAG + post-copy + bounds-check bind groups.
                let ok_final_is_b = (plan.num_dims - 1) % 2 == 1;
                let ok_final_buf = if ok_final_is_b { &ok_b } else { &ok_a };

                let mut pre_bgs: Vec<Vec<Vec<(usize, wgpu::BindGroup)>>> = Vec::with_capacity(2);
                for parity in 0..2usize {
                    let mut by_phi: Vec<Vec<(usize, wgpu::BindGroup)>> =
                        Vec::with_capacity(bucket.period);
                    for acts in &sched_bufs {
                        let mut list: Vec<(usize, wgpu::BindGroup)> =
                            Vec::with_capacity(plan.ops.len() + plan.post_copies.len() + plan.num_dims);

                        for (op_idx, op) in plan.ops.iter().enumerate() {
                            let ro = plan.kernels[op.kernel_idx].ro_count;
                            let u_buf = u_ops[op_idx].as_ref().unwrap_or(&u_plain);
                            let mut bufs: Vec<&wgpu::Buffer> = Vec::with_capacity(ro + 1);
                            for &inp in &op.inputs {
                                bufs.push(resolve_buf(
                                    inp,
                                    parity,
                                    &plan.field_mutated,
                                    &fields_a,
                                    &fields_b,
                                    &scratch,
                                    acts,
                                ));
                            }
                            bufs.push(resolve_buf(
                                op.out,
                                parity,
                                &plan.field_mutated,
                                &fields_a,
                                &fields_b,
                                &scratch,
                                acts,
                            ));
                            list.push((op.kernel_idx, make_bg(&device, bgl_for(ro), u_buf, &bufs)));
                        }

                        for &(src_ref, dst_f) in &plan.post_copies {
                            let src_buf = resolve_buf(
                                src_ref,
                                parity,
                                &plan.field_mutated,
                                &fields_a,
                                &fields_b,
                                &scratch,
                                acts,
                            );
                            let dst_buf = resolve_buf(
                                BufRef::NxtField(dst_f),
                                parity,
                                &plan.field_mutated,
                                &fields_a,
                                &fields_b,
                                &scratch,
                                acts,
                            );
                            list.push((
                                plan.k_copy,
                                make_bg(&device, &bgl1, &u_plain, &[src_buf, dst_buf]),
                            ));
                        }

                        // Check ALL D dimensions of next state.
                        let d0_buf = resolve_buf(
                            BufRef::NxtField(plan.dim_to_state[0]),
                            parity,
                            &plan.field_mutated,
                            &fields_a,
                            &fields_b,
                            &scratch,
                            acts,
                        );
                        list.push((
                            plan.k_in_bounds,
                            make_bg(&device, &bgl1, &u_bounds[0], &[d0_buf, &ok_a]),
                        ));
                        let mut ok_is_b = false;
                        for d in 1..plan.num_dims {
                            let dim_buf = resolve_buf(
                                BufRef::NxtField(plan.dim_to_state[d]),
                                parity,
                                &plan.field_mutated,
                                &fields_a,
                                &fields_b,
                                &scratch,
                                acts,
                            );
                            let (ok_in, ok_out) =
                                if ok_is_b { (&ok_b, &ok_a) } else { (&ok_a, &ok_b) };
                            list.push((
                                plan.k_check_dim,
                                make_bg(&device, &bgl2, &u_bounds[d], &[ok_in, dim_buf, ok_out]),
                            ));
                            ok_is_b = !ok_is_b;
                        }

                        by_phi.push(list);
                    }
                    pre_bgs.push(by_phi);
                }

                // Prebuild updateFail bind groups for (parity, inner_slot in 0..BATCH_STEPS).
                let mut fail_bgs: Vec<Vec<wgpu::BindGroup>> = Vec::with_capacity(2);
                for parity in 0..2usize {
                    let (f_cur, f_nxt) =
                        if parity == 0 { (&failed_a, &failed_b) } else { (&failed_b, &failed_a) };
                    let mut by_slot = Vec::with_capacity(BATCH_STEPS);
                    for u_fs in &u_fail_steps {
                        by_slot.push(make_bg(&device, &bgl2, u_fs, &[f_cur, ok_final_buf, f_nxt]));
                    }
                    fail_bgs.push(by_slot);
                }

                // Prebuild maskReward + 64-bit total accumulation bind groups for (parity, phi)
                // (reward_buf may theoretically reference Acts).
                let mut tot_bgs: Vec<Vec<Vec<(usize, wgpu::BindGroup)>>> = Vec::with_capacity(2);
                for parity in 0..2usize {
                    let f_now = if parity == 0 { &failed_b } else { &failed_a };
                    let (tl_cur, tl_nxt, th_cur, th_nxt) = if parity == 0 {
                        (&tot_lo_a, &tot_lo_b, &tot_hi_a, &tot_hi_b)
                    } else {
                        (&tot_lo_b, &tot_lo_a, &tot_hi_b, &tot_hi_a)
                    };
                    let mut by_phi = Vec::with_capacity(bucket.period);
                    for acts in &sched_bufs {
                        let rew_buf = resolve_buf(
                            plan.reward_buf,
                            parity,
                            &plan.field_mutated,
                            &fields_a,
                            &fields_b,
                            &scratch,
                            acts,
                        );
                        by_phi.push(vec![
                            (
                                plan.k_mask_reward,
                                make_bg(&device, &bgl2, &u_plain, &[f_now, rew_buf, &gated_rew]),
                            ),
                            (
                                plan.k_add_carry,
                                make_bg(&device, &bgl2, &u_plain, &[tl_cur, &gated_rew, &carry_tot]),
                            ),
                            (
                                plan.k_add_lo,
                                make_bg(&device, &bgl2, &u_plain, &[tl_cur, &gated_rew, tl_nxt]),
                            ),
                            (
                                plan.k_add_lo,
                                make_bg(&device, &bgl2, &u_plain, &[th_cur, &carry_tot, th_nxt]),
                            ),
                        ]);
                    }
                    tot_bgs.push(by_phi);
                }

                // Prebuild 64-bit tail accumulation bind groups for tail_parity in 0..2.
                let mut tail_bgs: Vec<Vec<(usize, wgpu::BindGroup)>> = Vec::with_capacity(2);
                for tail_parity in 0..2usize {
                    let (tl_cur, tl_nxt, th_cur, th_nxt) = if tail_parity == 0 {
                        (&tail_lo_a, &tail_lo_b, &tail_hi_a, &tail_hi_b)
                    } else {
                        (&tail_lo_b, &tail_lo_a, &tail_hi_b, &tail_hi_a)
                    };
                    tail_bgs.push(vec![
                        (
                            plan.k_add_carry,
                            make_bg(&device, &bgl2, &u_plain, &[tl_cur, &gated_rew, &carry_tail]),
                        ),
                        (
                            plan.k_add_lo,
                            make_bg(&device, &bgl2, &u_plain, &[tl_cur, &gated_rew, tl_nxt]),
                        ),
                        (
                            plan.k_add_lo,
                            make_bg(&device, &bgl2, &u_plain, &[th_cur, &carry_tail, th_nxt]),
                        ),
                    ]);
                }

                // Step 0 initial safe-box check.
                {
                    let mut enc =
                        device.create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
                    {
                        let mut pass =
                            enc.begin_compute_pass(&wgpu::ComputePassDescriptor::default());
                        for (kidx, bg) in &init_safe_dispatches {
                            pass.set_pipeline(&pipes[*kidx]);
                            pass.set_bind_group(0, bg, &[]);
                            pass.dispatch_workgroups(groups, 1, 1);
                        }
                    }
                    queue.submit(Some(enc.finish()));
                    let _ = device.poll(wgpu::PollType::Wait {
                        submission_index: None,
                        timeout: None,
                    });
                }

                let mut t = 0usize;
                let mut phi = 0usize;
                let mut tail_parity = 0usize;
                while t < bucket.steps {
                    let end_t = (t + BATCH_STEPS).min(bucket.steps);
                    for (inner, u_fs) in u_fail_steps.iter().enumerate().take(end_t - t) {
                        let fail_step = (t + inner + 1) as u32;
                        queue.write_buffer(
                            u_fs,
                            0,
                            &le_words(&[padded_n as u32, fail_step, 0, 0]),
                        );
                    }

                    let mut enc =
                        device.create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
                    for (inner, step_i) in (t..end_t).enumerate() {
                        let parity = step_i % 2;
                        let mut pass =
                            enc.begin_compute_pass(&wgpu::ComputePassDescriptor::default());

                        for (kidx, bg) in &pre_bgs[parity][phi] {
                            pass.set_pipeline(&pipes[*kidx]);
                            pass.set_bind_group(0, bg, &[]);
                            pass.dispatch_workgroups(groups, 1, 1);
                        }

                        pass.set_pipeline(&pipes[plan.k_update_fail]);
                        pass.set_bind_group(0, &fail_bgs[parity][inner], &[]);
                        pass.dispatch_workgroups(groups, 1, 1);

                        for (kidx, bg) in &tot_bgs[parity][phi] {
                            pass.set_pipeline(&pipes[*kidx]);
                            pass.set_bind_group(0, bg, &[]);
                            pass.dispatch_workgroups(groups, 1, 1);
                        }

                        if step_i >= bucket.tail_start {
                            for (kidx, bg) in &tail_bgs[tail_parity] {
                                pass.set_pipeline(&pipes[*kidx]);
                                pass.set_bind_group(0, bg, &[]);
                                pass.dispatch_workgroups(groups, 1, 1);
                            }
                            tail_parity ^= 1;
                        }

                        // Step phase without `%` / remi.
                        phi = if phi + 1 < bucket.period { phi + 1 } else { 0 };
                    }
                    queue.submit(Some(enc.finish()));
                    let _ = device.poll(wgpu::PollType::Wait {
                        submission_index: None,
                        timeout: None,
                    });
                    t = end_t;
                }

                let final_parity = bucket.steps % 2;
                let f_final = if final_parity == 1 { &failed_b } else { &failed_a };
                let tl_final = if final_parity == 1 { &tot_lo_b } else { &tot_lo_a };
                let th_final = if final_parity == 1 { &tot_hi_b } else { &tot_hi_a };
                let tail_l_final = if tail_parity == 1 { &tail_lo_b } else { &tail_lo_a };
                let tail_h_final = if tail_parity == 1 { &tail_hi_b } else { &tail_hi_a };

                let failed_v = read_buf(&device, &queue, f_final, chunk_n);
                let tot_lo_v = read_buf(&device, &queue, tl_final, chunk_n);
                let tot_hi_v = read_buf(&device, &queue, th_final, chunk_n);
                let tail_lo_v = read_buf(&device, &queue, tail_l_final, chunk_n);
                let tail_hi_v = read_buf(&device, &queue, tail_h_final, chunk_n);

                for i in 0..chunk_n {
                    all_out.push(failed_v[i]);
                    all_out.push(tot_lo_v[i]);
                    all_out.push(tot_hi_v[i]);
                    all_out.push(tail_lo_v[i]);
                    all_out.push(tail_hi_v[i]);
                }

                base += chunk_n;
            }
        }

        fs::write(&args[3], le_words(&all_out)).expect("write output");
    }
    """
  end
end
