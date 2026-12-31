defmodule Muro.Synth.Numeric.Host do
  @moduledoc false

  # Loads a checked numeric environment book, validates its interface
  # (flat or factored actions; survival or graded average-reward objective),
  # compiles its `run` definitions to an isolated Elixir module, and
  # exposes concrete and abstract (box) transition functions for the
  # numeric CEGAR/CEGIS procedure.

  @core_defs ~w(
    State Action Box NList StayOrMove
    num-dims state-bias horizon
    get-dim mk-state init-box safe-box InBoxAt InBox
    step step-box step-box-sound
  )

  @survival_defs ~w(reward-max safe-reward reward-le-max)
  @graded_defs ~w(reward-box-lo reward-box-lo-sound reward-offset target-rate-num target-rate-den)

  @q40_core_defs ~w(
    State Action SInt
    LinTermList LinFeat AxisProg PolicyProg
    num-dims horizon init-radius-q40
    obsAt step evalPolicy stepWithProg
  )

  @q40_public_runs ~w(num-dims horizon init-radius-q40 obsAt step evalPolicy stepWithProg)
  @default_q40_scale 1_099_511_627_776

  @doc false
  def q40_numeric_book?(book) when is_list(book) do
    names = MapSet.new(book, &Map.get(&1, :name))
    Enum.all?(@q40_core_defs, &MapSet.member?(names, &1))
  end

  @doc false
  def numeric_book?(book) when is_list(book) do
    names = MapSet.new(book, &Map.get(&1, :name))

    box_numeric_names?(names) or
      Enum.all?(@q40_core_defs, &MapSet.member?(names, &1)) or
      Muro.Synth.Numeric.GpuRollout.gpu_rollout_book?(book)
  end

  defp box_numeric_names?(names) do
    Enum.all?(
      ~w(step step-box init-box safe-box num-dims get-dim),
      &MapSet.member?(names, &1)
    )
  end

  @doc false
  def open(path, opts \\ []) when is_binary(path) and is_list(opts) do
    case Keyword.fetch(opts, :book) do
      {:ok, book} when is_list(book) ->
        compile(path, book)

      :error ->
        fuel = Keyword.get(opts, :fuel, Muro.Check.default_fuel())

        case Muro.Load.file(path, fuel: fuel) do
          {:error, msg} -> {:error, :book, msg}
          {:ok, book} -> compile(path, book)
        end
    end
  end

  defp compile(path, book) do
    names = MapSet.new(book, &Map.get(&1, :name))

    if not box_numeric_names?(names) and Enum.all?(@q40_core_defs, &MapSet.member?(names, &1)) do
      compile_q40(path, book, names)
    else
      compile_box(path, book, names)
    end
  end

  defp compile_box(path, book, names) do
    mode = if MapSet.member?(names, "reward-box-lo"), do: :graded, else: :survival

    with :ok <- check_required(names, mode),
         {:ok, action_spec, actions, action_atoms, action_terms} <- extract_actions(book),
         :ok <- check_min_actions(actions),
         :ok <- check_box_type(book),
         :ok <- check_nlist_type(book),
         :ok <- check_stay_or_move(book),
         :ok <- check_runs_public(book, mode) do
      module = Module.concat(Muro.Synth.Numeric.Host, "M#{System.unique_integer([:positive])}")
      emitted = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
      Code.eval_string(Muro.Emit.emit_module(module, emitted))

      action_sources = Map.new(action_atoms, fn {key, val} -> {val, key} end)

      num_dims = call(module, "num-dims", [])
      bias = call(module, "state-bias", [])
      horizon = call(module, "horizon", [])
      init_box = decode_box!(call(module, "init-box", []))
      safe_box = decode_box!(call(module, "safe-box", []))

      {reward_max, reward_offset, target_rate_num, target_rate_den} =
        case mode do
          :survival ->
            rmax = call(module, "reward-max", [])
            {rmax, 0, rmax, 1}

          :graded ->
            {
              nil,
              call(module, "reward-offset", []),
              call(module, "target-rate-num", []),
              call(module, "target-rate-den", [])
            }
        end

      with :ok <-
             check_dimensions(
               mode,
               num_dims,
               init_box,
               safe_box,
               horizon,
               reward_max,
               reward_offset,
               target_rate_num,
               target_rate_den
             ) do
        gpu = detect_gpu(book, names, module, actions, action_atoms)

        reward_box_lo_fn =
          case mode do
            :survival ->
              fn _box, _action_key -> reward_max end

            :graded ->
              fn box, action_key ->
                act = Map.fetch!(action_atoms, action_key)
                box |> encode_box() |> then(&call(module, "reward-box-lo", [&1, act]))
              end
          end

        has_reward_box_hi = detect_reward_box_hi(book, mode)

        reward_box_hi_fn =
          if has_reward_box_hi do
            fn box, action_key ->
              act = Map.fetch!(action_atoms, action_key)
              box |> encode_box() |> then(&call(module, "reward-box-hi", [&1, act]))
            end
          else
            nil
          end

        host = %{
          path: Path.expand(path),
          module: module,
          book: book,
          names: names,
          mode: mode,
          action_spec: action_spec,
          actions: actions,
          action_atoms: action_atoms,
          action_terms: action_terms,
          action_sources: action_sources,
          num_dims: num_dims,
          bias: bias,
          horizon: horizon,
          reward_max: reward_max,
          reward_offset: reward_offset,
          target_rate_num: target_rate_num,
          target_rate_den: target_rate_den,
          init_box: init_box,
          safe_box: safe_box,
          has_step_box_moves: MapSet.member?(names, "step-box-moves"),
          has_reward_box_hi: has_reward_box_hi,
          gpu: gpu,
          get_dim: fn state, d -> call(module, "get-dim", [state, d]) end,
          get_coords: fn state ->
            Enum.map(0..(num_dims - 1), fn d -> call(module, "get-dim", [state, d]) end)
          end,
          mk_state: fn coords -> call(module, "mk-state", [encode_nlist(coords)]) end,
          step: fn state, action_key ->
            act = Map.fetch!(action_atoms, action_key)
            call(module, "step", [state, act])
          end,
          step_box: fn box, action_key ->
            act = Map.fetch!(action_atoms, action_key)
            box |> encode_box() |> then(&call(module, "step-box", [&1, act])) |> decode_box!()
          end,
          reward_box_lo: reward_box_lo_fn,
          reward_box_hi: reward_box_hi_fn
        }

        {:ok, host}
      end
    end
  end

  defp check_required(names, mode) do
    required =
      @core_defs ++
        case mode do
          :survival -> @survival_defs
          :graded -> @graded_defs
        end

    case Enum.find(required, &(not MapSet.member?(names, &1))) do
      nil -> :ok
      missing -> {:error, :usage, "numeric environment book does not define #{missing}"}
    end
  end

  defp check_min_actions(actions) when length(actions) >= 2, do: :ok
  defp check_min_actions(_), do: {:error, :usage, "Action must have at least two constructors"}

  defp check_box_type(book) do
    case find_data(book, "Box") do
      %{ctors: [%{name: "bnil"}, %{name: "bcons"}]} -> :ok
      _ -> {:error, :usage, "Box must define constructors bnil and bcons"}
    end
  end

  defp check_nlist_type(book) do
    case find_data(book, "NList") do
      %{ctors: [%{name: "nnil"}, %{name: "ncons"}]} -> :ok
      _ -> {:error, :usage, "NList must define constructors nnil and ncons"}
    end
  end

  defp check_stay_or_move(book) do
    case find_data(book, "StayOrMove") do
      %{ctors: [%{name: "moved"}, %{name: "stayed"}]} -> :ok
      _ -> {:error, :usage, "StayOrMove must define constructors moved and stayed"}
    end
  end

  defp check_runs_public(book, mode) do
    extra =
      case mode do
        :survival -> ~w(reward-max)
        :graded -> ~w(reward-box-lo reward-offset target-rate-num target-rate-den)
      end

    public_runs =
      ~w(num-dims state-bias horizon get-dim mk-state init-box safe-box step step-box) ++ extra

    Enum.reduce_while(public_runs, :ok, fn name, :ok ->
      case Enum.find(book, &(Map.get(&1, :name) == name)) do
        %{mode: :run} = d ->
          if Map.get(d, :export, true),
            do: {:cont, :ok},
            else: {:halt, {:error, :usage, "#{name} must be a public run"}}

        _ ->
          {:halt, {:error, :usage, "#{name} must be a public run"}}
      end
    end)
  end

  defp check_dimensions(
         mode,
         num_dims,
         init_box,
         safe_box,
         horizon,
         reward_max,
         reward_offset,
         target_rate_num,
         target_rate_den
       ) do
    cond do
      not (is_integer(num_dims) and num_dims >= 1) ->
        {:error, :usage, "num-dims must be a positive integer"}

      length(init_box) != num_dims ->
        {:error, :usage,
         "init-box length (#{length(init_box)}) does not match num-dims (#{num_dims})"}

      length(safe_box) != num_dims ->
        {:error, :usage,
         "safe-box length (#{length(safe_box)}) does not match num-dims (#{num_dims})"}

      not (is_integer(horizon) and horizon >= 1) ->
        {:error, :usage, "horizon must be a positive integer"}

      mode == :survival and not (is_integer(reward_max) and reward_max >= 1) ->
        {:error, :usage, "reward-max must be a positive integer"}

      mode == :graded and not (is_integer(reward_offset) and reward_offset >= 0) ->
        {:error, :usage, "reward-offset must be a non-negative integer"}

      mode == :graded and not (is_integer(target_rate_num) and target_rate_num >= 0) ->
        {:error, :usage, "target-rate-num must be a non-negative integer"}

      mode == :graded and not (is_integer(target_rate_den) and target_rate_den >= 1) ->
        {:error, :usage, "target-rate-den must be a positive integer"}

      Enum.any?(init_box, fn {lo, hi} -> lo > hi end) ->
        {:error, :usage, "init-box contains an empty interval"}

      Enum.any?(safe_box, fn {lo, hi} -> lo > hi end) ->
        {:error, :usage, "safe-box contains an empty interval"}

      true ->
        :ok
    end
  end

  # Detects generically whether the environment imports `std:gpu` U32 vector
  # combinators (`Vec`, `gmap`, `gzip`, `vlookup`, `Fin`), and reads any public
  # `actToU32 : run Π (a : Action) → U32` encoding from the compiled environment
  # module so GPU policy emission respects the environment's action codes rather
  # than assuming constructor declaration order.
  defp detect_gpu(book, names, module, actions, action_atoms) do
    has_gpu =
      Enum.all?(~w(Vec Fin vlookup gmap gzip), &MapSet.member?(names, &1))

    has_action_u32 =
      case Enum.find(book, &(Map.get(&1, :name) == "actToU32")) do
        %{
          mode: :run,
          type: {:pi, qty, {:var, "Action"}, _, {:word, {:ty, :u32}, []}}
        } = d
        when qty != :erased ->
          Map.get(d, :export, true)

        _ ->
          false
      end

    action_u32 =
      if has_gpu and has_action_u32 do
        Map.new(actions, fn key ->
          code = call(module, "actToU32", [Map.fetch!(action_atoms, key)])
          {key, code}
        end)
      else
        actions |> Enum.with_index() |> Map.new()
      end

    %{enabled: has_gpu, has_act_to_u32: has_action_u32, action_u32: action_u32}
  end

  # Detects whether a graded environment exports a public `reward-box-hi`
  # run (`Box -> Action -> Nat`) paired with an `evidence` proof
  # `reward-box-hi-sound`. Non-public (`run internal`) or `evidence`
  # definitions are erased or private in the emitted module, so they are
  # treated as absent rather than called at runtime.
  defp detect_reward_box_hi(book, :graded) do
    has_hi_run =
      case Enum.find(book, &(Map.get(&1, :name) == "reward-box-hi")) do
        %{
          mode: :run,
          body: _,
          type: {:pi, q1, {:var, "Box"}, _, {:pi, q2, {:var, "Action"}, _, :nat}}
        } = d
        when q1 != :erased and q2 != :erased ->
          Map.get(d, :export, true)

        _ ->
          false
      end

    has_hi_sound =
      case Enum.find(book, &(Map.get(&1, :name) == "reward-box-hi-sound")) do
        %{mode: :evidence} = d -> Map.get(d, :kind) in [nil, :axiom]
        _ -> false
      end

    has_hi_run and has_hi_sound
  end

  defp detect_reward_box_hi(_book, _mode), do: false

  defp find_data(book, name) do
    Enum.find(book, &(Map.get(&1, :kind) == :data and Map.get(&1, :name) == name))
  end

  # Supports both:
  #   1. Flat nullary enums (`Action` with >= 2 nullary constructors), and
  #   2. Single-constructor factored product actions (`mkAct : Axis0 -> Axis1 -> ... -> Action`)
  #      where each axis type is a finite nullary enum with >= 2 constructors.
  defp extract_actions(book) do
    case find_data(book, "Action") do
      nil ->
        {:error, :usage, "the book does not define Action"}

      %{ctors: ctors} ->
        cond do
          Enum.all?(ctors, &nullary_ctor?/1) ->
            names = Enum.map(ctors, & &1.name)
            atoms = Map.new(names, fn name -> {name, atom(name)} end)
            terms = Map.new(names, fn name -> {name, name} end)
            {:ok, %{kind: :flat, actions: names}, names, atoms, terms}

          length(ctors) == 1 ->
            extract_factored_action(book, hd(ctors))

          true ->
            {:error, :usage,
             "Action constructors must be nullary or a single product of finite nullary enums"}
        end
    end
  end

  defp extract_factored_action(book, %{name: ctor_name, type: ty}) do
    case pi_arg_types(ty, []) do
      {:ok, arg_types, {:var, "Action"}} when arg_types != [] ->
        axes_result =
          Enum.reduce_while(arg_types, {:ok, []}, fn
            {:var, type_name}, {:ok, acc} ->
              case find_data(book, type_name) do
                %{ctors: ctors} when length(ctors) >= 2 ->
                  if Enum.all?(ctors, &nullary_ctor?/1) do
                    {:cont, {:ok, [%{type: type_name, ctors: Enum.map(ctors, & &1.name)} | acc]}}
                  else
                    {:halt,
                     {:error, :usage,
                      "Action axis type #{type_name} constructors must be nullary"}}
                  end

                _ ->
                  {:halt,
                   {:error, :usage,
                    "Action axis type #{type_name} must define at least two nullary constructors"}}
              end

            _other, _acc ->
              {:halt,
               {:error, :usage,
                "Action constructors must be nullary or a single product of finite nullary enums"}}
          end)

        case axes_result do
          {:error, _, _} = err ->
            err

          {:ok, rev_axes} ->
            axes = Enum.reverse(rev_axes)
            tuples = cartesian(Enum.map(axes, & &1.ctors))
            ctor_atom = atom(ctor_name)

            entries =
              Enum.map(tuples, fn vals ->
                key = "(#{ctor_name} #{Enum.join(vals, " ")})"
                elixir_val = List.to_tuple([ctor_atom | Enum.map(vals, &atom/1)])
                {key, elixir_val}
              end)

            actions = Enum.map(entries, &elem(&1, 0))
            atoms = Map.new(entries)
            terms = Map.new(actions, fn k -> {k, k} end)
            {:ok, %{kind: :factored, ctor: ctor_name, axes: axes}, actions, atoms, terms}
        end

      _ ->
        {:error, :usage,
         "Action constructors must be nullary or a single product of finite nullary enums"}
    end
  end

  defp pi_arg_types({:pi, qty, dom, _name, cod}, acc) when qty != :erased do
    pi_arg_types(cod, [dom | acc])
  end

  defp pi_arg_types({:pi, :erased, _dom, _name, _cod}, _acc), do: :error
  defp pi_arg_types(ret, acc), do: {:ok, Enum.reverse(acc), ret}

  defp cartesian([]), do: [[]]

  defp cartesian([head | tail]) do
    rest = cartesian(tail)
    for h <- head, t <- rest, do: [h | t]
  end

  defp nullary_ctor?(%{type: {:pi, _, _, _, _}}), do: false
  defp nullary_ctor?(_), do: true

  @doc false
  def encode_box([]), do: :bnil
  def encode_box([{lo, hi} | rest]), do: {:bcons, lo, hi, encode_box(rest)}

  @doc false
  def decode_box!(:bnil), do: []
  def decode_box!({:bcons, lo, hi, rest}), do: [{lo, hi} | decode_box!(rest)]

  @doc false
  def encode_nlist([]), do: :nnil
  def encode_nlist([w | rest]), do: {:ncons, w, encode_nlist(rest)}

  @doc false
  def normalize_q40_policy({:q40_policy, axes}, _policy_schema) when is_list(axes) do
    {:q40_policy, axes}
  end

  def normalize_q40_policy({:hopper_policy, pt, pl, pf}, _policy_schema) do
    {:q40_policy, Enum.map([pt, pl, pf], &normalize_legacy_axis/1)}
  end

  defp normalize_legacy_axis({:leaf, -1}), do: {:leaf, 0}
  defp normalize_legacy_axis({:leaf, 0}), do: {:leaf, 1}
  defp normalize_legacy_axis({:leaf, 1}), do: {:leaf, 2}

  defp normalize_legacy_axis({:branch, feat, yes, no}),
    do: {:branch, feat, normalize_legacy_axis(yes), normalize_legacy_axis(no)}

  defp compile_q40(path, book, names) do
    with :ok <- check_q40_runs_public(book),
         {:ok, action_spec, actions, action_atoms, action_terms} <- extract_actions(book),
         :ok <- check_min_actions(actions),
         {:ok, sint_schema} <- extract_sint_schema(book),
         {:ok, policy_schema} <- extract_policy_schema(book, action_spec),
         {:ok, state_schema} <- extract_state_schema(book),
         {:ok, step_out_schema} <- extract_step_out_schema(book, state_schema.type),
         {:ok, init_state_name} <- find_init_state(book, state_schema.type) do
      module = Module.concat(Muro.Synth.Numeric.Host, "M#{System.unique_integer([:positive])}")
      emitted = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
      Code.eval_string(Muro.Emit.emit_module(module, emitted))

      action_sources = Map.new(action_atoms, fn {key, val} -> {val, key} end)

      num_dims = call(module, "num-dims", [])
      horizon = call(module, "horizon", [])
      init_radius_q40 = call(module, "init-radius-q40", [])
      scale = read_q40_scale(book, module, sint_schema)
      init_state = call(module, init_state_name, [])
      init_coords = unpack_q40_state(init_state, state_schema, sint_schema)

      with :ok <- check_q40_dimensions(num_dims, horizon, init_radius_q40, scale, state_schema) do
        dim_names = Enum.map(0..(num_dims - 1), &"x#{&1}")
        init_box = Enum.map(init_coords, fn c -> {c - init_radius_q40, c + init_radius_q40} end)
        lifting_laws = extract_lifting_laws(book, state_schema.type)

        encode_sint_fn = fn k -> encode_q40_sint(k, sint_schema) end
        decode_sint_fn = fn s -> decode_q40_sint(s, sint_schema) end
        mk_state_fn = fn coords -> pack_q40_state(coords, state_schema, sint_schema) end
        unpack_state_fn = fn st -> unpack_q40_state(st, state_schema, sint_schema) end
        unpack_out_fn = fn out -> unpack_q40_step_out(out, step_out_schema, sint_schema) end

        encode_policy_fn = fn pol ->
          {:q40_policy, axes} = normalize_q40_policy(pol, policy_schema)
          encode_q40_policy(axes, policy_schema, sint_schema)
        end

        host = %{
          path: Path.expand(path),
          module: module,
          book: book,
          names: names,
          mode: :q40,
          action_spec: action_spec,
          actions: actions,
          action_atoms: action_atoms,
          action_terms: action_terms,
          action_sources: action_sources,
          num_dims: num_dims,
          dim_names: dim_names,
          horizon: horizon,
          init_radius_q40: init_radius_q40,
          scale: scale,
          state_type: state_schema.type,
          state_dims: state_schema.state_dims,
          state_schema: state_schema,
          step_out_schema: step_out_schema,
          sint_schema: sint_schema,
          policy_schema: policy_schema,
          init_state_name: init_state_name,
          init_state: init_state,
          init_coords: init_coords,
          init_box: init_box,
          safe_box: nil,
          lifting_laws: lifting_laws,
          bias: 0,
          reward_max: nil,
          reward_offset: 0,
          target_rate_num: nil,
          target_rate_den: nil,
          has_step_box_moves: false,
          gpu: %{enabled: false, has_act_to_u32: false, action_u32: %{}},
          encode_sint: encode_sint_fn,
          decode_sint: decode_sint_fn,
          mk_state: mk_state_fn,
          unpack_state: unpack_state_fn,
          unpack_step_out: unpack_out_fn,
          encode_policy: encode_policy_fn,
          get_dim: fn state, d -> call(module, "obsAt", [state, d]) |> decode_sint_fn.() end,
          get_coords: fn state ->
            Enum.map(0..(num_dims - 1), fn d ->
              call(module, "obsAt", [state, d]) |> decode_sint_fn.()
            end)
          end,
          step: fn state, action_key ->
            act = Map.fetch!(action_atoms, action_key)
            call(module, "step", [state, act])
          end,
          step_raw: fn state, act ->
            call(module, "step", [state, act])
          end,
          eval_policy_term: fn pol_term, state ->
            call(module, "evalPolicy", [pol_term, state])
          end,
          step_with_prog: fn pol_term, state ->
            call(module, "stepWithProg", [pol_term, state])
          end,
          step_box: nil,
          reward_box_lo: nil
        }

        {:ok, host}
      end
    end
  end

  defp check_q40_runs_public(book) do
    Enum.reduce_while(@q40_public_runs, :ok, fn name, :ok ->
      case Enum.find(book, &(Map.get(&1, :name) == name)) do
        %{mode: :run} = d ->
          if Map.get(d, :export, true),
            do: {:cont, :ok},
            else: {:halt, {:error, :usage, "#{name} must be a public run"}}

        _ ->
          {:halt, {:error, :usage, "#{name} must be a public run"}}
      end
    end)
  end

  defp extract_sint_schema(book) do
    case find_data(book, "SInt") do
      %{ctors: [%{name: ctor_name, type: ty}]} = d ->
        case pi_arg_types(ty, []) do
          {:ok, [{:word, :bool, []}, {:word, {:ty, :u64}, []}], {:var, "SInt"}} ->
            {:ok,
             %{
               type: "SInt",
               ctor: ctor_name,
               ctor_atom: atom(ctor_name),
               unboxed?: Map.get(d, :unboxed) == true
             }}

          _ ->
            {:error, :usage, "SInt must define a single constructor taking (WBool, U64)"}
        end

      _ ->
        {:error, :usage, "SInt must define a single constructor taking (WBool, U64)"}
    end
  end

  defp extract_policy_schema(book, action_spec) do
    axes_raw =
      case action_spec do
        %{kind: :factored, axes: axes} -> axes
        %{kind: :flat, actions: actions} -> [%{type: "Action", ctors: actions}]
      end

    with {:ok, {nil_ctor, cons_ctor}} <- extract_lin_term_list(book),
         {:ok, feat_ctor} <- extract_lin_feat(book),
         {:ok, {leaf_ctor, branch_ctor, leaf_arg_type}} <- extract_axis_prog(book),
         {:ok, {prog_ctor, num_axes}} <- extract_policy_prog(book) do
      cond do
        num_axes != length(axes_raw) ->
          {:error, :usage,
           "PolicyProg arity (#{num_axes}) does not match Action axis count (#{length(axes_raw)})"}

        not Enum.all?(axes_raw, &(&1.type == leaf_arg_type)) ->
          {:error, :usage, "AxisProg leaf type #{leaf_arg_type} does not match Action axis types"}

        true ->
          axes =
            axes_raw
            |> Enum.with_index()
            |> Enum.map(fn {%{type: ty, ctors: ctors}, idx} ->
              %{
                index: idx,
                name: "axis#{idx}",
                type: ty,
                ctors: ctors,
                ctor_atoms: Enum.map(ctors, &atom/1)
              }
            end)

          {:ok,
           %{
             nil_ctor: nil_ctor,
             nil_atom: atom(nil_ctor),
             cons_ctor: cons_ctor,
             cons_atom: atom(cons_ctor),
             feat_ctor: feat_ctor,
             feat_atom: atom(feat_ctor),
             leaf_ctor: leaf_ctor,
             leaf_atom: atom(leaf_ctor),
             branch_ctor: branch_ctor,
             branch_atom: atom(branch_ctor),
             prog_ctor: prog_ctor,
             prog_atom: atom(prog_ctor),
             leaf_arg_type: leaf_arg_type,
             axes: axes,
             axis_names: Enum.map(axes, & &1.name),
             num_axes: num_axes
           }}
      end
    end
  end

  defp extract_lin_term_list(book) do
    case find_data(book, "LinTermList") do
      %{ctors: [c1, c2]} ->
        ctors = [c1, c2]
        nil_c = Enum.find(ctors, &nullary_ctor?/1)

        cons_c =
          Enum.find(ctors, fn c ->
            match?(
              {:ok, [:nat, {:var, "SInt"}, {:var, "LinTermList"}], {:var, "LinTermList"}},
              pi_arg_types(c.type, [])
            )
          end)

        if nil_c && cons_c do
          {:ok, {nil_c.name, cons_c.name}}
        else
          {:error, :usage, "LinTermList must define nil and (Nat, SInt, LinTermList) cons"}
        end

      _ ->
        {:error, :usage, "LinTermList must define nil and cons constructors"}
    end
  end

  defp extract_lin_feat(book) do
    case find_data(book, "LinFeat") do
      %{ctors: [%{name: name, type: ty}]} ->
        case pi_arg_types(ty, []) do
          {:ok, [{:var, "LinTermList"}, {:var, "SInt"}], {:var, "LinFeat"}} ->
            {:ok, name}

          _ ->
            {:error, :usage, "LinFeat must define a constructor taking (LinTermList, SInt)"}
        end

      _ ->
        {:error, :usage, "LinFeat must define a single constructor taking (LinTermList, SInt)"}
    end
  end

  defp extract_axis_prog(book) do
    case find_data(book, "AxisProg") do
      %{ctors: [c1, c2]} ->
        ctors = [c1, c2]

        leaf_res =
          Enum.find_value(ctors, fn c ->
            case pi_arg_types(c.type, []) do
              {:ok, [{:var, arg_type}], {:var, "AxisProg"}} -> {c.name, arg_type}
              _ -> nil
            end
          end)

        branch_c =
          Enum.find(ctors, fn c ->
            match?(
              {:ok, [{:var, "LinFeat"}, {:var, "AxisProg"}, {:var, "AxisProg"}],
               {:var, "AxisProg"}},
              pi_arg_types(c.type, [])
            )
          end)

        case {leaf_res, branch_c} do
          {{leaf_name, leaf_arg_type}, %{name: branch_name}} ->
            {:ok, {leaf_name, branch_name, leaf_arg_type}}

          _ ->
            {:error, :usage, "AxisProg must define leaf and (LinFeat, AxisProg, AxisProg) branch"}
        end

      _ ->
        {:error, :usage, "AxisProg must define leaf and branch constructors"}
    end
  end

  defp extract_policy_prog(book) do
    case find_data(book, "PolicyProg") do
      %{ctors: [%{name: name, type: ty}]} ->
        case pi_arg_types(ty, []) do
          {:ok, args, {:var, "PolicyProg"}} when args != [] ->
            if Enum.all?(args, &(&1 == {:var, "AxisProg"})) do
              {:ok, {name, length(args)}}
            else
              {:error, :usage, "PolicyProg constructor arguments must all have type AxisProg"}
            end

          _ ->
            {:error, :usage, "PolicyProg must define a single constructor over AxisProg axes"}
        end

      _ ->
        {:error, :usage, "PolicyProg must define a single constructor over AxisProg axes"}
    end
  end

  defp extract_state_schema(book) do
    state_type =
      case find_data(book, "State") do
        %{} ->
          "State"

        nil ->
          case Enum.find(book, &(Map.get(&1, :name) == "State")) do
            %{body: {:var, resolved}} -> resolved
            _ -> nil
          end
      end

    case state_type && find_data(book, state_type) do
      %{ctors: [%{name: ctor_name, type: ty}]} = d ->
        case pi_arg_types(ty, []) do
          {:ok, arg_types, {:var, ^state_type}} when arg_types != [] ->
            fields_res =
              Enum.reduce_while(arg_types, {:ok, []}, fn arg_ty, {:ok, acc} ->
                case classify_q40_state_field(book, arg_ty) do
                  {:ok, field} -> {:cont, {:ok, [field | acc]}}
                  {:error, _, _} = err -> {:halt, err}
                end
              end)

            case fields_res do
              {:error, _, _} = err ->
                err

              {:ok, rev_fields} ->
                fields = Enum.reverse(rev_fields)

                state_dims =
                  Enum.reduce(fields, 0, fn
                    :sint, acc -> acc + 1
                    {:vec, _, _, _, _, n}, acc -> acc + n
                    _, acc -> acc
                  end)

                if state_dims >= 1 do
                  {:ok,
                   %{
                     type: state_type,
                     ctor: ctor_name,
                     ctor_atom: atom(ctor_name),
                     unboxed?: Map.get(d, :unboxed) == true,
                     fields: fields,
                     state_dims: state_dims
                   }}
                else
                  {:error, :usage,
                   "Q40 State #{state_type} must contain at least one SInt coordinate"}
                end
            end

          _ ->
            {:error, :usage, "Q40 State #{state_type} must have a single non-erased constructor"}
        end

      _ ->
        {:error, :usage, "Q40 numeric environment book must define a single-constructor State"}
    end
  end

  defp classify_q40_state_field(_book, {:var, "SInt"}), do: {:ok, :sint}
  defp classify_q40_state_field(_book, {:word, {:ty, :u64}, []}), do: {:ok, :u64}
  defp classify_q40_state_field(_book, :nat), do: {:ok, :nat}

  defp classify_q40_state_field(book, {:var, vec_type}) do
    case find_data(book, vec_type) do
      %{ctors: [%{name: vec_ctor, type: ty}]} = vd ->
        case pi_arg_types(ty, []) do
          {:ok, elem_types, {:var, ^vec_type}} when elem_types != [] ->
            if Enum.all?(elem_types, &(&1 == {:var, "SInt"})) do
              {:ok,
               {:vec, vec_type, vec_ctor, atom(vec_ctor), Map.get(vd, :unboxed) == true,
                length(elem_types)}}
            else
              {:error, :usage, "Q40 State vector field #{vec_type} must contain only SInt fields"}
            end

          _ ->
            {:error, :usage, "unsupported Q40 State field type #{vec_type}"}
        end

      _ ->
        {:error, :usage, "unsupported Q40 State field type #{vec_type}"}
    end
  end

  defp classify_q40_state_field(_book, other) do
    {:error, :usage, "unsupported Q40 State field type #{inspect(other)}"}
  end

  defp extract_step_out_schema(book, state_type) do
    step_def = Enum.find(book, &(Map.get(&1, :name) == "step"))

    step_out_type =
      case step_def && pi_arg_types(step_def.type, []) do
        {:ok, [_, _], {:var, out_type}} -> out_type
        _ -> nil
      end

    case step_out_type && find_data(book, step_out_type) do
      %{ctors: [%{name: ctor_name, type: ty}]} = d ->
        case pi_arg_types(ty, []) do
          {:ok, [f0, f1, f2] = fields, {:var, ^step_out_type}} ->
            state_idx =
              Enum.find_index(fields, fn
                {:var, t} -> t == state_type or t == "State"
                _ -> false
              end)

            reward_idx = Enum.find_index(fields, &(&1 == {:var, "SInt"}))
            healthy_idx = Enum.find_index(fields, &(&1 == {:word, :bool, []}))

            if is_integer(state_idx) and is_integer(reward_idx) and is_integer(healthy_idx) and
                 length(Enum.uniq([state_idx, reward_idx, healthy_idx])) == 3 do
              unboxed? = Map.get(d, :unboxed) == true

              state_fn =
                find_step_out_proj(book, step_out_type, "stepOutState", fn
                  {:var, t} -> t == state_type or t == "State"
                  _ -> false
                end)

              reward_fn =
                find_step_out_proj(book, step_out_type, "stepOutReward", &(&1 == {:var, "SInt"}))

              healthy_fn =
                find_step_out_proj(
                  book,
                  step_out_type,
                  "stepOutHealthy",
                  &(&1 == {:word, :bool, []})
                )

              if not unboxed? and (is_nil(state_fn) or is_nil(reward_fn) or is_nil(healthy_fn)) do
                {:error, :usage,
                 "boxed step output #{step_out_type} must export public projections for state, reward, and healthy"}
              else
                {:ok,
                 %{
                   type: step_out_type,
                   ctor: ctor_name,
                   ctor_atom: atom(ctor_name),
                   unboxed?: unboxed?,
                   field_types: [f0, f1, f2],
                   state_idx: state_idx,
                   reward_idx: reward_idx,
                   healthy_idx: healthy_idx,
                   state_fn: state_fn,
                   reward_fn: reward_fn,
                   healthy_fn: healthy_fn
                 }}
              end
            else
              {:error, :usage,
               "step output #{step_out_type} constructor must carry (#{state_type}, SInt, WBool)"}
            end

          _ ->
            {:error, :usage,
             "step output #{step_out_type} must have a single 3-field constructor"}
        end

      _ ->
        {:error, :usage, "step must return a single-constructor step output datatype"}
    end
  end

  defp find_step_out_proj(book, out_type, preferred, cod_match?) do
    candidates =
      Enum.filter(book, fn
        %{mode: :run, type: {:pi, qty, {:var, ^out_type}, _, cod}} = d when qty != :erased ->
          Map.get(d, :export, true) and cod_match?.(cod)

        _ ->
          false
      end)

    case Enum.find(candidates, &(&1.name == preferred)) || List.first(candidates) do
      %{name: name} -> name
      nil -> nil
    end
  end

  defp find_init_state(book, state_type) do
    candidates =
      Enum.filter(book, fn
        %{mode: :run, type: {:var, t}} = d when t == state_type or t == "State" ->
          Map.get(d, :export, true)

        _ ->
          false
      end)

    chosen =
      Enum.find(candidates, &(&1.name in ["init-state", "initState"])) ||
        Enum.find(candidates, &String.starts_with?(&1.name, "init")) ||
        List.first(candidates)

    case chosen do
      %{name: name} ->
        {:ok, name}

      nil ->
        {:error, :usage,
         "Q40 numeric environment book must define a public initial state run of type #{state_type}"}
    end
  end

  defp read_q40_scale(book, module, sint_schema) do
    case Enum.find(book, &(Map.get(&1, :name) == "sOne")) do
      %{mode: :run, type: {:var, "SInt"}} = d ->
        if Map.get(d, :export, true) do
          val = call(module, "sOne", []) |> decode_q40_sint(sint_schema)
          if val > 0, do: val, else: @default_q40_scale
        else
          @default_q40_scale
        end

      _ ->
        @default_q40_scale
    end
  end

  defp check_q40_dimensions(num_dims, horizon, init_radius_q40, scale, state_schema) do
    cond do
      not (is_integer(num_dims) and num_dims >= 1) ->
        {:error, :usage, "num-dims must be a positive integer"}

      not (is_integer(horizon) and horizon >= 1) ->
        {:error, :usage, "horizon must be a positive integer"}

      not (is_integer(init_radius_q40) and init_radius_q40 >= 0) ->
        {:error, :usage, "init-radius-q40 must be a non-negative integer"}

      not (is_integer(scale) and scale >= 1) ->
        {:error, :usage, "Q40 scale must be a positive integer"}

      state_schema.state_dims < 1 ->
        {:error, :usage, "Q40 State must have at least one coordinate"}

      true ->
        :ok
    end
  end

  defp extract_lifting_laws(book, state_type) do
    Enum.flat_map(book, fn
      %{
        mode: :evidence,
        name: "stepWithProg-" <> suffix = name,
        type: {:pi, _, {:var, "PolicyProg"}, p_var, {:pi, _, {:var, st_ty}, s_var, codomain}}
      }
      when st_ty == state_type or st_ty == "State" ->
        [%{name: name, suffix: suffix, p_var: p_var, s_var: s_var, codomain: codomain}]

      _ ->
        []
    end)
  end

  defp encode_q40_sint(k, %{ctor_atom: ctor}) when is_integer(k) do
    if k < 0, do: {ctor, true, -k}, else: {ctor, false, k}
  end

  defp decode_q40_sint({ctor, false, mag}, %{ctor_atom: ctor}) when is_integer(mag), do: mag
  defp decode_q40_sint({ctor, true, mag}, %{ctor_atom: ctor}) when is_integer(mag), do: -mag

  defp pack_q40_state(coords, state_schema, sint_schema) do
    {vals_rev, []} =
      Enum.reduce(state_schema.fields, {[], coords}, fn
        :sint, {acc, [c | rest]} ->
          {[encode_q40_sint(c, sint_schema) | acc], rest}

        {:vec, _ty, _ctor, vec_atom, _unb, n}, {acc, rest} ->
          {chunk, tail} = Enum.split(rest, n)

          vec_tuple =
            List.to_tuple([vec_atom | Enum.map(chunk, &encode_q40_sint(&1, sint_schema))])

          {[vec_tuple | acc], tail}

        :u64, {acc, rest} ->
          {[0 | acc], rest}

        :nat, {acc, rest} ->
          {[0 | acc], rest}
      end)

    List.to_tuple([state_schema.ctor_atom | Enum.reverse(vals_rev)])
  end

  defp unpack_q40_state(state_tuple, state_schema, sint_schema) do
    [_ctor | vals] = Tuple.to_list(state_tuple)

    Enum.zip(state_schema.fields, vals)
    |> Enum.flat_map(fn
      {:sint, v} ->
        [decode_q40_sint(v, sint_schema)]

      {{:vec, _ty, _ctor, _vec_atom, _unb, _n}, v} ->
        v |> Tuple.to_list() |> tl() |> Enum.map(&decode_q40_sint(&1, sint_schema))

      {:u64, _} ->
        []

      {:nat, _} ->
        []
    end)
  end

  defp unpack_q40_step_out(out_tuple, step_out_schema, sint_schema) do
    [_ctor | vals] = Tuple.to_list(out_tuple)
    st = Enum.at(vals, step_out_schema.state_idx)
    rew = Enum.at(vals, step_out_schema.reward_idx) |> decode_q40_sint(sint_schema)
    healthy = Enum.at(vals, step_out_schema.healthy_idx)
    {st, rew, healthy}
  end

  defp encode_q40_policy(axis_progs, policy_schema, sint_schema) do
    encoded_axes =
      Enum.zip(axis_progs, policy_schema.axes)
      |> Enum.map(fn {prog, axis} ->
        encode_q40_axis(prog, axis, policy_schema, sint_schema)
      end)

    List.to_tuple([policy_schema.prog_atom | encoded_axes])
  end

  defp encode_q40_axis({:leaf, idx}, axis, policy_schema, _sint_schema) do
    {policy_schema.leaf_atom, Enum.fetch!(axis.ctor_atoms, idx)}
  end

  defp encode_q40_axis({:branch, {terms, thr}, yes, no}, axis, policy_schema, sint_schema) do
    feat =
      {policy_schema.feat_atom, encode_q40_terms(terms, policy_schema, sint_schema),
       encode_q40_sint(thr, sint_schema)}

    {policy_schema.branch_atom, feat, encode_q40_axis(yes, axis, policy_schema, sint_schema),
     encode_q40_axis(no, axis, policy_schema, sint_schema)}
  end

  defp encode_q40_terms([], policy_schema, _sint_schema), do: policy_schema.nil_atom

  defp encode_q40_terms([{d, w} | rest], policy_schema, sint_schema) do
    {policy_schema.cons_atom, d, encode_q40_sint(w, sint_schema),
     encode_q40_terms(rest, policy_schema, sint_schema)}
  end

  defp call(module, name, args) do
    fun = String.to_atom(Muro.Emit.elixir_base(name))
    apply(module, fun, args)
  end

  defp atom(name), do: String.to_atom(Muro.Emit.elixir_atom_name(name))
end
