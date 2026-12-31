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

  @doc false
  def numeric_book?(book) when is_list(book) do
    names = MapSet.new(book, &Map.get(&1, :name))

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

  defp call(module, name, args) do
    fun = String.to_atom(Muro.Emit.elixir_base(name))
    apply(module, fun, args)
  end

  defp atom(name), do: String.to_atom(Muro.Emit.elixir_atom_name(name))
end
