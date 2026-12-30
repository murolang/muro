defmodule Muro.Synth.Numeric.Host do
  @moduledoc false

  # Loads a checked numeric environment book, validates its interface,
  # compiles its `run` definitions to an isolated Elixir module, and
  # exposes concrete and abstract (box) transition functions for the
  # numeric CEGAR/CEGIS procedure.

  @required_defs ~w(
    State Action Box NList StayOrMove
    num-dims state-bias horizon reward-max
    get-dim mk-state init-box safe-box InBoxAt InBox
    step step-box step-box-sound safe-reward reward-le-max
  )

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
    with :ok <- check_required(book),
         {:ok, actions} <- nullary_ctors(book, "Action"),
         :ok <- check_min_actions(actions),
         :ok <- check_box_type(book),
         :ok <- check_nlist_type(book),
         :ok <- check_stay_or_move(book),
         :ok <- check_runs_public(book) do
      module = Module.concat(Muro.Synth.Numeric.Host, "M#{System.unique_integer([:positive])}")
      emitted = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
      Code.eval_string(Muro.Emit.emit_module(module, emitted))

      action_atoms = Map.new(actions, fn name -> {name, atom(name)} end)
      action_sources = Map.new(action_atoms, fn {name, a} -> {a, name} end)

      num_dims = call(module, "num-dims", [])
      bias = call(module, "state-bias", [])
      horizon = call(module, "horizon", [])
      reward_max = call(module, "reward-max", [])
      init_box = decode_box!(call(module, "init-box", []))
      safe_box = decode_box!(call(module, "safe-box", []))

      with :ok <- check_dimensions(num_dims, init_box, safe_box, horizon, reward_max) do
        names = MapSet.new(book, &Map.get(&1, :name))
        gpu = detect_gpu(book, names, module, actions, action_atoms)

        host = %{
          path: Path.expand(path),
          module: module,
          book: book,
          names: names,
          actions: actions,
          action_atoms: action_atoms,
          action_sources: action_sources,
          num_dims: num_dims,
          bias: bias,
          horizon: horizon,
          reward_max: reward_max,
          init_box: init_box,
          safe_box: safe_box,
          gpu: gpu,
          get_dim: fn state, d -> call(module, "get-dim", [state, d]) end,
          get_coords: fn state ->
            Enum.map(0..(num_dims - 1), fn d -> call(module, "get-dim", [state, d]) end)
          end,
          mk_state: fn coords -> call(module, "mk-state", [encode_nlist(coords)]) end,
          step: fn state, action_name ->
            act = Map.fetch!(action_atoms, action_name)
            call(module, "step", [state, act])
          end,
          step_box: fn box, action_name ->
            act = Map.fetch!(action_atoms, action_name)
            box |> encode_box() |> then(&call(module, "step-box", [&1, act])) |> decode_box!()
          end
        }

        {:ok, host}
      end
    end
  end

  defp check_required(book) do
    names = MapSet.new(book, &Map.get(&1, :name))

    case Enum.find(@required_defs, &(not MapSet.member?(names, &1))) do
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

  defp check_runs_public(book) do
    public_runs =
      ~w(num-dims state-bias horizon reward-max get-dim mk-state init-box safe-box step step-box)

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

  defp check_dimensions(num_dims, init_box, safe_box, horizon, reward_max) do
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

      not (is_integer(reward_max) and reward_max >= 1) ->
        {:error, :usage, "reward-max must be a positive integer"}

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
        Map.new(actions, fn name ->
          code = call(module, "actToU32", [Map.fetch!(action_atoms, name)])
          {name, code}
        end)
      else
        actions |> Enum.with_index() |> Map.new()
      end

    %{enabled: has_gpu, has_act_to_u32: has_action_u32, action_u32: action_u32}
  end

  defp find_data(book, name) do
    Enum.find(book, &(Map.get(&1, :kind) == :data and Map.get(&1, :name) == name))
  end

  defp nullary_ctors(book, data_name) do
    case find_data(book, data_name) do
      nil ->
        {:error, :usage, "the book does not define #{data_name}"}

      %{ctors: ctors} ->
        if Enum.all?(ctors, &nullary_ctor?/1) do
          {:ok, Enum.map(ctors, & &1.name)}
        else
          {:error, :usage, "#{data_name} constructors must be nullary"}
        end
    end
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
