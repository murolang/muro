defmodule Muro.Beam do
  @moduledoc """
  Lower compiled BEAM `gen_server` / `GenServer` modules into Muro terms and
  check bounded client interleavings (including OTP hot code upgrades via
  `code_change/3`) under OTP semantics.
  """

  alias Muro.Beam.{Explorer, Lower, Reader, Spec, World}

  @doc "Default checker and normalization fuel for BEAM lowering."
  def default_fuel, do: Lower.default_fuel()

  @doc "Default reachable-state bound for the interleaving explorer."
  def default_max_states, do: Explorer.default_max_states()

  @doc """
  Read, validate, lower, and type-check a single `.beam` file.
  """
  def lower_file(path, opts \\ []) when is_binary(path) do
    with {:ok, ir} <- Reader.read_file(path) do
      Lower.lower(ir, opts)
    end
  end

  @doc """
  Read, validate, lower, and type-check one or more `.beam` files and return
  formatted `.muro` source. When `:spec` is provided, selects the module named
  by the spec if multiple `.beam` files are given.
  """
  def print_muro(beam_paths, opts \\ []) when is_list(beam_paths) and beam_paths != [] do
    with {:ok, spec} <- load_optional_spec(opts[:spec]),
         {:ok, lowered} <- load_target(beam_paths, spec, opts) do
      {:ok, Lower.format_muro(lowered)}
    end
  end

  @doc """
  Lower `.beam` file(s), type-check the lowered Muro book(s), and explore all
  bounded client interleavings (and optional `:to` hot upgrade) specified by
  `spec_path`.

  Returns `{:ok, report}`, `{:violation, report}`, or `{:error, message}`.
  """
  def check(beam_paths, spec_path, opts \\ [])
      when is_list(beam_paths) and beam_paths != [] and is_binary(spec_path) do
    with {:ok, spec} <- Spec.parse_file(spec_path) do
      check_spec(beam_paths, spec, opts)
    end
  end

  @doc """
  Check `.beam` file(s) against an already-parsed spec map.
  """
  def check_spec(beam_paths, spec, opts \\ [])
      when is_list(beam_paths) and beam_paths != [] and is_map(spec) do
    if is_list(Map.get(spec, :servers)) do
      file = Map.get(spec, :file, "spec")

      if not is_nil(opts[:to]) or not is_nil(Map.get(spec, :upgrade)) do
        {:error, "#{file}: hot upgrade with several servers is not supported"}
      else
        with {:ok, books} <- load_server_books(beam_paths, spec, opts) do
          World.check_multi(books, spec, opts)
        end
      end
    else
      with {:ok, lowered, upgrade_to} <- load_targets(beam_paths, spec, opts) do
        Explorer.check(lowered, spec, Keyword.put(opts, :upgrade_to, upgrade_to))
      end
    end
  end

  defp load_optional_spec(nil), do: {:ok, nil}
  defp load_optional_spec(path) when is_binary(path), do: Spec.parse_file(path)

  defp load_targets(paths, spec, opts) do
    to_path = opts[:to]
    upgrade_spec = Map.get(spec, :upgrade)

    cond do
      is_binary(to_path) ->
        with {:ok, lowered_v1} <- load_target(paths, spec, opts),
             {:ok, lowered_v2} <-
               lower_file(to_path, Keyword.put(opts, :upgrade_target, true)) do
          {:ok, lowered_v1, lowered_v2}
        end

      is_nil(upgrade_spec) ->
        with {:ok, lowered_v1} <- load_target(paths, spec, opts) do
          {:ok, lowered_v1, nil}
        end

      not is_nil(upgrade_spec.module) and length(paths) > 1 ->
        with {:ok, irs} <- read_all(paths),
             {:ok, chosen_v1} <- select_module(irs, spec),
             {:ok, chosen_v2} <-
               select_upgrade_module(irs, upgrade_spec.module, Map.get(spec, :file, "spec")),
             {:ok, lowered_v1} <- Lower.lower(chosen_v1, opts),
             {:ok, lowered_v2} <-
               Lower.lower(chosen_v2, Keyword.put(opts, :upgrade_target, true)) do
          {:ok, lowered_v1, lowered_v2}
        end

      true ->
        file = Map.get(spec, :file, "spec")

        {:error,
         "#{file}: spec declares :upgrade, but no upgrade target was given (pass --to FILE.beam, or pass multiple .beam files with upgrade: %{module: ...})"}
    end
  end

  defp load_server_books(paths, spec, opts) do
    file = Map.get(spec, :file, "spec")

    with {:ok, irs} <- read_all(paths) do
      mods = spec.servers |> Enum.map(& &1.module) |> Enum.uniq()

      Enum.reduce_while(mods, {:ok, %{}}, fn mod, {:ok, acc} ->
        case Enum.find(irs, &(&1.module == mod)) do
          nil ->
            names = Enum.map_join(irs, ", ", &Reader.format_module(&1.module))

            {:halt,
             {:error,
              "#{file}: spec names module #{Reader.format_module(mod)}, not found among loaded BEAM files (#{names})"}}

          ir ->
            case Lower.lower(ir, opts) do
              {:ok, lowered} -> {:cont, {:ok, Map.put(acc, mod, lowered)}}
              {:error, _} = err -> {:halt, err}
            end
        end
      end)
    end
  end

  defp load_target([path], _spec, opts) do
    lower_file(path, opts)
  end

  defp load_target(paths, spec, opts) when length(paths) > 1 do
    with {:ok, irs} <- read_all(paths),
         {:ok, chosen} <- select_module(irs, spec) do
      Lower.lower(chosen, opts)
    end
  end

  defp read_all(paths) do
    Enum.reduce_while(paths, {:ok, []}, fn path, {:ok, acc} ->
      case Reader.read_file(path) do
        {:ok, ir} -> {:cont, {:ok, acc ++ [ir]}}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp select_module(irs, %{module: mod, file: file}) when is_atom(mod) and not is_nil(mod) do
    case Enum.find(irs, &(&1.module == mod)) do
      nil ->
        names = Enum.map_join(irs, ", ", &Reader.format_module(&1.module))

        {:error,
         "#{file}: spec names module #{Reader.format_module(mod)}, not found among loaded BEAM files (#{names})"}

      ir ->
        {:ok, ir}
    end
  end

  defp select_module(irs, _spec) do
    names = Enum.map_join(irs, ", ", &Reader.format_module(&1.module))

    {:error, "multiple BEAM files given (#{names}); name the server module in --spec"}
  end

  defp select_upgrade_module(irs, mod, file) when is_atom(mod) do
    case Enum.find(irs, &(&1.module == mod)) do
      nil ->
        names = Enum.map_join(irs, ", ", &Reader.format_module(&1.module))

        {:error,
         "#{file}: upgrade names module #{Reader.format_module(mod)}, not found among loaded BEAM files (#{names})"}

      ir ->
        {:ok, ir}
    end
  end
end
