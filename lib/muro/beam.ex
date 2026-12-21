defmodule Muro.Beam do
  @moduledoc """
  Lower compiled BEAM `gen_server` / `GenServer` modules into Muro terms and
  check bounded client interleavings under OTP semantics.
  """

  alias Muro.Beam.{Explorer, Lower, Reader, Spec}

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
  Lower `.beam` file(s), type-check the lowered Muro book, and explore all
  bounded client interleavings specified by `spec_path`.

  Returns `{:ok, report}`, `{:violation, report}`, or `{:error, message}`.
  """
  def check(beam_paths, spec_path, opts \\ [])
      when is_list(beam_paths) and beam_paths != [] and is_binary(spec_path) do
    with {:ok, spec} <- Spec.parse_file(spec_path),
         {:ok, lowered} <- load_target(beam_paths, spec, opts) do
      Explorer.check(lowered, spec, opts)
    end
  end

  @doc """
  Check a single `.beam` file against an already-parsed spec map.
  """
  def check_spec(beam_paths, spec, opts \\ [])
      when is_list(beam_paths) and beam_paths != [] and is_map(spec) do
    with {:ok, lowered} <- load_target(beam_paths, spec, opts) do
      Explorer.check(lowered, spec, opts)
    end
  end

  defp load_optional_spec(nil), do: {:ok, nil}
  defp load_optional_spec(path) when is_binary(path), do: Spec.parse_file(path)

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
end
