defmodule Muro.Lower do
  @moduledoc """
  Lower supported host artifacts into a Muro book.

  Supported `--from` fronts:

    * `"beam"` — compiled `.beam` files (Erlang `gen_server` or Elixir
      `GenServer`) via Core Erlang (`Muro.Beam`)
    * `"rust"` — pure total Rust source files (`Muro.Lower.Rust`)

  Unsupported fronts and out-of-subset constructs are refused with a
  message naming the construct and its source location; nothing is
  silently approximated.
  """

  alias Muro.Beam
  alias Muro.Lower.Rust

  @frontends ["beam", "rust"]

  @doc "Supported `--from` front names."
  def frontends, do: @frontends

  @doc """
  Validate a `--from` front name.

  Returns `{:ok, front}` or `{:error, message}` using the shared refusal
  wording for missing or unsupported fronts.
  """
  def check_from(nil),
    do: {:error, "missing --from (supported: #{Enum.join(@frontends, ", ")})"}

  def check_from(""),
    do: {:error, "missing --from (supported: #{Enum.join(@frontends, ", ")})"}

  def check_from(name) when is_binary(name) do
    if name in @frontends do
      {:ok, name}
    else
      {:error, "unsupported --from #{inspect(name)} (supported: #{Enum.join(@frontends, ", ")})"}
    end
  end

  def check_from(other),
    do:
      {:error, "unsupported --from #{inspect(other)} (supported: #{Enum.join(@frontends, ", ")})"}

  @doc """
  Lower a single file at `path` into Muro source text.

  Options:
  - `:from` (required): front name (`"beam"` or `"rust"`).
  - `:laws` (optional, `"rust"`): path to a Muro laws file appended to the lowered book.
  - `:spec` (optional, `"beam"`): path to a client spec file.
  - `:fuel` (optional, `"beam"`): checker fuel bound.
  """
  def lower_file(path, opts \\ []) when is_binary(path) and is_list(opts) do
    lower_files([path], opts)
  end

  @doc """
  Lower one or more files at `paths` into Muro source text.

  For `"rust"`, expects exactly one `.rs` path. For `"beam"`, accepts one or
  more `.beam` paths (using `:spec` to select the module when multiple are
  given).
  """
  def lower_files(paths, opts \\ []) when is_list(paths) and is_list(opts) do
    with {:ok, from} <- check_from(Keyword.get(opts, :from)) do
      lower_paths(from, paths, opts)
    end
  end

  @doc """
  Lower source text directly into Muro source text.

  Options:
  - `:from` (required): source front name (`"rust"`).
  - `:file` (optional): display label used in the generated header comment.
  - `:laws_source` (optional): Muro laws source text appended to the book.
  - `:laws_label` (optional): display label for `:laws_source`.
  """
  def lower_source(source, opts \\ []) when is_binary(source) and is_list(opts) do
    with {:ok, from} <- check_from(Keyword.get(opts, :from)) do
      case from do
        "rust" ->
          laws =
            case Keyword.get(opts, :laws_source) do
              nil -> nil
              text when is_binary(text) -> {Keyword.get(opts, :laws_label, "laws"), text}
            end

          Rust.lower(source,
            file: Keyword.get(opts, :file),
            laws: laws
          )

        "beam" ->
          {:error, "beam lowering reads compiled .beam files; use lower_file/2 or lower_files/2"}
      end
    end
  end

  defp lower_paths("rust", [path], opts) when is_binary(path) do
    with {:ok, source} <- read_file(path, "source"),
         {:ok, laws} <- read_laws(Keyword.get(opts, :laws)) do
      Rust.lower(source,
        file: Path.basename(path),
        laws: laws
      )
    end
  end

  defp lower_paths("rust", [], _opts), do: {:error, "expected one source file"}

  defp lower_paths("rust", paths, _opts),
    do: {:error, "expected one source file, got #{length(paths)}"}

  defp lower_paths("beam", [], _opts), do: {:error, "expected at least one .beam file"}

  defp lower_paths("beam", paths, opts) do
    beam_opts =
      opts
      |> Keyword.take([:spec, :fuel])
      |> Enum.reject(fn {_k, v} -> is_nil(v) end)

    Beam.print_muro(paths, beam_opts)
  end

  defp read_file(path, kind) do
    case File.read(path) do
      {:ok, content} ->
        {:ok, content}

      {:error, reason} ->
        {:error, "cannot read #{kind} file #{path}: #{:file.format_error(reason)}"}
    end
  end

  defp read_laws(nil), do: {:ok, nil}

  defp read_laws(path) when is_binary(path) do
    case read_file(path, "laws") do
      {:ok, text} -> {:ok, {Path.basename(path), text}}
      {:error, _} = err -> err
    end
  end
end
