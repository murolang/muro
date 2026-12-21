defmodule Muro.Lower do
  @moduledoc """
  Lower pure source code from a supported host language into a Muro book.

  The first slice supports `--from rust` (`"rust"`). Unsupported frontends
  and out-of-subset constructs are refused with a message naming the
  construct and its source location; nothing is silently approximated.
  """

  alias Muro.Lower.Rust

  @frontends ["rust"]

  @doc "Supported `--from` language names."
  def frontends, do: @frontends

  @doc """
  Lower a source file at `path` into Muro source text.

  Options:
  - `:from` (required): source language name (`"rust"`).
  - `:laws` (optional): path to a Muro laws file appended to the lowered book.
  """
  def lower_file(path, opts \\ []) when is_binary(path) and is_list(opts) do
    with {:ok, from} <- check_from(Keyword.get(opts, :from)),
         {:ok, source} <- read_file(path, "source"),
         {:ok, laws} <- read_laws(Keyword.get(opts, :laws)) do
      lower_by_frontend(from, source,
        file: Path.basename(path),
        laws: laws
      )
    end
  end

  @doc """
  Lower source text directly into Muro source text.

  Options:
  - `:from` (required): source language name (`"rust"`).
  - `:file` (optional): display label used in the generated header comment.
  - `:laws_source` (optional): Muro laws source text appended to the book.
  - `:laws_label` (optional): display label for `:laws_source`.
  """
  def lower_source(source, opts \\ []) when is_binary(source) and is_list(opts) do
    with {:ok, from} <- check_from(Keyword.get(opts, :from)) do
      laws =
        case Keyword.get(opts, :laws_source) do
          nil -> nil
          text when is_binary(text) -> {Keyword.get(opts, :laws_label, "laws"), text}
        end

      lower_by_frontend(from, source,
        file: Keyword.get(opts, :file),
        laws: laws
      )
    end
  end

  defp check_from(nil),
    do: {:error, "missing --from (supported: #{Enum.join(@frontends, ", ")})"}

  defp check_from(""),
    do: {:error, "missing --from (supported: #{Enum.join(@frontends, ", ")})"}

  defp check_from(name) when is_binary(name) do
    if name in @frontends do
      {:ok, name}
    else
      {:error, "unsupported --from #{inspect(name)} (supported: #{Enum.join(@frontends, ", ")})"}
    end
  end

  defp check_from(other),
    do:
      {:error, "unsupported --from #{inspect(other)} (supported: #{Enum.join(@frontends, ", ")})"}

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

  defp lower_by_frontend("rust", source, opts) do
    Rust.lower(source, opts)
  end
end
