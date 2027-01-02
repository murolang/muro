defmodule Muro.CoreErlang do
  @moduledoc """
  Sequential Core Erlang semantics and emitter validation books embedded in the compiler.

  `import "core-erlang:kernel.muro"` and `import "core-erlang:validate.muro"`
  load the embedded copies of `core-erlang/kernel.muro` and
  `core-erlang/validate.muro`, so generated sidecar certificates verify from any
  directory, a Hex archive, or a self-contained executable without relying on a
  repository checkout path.
  """

  @books ~w(kernel.muro validate.muro)
  @root Path.expand("../../core-erlang", __DIR__)

  for name <- @books do
    @external_resource Path.join(@root, name)
  end

  @sources Map.new(@books, fn name ->
             {name, File.read!(Path.join(@root, name))}
           end)

  @doc "Embedded Core Erlang book names, sorted."
  def names, do: @books

  @doc "Virtual file id of an embedded Core Erlang book."
  def id(name) when is_binary(name), do: "core-erlang:" <> name

  @doc "True when `path` is a `core-erlang:` virtual file id."
  def id?("core-erlang:" <> _), do: true
  def id?(_path), do: false

  @doc "The embedded source of `name`, or `:error` when unknown."
  def source(name) when is_binary(name) do
    case Map.fetch(@sources, name) do
      {:ok, bytes} -> {:ok, bytes}
      :error -> :error
    end
  end

  @doc "Classify the text after `core-erlang:`."
  def classify(rest) when is_binary(rest) do
    if escape?(rest) do
      :escape
    else
      {:ok, collapse(rest)}
    end
  end

  @doc "Resolve `rel` relative to a `core-erlang:` virtual file id."
  def relative("core-erlang:" <> from, rel) when is_binary(rel) do
    dir = Path.dirname(from)
    joined = if dir == ".", do: rel, else: dir <> "/" <> rel
    classify(joined)
  end

  defp escape?(rest) do
    String.starts_with?(rest, "/") or String.contains?(rest, "\\") or
      String.contains?(rest, "\n") or String.contains?(rest, <<0>>) or
      Enum.any?(segments(rest), &(&1 == ".."))
  end

  defp collapse(rest) do
    rest
    |> segments()
    |> Enum.reject(&(&1 in [".", ""]))
    |> Enum.join("/")
  end

  defp segments(rest), do: String.split(rest, "/")
end
