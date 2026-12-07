defmodule Muro.Emit.JS.Host do
  @moduledoc false

  # A `move cross` and a `read cross` are host effects. A stay is not a
  # call. A place, a scheme, and a link are not calls. The name is the
  # one `--node` gives that cross. The module exports `create` only when
  # at least one cross is present, so a book with no cross is unchanged.

  alias Muro.Emit.JS
  alias Muro.Emit.Name
  alias Muro.Emit.Node

  @doc false
  def crosses(book) when is_list(book) do
    book
    |> Enum.reduce_while({:ok, []}, fn entry, {:ok, acc} ->
      case one(entry, book) do
        :skip -> {:cont, {:ok, acc}}
        {:ok, row} -> {:cont, {:ok, [row | acc]}}
        {:error, _} = err -> {:halt, err}
      end
    end)
    |> case do
      {:ok, rows} -> {:ok, Enum.reverse(rows)}
      other -> other
    end
  end

  @doc false
  def finish([], _taken), do: nil

  def finish(crosses, taken) when is_list(crosses) do
    {factory, taken} = Name.claim("create", taken)

    {effects, _} =
      Enum.map_reduce(crosses, taken, fn row, used ->
        {ident, used} = Name.claim(row.base, used)
        {Map.put(row, :ident, ident), used}
      end)

    block = %{factory: factory, effects: effects}

    block
    |> Map.put(:source, source(block))
    |> Map.put(:dts, dts(block))
  end

  defp one(%{kind: :move, mark: :cross} = entry, book) do
    scheme = Map.get(entry, :scheme)
    place = Map.get(entry, :place)

    cond do
      not text?(scheme) ->
        {:error, "c:host (move): unknown scheme"}

      not text?(place) ->
        {:error, "c:host (move): unknown place"}

      true ->
        {:ok, row(scheme, place, book)}
    end
  end

  defp one(%{kind: :read, mark: :cross} = entry, book) do
    name = Map.get(entry, :name)
    endpoint = Map.get(entry, :endpoint)
    place = Map.get(entry, :place)
    head = read_head(name)

    cond do
      not text?(place) ->
        {:error, head <> ": unknown place"}

      not text?(endpoint) ->
        {:error, head <> ": unknown endpoint"}

      true ->
        case find_endpoint(book, endpoint) do
          nil ->
            {:error, head <> ": unknown endpoint #{endpoint}"}

          %{scheme: scheme} when is_binary(scheme) and scheme != "" ->
            {:ok, row(scheme, place, book)}

          _ ->
            {:error, head <> ": unknown scheme"}
        end
    end
  end

  defp one(_entry, _book), do: :skip

  defp row(scheme, place, book) do
    %{
      base: JS.source_id(Node.cross_base(scheme, place)),
      scheme: scheme,
      place: place,
      node: place_node(book, place)
    }
  end

  defp place_node(book, pname) do
    case Enum.find(book, &(Map.get(&1, :kind) == :place and &1.name == pname)) do
      %{place: {:node, node}} when is_binary(node) and node != "" -> node
      _ -> nil
    end
  end

  defp find_endpoint(book, name) do
    Enum.find(book, fn entry ->
      Map.get(entry, :kind) == :endpoint and Map.get(entry, :name) == name
    end)
  end

  defp read_head(name) when is_binary(name) and name != "", do: "c:host in #{name} (read)"
  defp read_head(_), do: "c:host (read)"

  defp text?(name), do: is_binary(name) and name != ""

  defp source(%{factory: factory, effects: effects}) do
    checks = Enum.map_join(effects, "\n", &check_line/1)
    methods = Enum.map_join(effects, ",\n", &method_line/1)

    [
      "// A cross is one host effect. A stay is not a call.",
      "// The function binds the host for this call. The module does not keep it.",
      "// The call is trusted generated code, covered by emit tests. There is no verified compilation.",
      "export function #{factory}(host) {",
      "  if (host === null || typeof host !== \"object\" || Array.isArray(host)) {",
      "    throw new Error(\"missing host effects\");",
      "  }",
      checks,
      "  return {",
      methods,
      "  };",
      "}"
    ]
    |> Enum.join("\n")
  end

  defp check_line(eff) do
    "  if (typeof host.#{eff.ident} !== \"function\") {\n" <>
      "    throw new Error(\"missing host effect #{eff.ident}\");\n" <>
      "  }"
  end

  defp method_line(eff) do
    "    #{eff.ident}() {\n" <>
      "      return host.#{eff.ident}(#{boundary(eff)});\n" <>
      "    }"
  end

  defp boundary(eff) do
    node = if is_binary(eff.node), do: js_str(eff.node), else: "null"

    "{ scheme: #{js_str(eff.scheme)}, place: #{js_str(eff.place)}, node: #{node} }"
  end

  @doc false
  # Scanned from `dts/1`, so a rename of either alias stays reserved.
  def exported_type_names do
    %{factory: "create", effects: []}
    |> dts()
    |> Muro.Emit.Name.type_alias_names()
  end

  defp dts(%{factory: factory, effects: effects}) do
    fields =
      Enum.map_join(effects, "\n", fn eff ->
        "  readonly #{eff.ident}: (boundary: HostBoundary) => unknown;"
      end)

    returns =
      Enum.map_join(effects, "\n", fn eff ->
        "  readonly #{eff.ident}: () => unknown;"
      end)

    [
      "export type HostBoundary = {",
      "  readonly scheme: string;",
      "  readonly place: string;",
      "  readonly node: string | null;",
      "};",
      "",
      "export type HostEffects = {",
      fields,
      "};",
      "",
      "export function #{factory}(host: HostEffects): {",
      returns,
      "};"
    ]
    |> Enum.join("\n")
  end

  # A source name is an identifier. The escape still covers a quote,
  # a backslash, and a line separator, which are string terminators.
  defp js_str(s) when is_binary(s) do
    body =
      s
      |> String.replace("\\", "\\\\")
      |> String.replace("\"", "\\\"")
      |> String.replace("\n", "\\n")
      |> String.replace("\r", "\\r")
      |> String.replace("\u2028", "\\u2028")
      |> String.replace("\u2029", "\\u2029")

    "\"" <> body <> "\""
  end
end
