defmodule Muro.Lsp.Uri do
  @moduledoc false

  @doc """
  Convert an LSP document URI to an expanded filesystem path.

  Non-`file://` URIs (such as unsaved `untitled:` buffers) map to a
  deterministic synthetic `.muro` path inside `fallback_dir` so relative
  imports and manifest discovery still behave consistently.
  """
  def uri_to_path(uri, fallback_dir \\ File.cwd!()) when is_binary(uri) do
    case URI.parse(uri) do
      %URI{scheme: "file", path: raw_path} when is_binary(raw_path) and raw_path != "" ->
        decoded = URI.decode(raw_path)

        normalized =
          if Regex.match?(~r/\A\/[A-Za-z]:\//, decoded) do
            String.trim_leading(decoded, "/")
          else
            decoded
          end

        Path.expand(normalized)

      _ ->
        hash = Muro.Hash.sha256(uri) |> binary_part(0, 12)
        Path.expand(Path.join(fallback_dir, "__muro_buffer_#{hash}.muro"))
    end
  end

  @doc "Convert a filesystem path to a `file://` URI."
  def path_to_uri(path) when is_binary(path) do
    expanded = Path.expand(path)

    encoded =
      URI.encode(expanded, fn c ->
        c == ?/ or c == ?: or URI.char_unreserved?(c)
      end)

    if String.starts_with?(encoded, "/") do
      "file://" <> encoded
    else
      "file:///" <> encoded
    end
  end
end
