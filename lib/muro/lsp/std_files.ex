defmodule Muro.Lsp.StdFiles do
  @moduledoc false

  alias Muro.{Prelude, Std}

  @doc """
  Resolve a virtual Muro source id (`"std:<name>"` or `"prelude"`) to
  a readable `.muro` file path on disk so LSP clients can navigate to it.

  Prefers a matching file in the active workspace checkout (`lib/muro/std/`
  or `lib/muro/prelude.muro`) when its bytes match the compiled copy, and
  otherwise materializes the embedded files in a temporary cache directory.
  """
  def resolve(id, workspace_root \\ nil)

  def resolve("std:" <> name, workspace_root) do
    case Std.source(name) do
      {:ok, bytes} ->
        case find_checkout_file(["lib", "muro", "std", name], bytes, workspace_root) do
          {:ok, path} -> {:ok, path}
          :error -> materialize_std(name)
        end

      :error ->
        :error
    end
  end

  def resolve("prelude", workspace_root) do
    bytes = Prelude.source()

    case find_checkout_file(["lib", "muro", "prelude.muro"], bytes, workspace_root) do
      {:ok, path} -> {:ok, path}
      :error -> materialize_prelude(bytes)
    end
  end

  def resolve(path, _workspace_root) when is_binary(path) do
    {:ok, Path.expand(path)}
  end

  @doc "Read source text for a file path, `std:` id, or `prelude`, checking in-memory `sources` first."
  def source_for("std:" <> name, _sources), do: Std.source(name)
  def source_for("prelude", _sources), do: {:ok, Prelude.source()}

  def source_for(path, sources) when is_binary(path) and is_map(sources) do
    expanded = Path.expand(path)

    case Map.fetch(sources, expanded) do
      {:ok, text} ->
        {:ok, text}

      :error ->
        case Map.fetch(sources, Muro.Manifest.canonical(expanded)) do
          {:ok, text} ->
            {:ok, text}

          :error ->
            case File.read(expanded) do
              {:ok, text} -> {:ok, text}
              _ -> :error
            end
        end
    end
  end

  def source_for(_, _), do: :error

  defp find_checkout_file(parts, expected_bytes, workspace_root) do
    roots =
      [workspace_root, File.cwd!()]
      |> Enum.reject(&(not is_binary(&1) or &1 == ""))
      |> Enum.map(&Path.expand/1)
      |> Enum.uniq()

    Enum.find_value(roots, :error, fn root ->
      candidate = Path.join([root | parts])

      case File.read(candidate) do
        {:ok, ^expected_bytes} -> {:ok, candidate}
        _ -> nil
      end
    end)
  end

  # Materialize every std book together in the same directory so relative
  # imports inside a std book (such as `import "maybe.muro"` in `list.muro`)
  # also resolve cleanly when the editor opens the target file.
  defp materialize_std(target_name) do
    dir = Path.join([cache_root(), "std"])

    with :ok <- File.mkdir_p(dir) do
      Enum.each(Std.names(), fn name ->
        {:ok, bytes} = Std.source(name)
        ensure_file(Path.join(dir, name), bytes)
      end)

      {:ok, Path.join(dir, target_name)}
    end
  end

  defp materialize_prelude(bytes) do
    dir = cache_root()

    with :ok <- File.mkdir_p(dir) do
      path = Path.join(dir, "prelude.muro")
      ensure_file(path, bytes)
      {:ok, path}
    end
  end

  defp ensure_file(path, bytes) do
    case File.read(path) do
      {:ok, ^bytes} -> :ok
      _ -> File.write(path, bytes)
    end
  end

  defp cache_root do
    version =
      case Application.spec(:muro, :vsn) do
        vsn when is_list(vsn) -> List.to_string(vsn)
        _ -> "dev"
      end

    Path.join([System.tmp_dir!(), "muro-lsp", version])
  end
end
