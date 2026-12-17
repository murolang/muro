defmodule Muro.Emit.BufRefuse do
  @moduledoc false

  # A book that mentions `Buf` is refused by every execution backend
  # except C. The scan reads the source book, before elaboration.
  # Assembly uses the same line from `Muro.Emit.AsmScope` once the
  # image is IR, so `--asm-skip-unsupported` can omit that run.

  @tags [:bufty, :withbuf, :buflen, :bufget, :bufset, :bufswap]

  @doc """
  `{:error, message}` names the first run, or else the first data
  declaration, that mentions a buffer. `:ok` is a book with none.
  """
  def prepare(book, kind) when is_list(book) and is_atom(kind) do
    case offender(book) do
      nil -> :ok
      name -> {:error, line(kind, name)}
    end
  end

  @doc "The refusal line for `kind` and one definition name."
  def line(:haskell, name) when is_binary(name), do: "haskell: unsupported in #{name}"
  def line(:bend, name) when is_binary(name), do: "bend: unsupported Buf in #{name}"
  def line(:mbi, name) when is_binary(name), do: "mbi:buf in #{name}"
  def line(:elixir, name) when is_binary(name), do: "elixir: unsupported Buf in #{name}"
  def line(:asm, name) when is_binary(name), do: "asm:scope: run #{name}: Buf"
  def line(:wgsl, name) when is_binary(name), do: "Buf is outside the U32 fragment"

  def line(kind, name) when kind in [:rust, :zig, :js] and is_binary(name),
    do: "c:unsupported: run #{name}: Buf"

  def line(kind, name) when is_atom(kind) and is_binary(name),
    do: "#{kind}: unsupported Buf in #{name}"

  @doc "The first definition name that mentions a buffer, or nil."
  def offender(book) when is_list(book) do
    Enum.find_value(book, &offender_decl/1)
  end

  defp offender_decl(%{mode: :run, name: name} = d) do
    if mentions?(Map.get(d, :body)) or mentions?(Map.get(d, :type)), do: name, else: nil
  end

  defp offender_decl(%{kind: :data, name: name, ctors: ctors}) do
    if mentions?(ctors), do: name, else: nil
  end

  defp offender_decl(_), do: nil

  @doc "True when `term` contains a buffer form."
  def mentions?(term), do: walk(term)

  defp walk(%{} = map), do: Enum.any?(Map.values(map), &walk/1)
  defp walk(t) when is_list(t), do: Enum.any?(t, &walk/1)

  defp walk(t) when is_tuple(t) do
    elem(t, 0) in @tags or Enum.any?(Tuple.to_list(t), &walk/1)
  end

  defp walk(_), do: false
end
