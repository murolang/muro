defmodule Muro.Emit.PytestOrderTerm do
  @moduledoc false

  # An Elixir term as a Python literal. Atoms and binaries are strings.
  # Map keys are emitted in a fixed order: atoms, then binaries, then
  # integers, then everything else. A one-element tuple keeps its comma.

  def emit(term) do
    check!(term)
    IO.iodata_to_binary(iodata(term))
  end

  # Two Elixir keys can print as one Python key. An atom and a binary
  # both become a quoted string. Fail the emit rather than drop a key.
  defp check!(%MapSet{}), do: raise(ArgumentError, "pytest: cannot encode a set")

  defp check!(term) when is_struct(term) do
    raise ArgumentError, "pytest: cannot encode #{inspect(term)}"
  end

  defp check!(term) when is_map(term) do
    Enum.reduce(term, %{}, fn {key, value}, seen ->
      check!(key)
      check!(value)
      text = IO.iodata_to_binary(iodata(key))

      if Map.has_key?(seen, text) do
        raise ArgumentError, "pytest: map key collision"
      else
        Map.put(seen, text, true)
      end
    end)

    :ok
  end

  defp check!(term) when is_list(term), do: Enum.each(term, &check!/1)
  defp check!(term) when is_tuple(term), do: term |> Tuple.to_list() |> Enum.each(&check!/1)
  defp check!(_term), do: :ok

  def iodata(term) when is_nil(term), do: "None"
  def iodata(term) when is_atom(term), do: str(Atom.to_string(term))
  def iodata(term) when is_binary(term), do: str(term)
  def iodata(term) when is_integer(term), do: Integer.to_string(term)
  def iodata(term) when is_float(term), do: float_lit(term)

  def iodata(%MapSet{}), do: raise(ArgumentError, "pytest: cannot encode a set")

  def iodata(term) when is_list(term) do
    ["[", Enum.map_intersperse(term, ", ", &iodata/1), "]"]
  end

  def iodata(term) when is_tuple(term) do
    items = term |> Tuple.to_list() |> Enum.map_intersperse(", ", &iodata/1)

    case tuple_size(term) do
      1 -> ["(", items, ",)"]
      _ -> ["(", items, ")"]
    end
  end

  def iodata(term) when is_map(term) do
    pairs =
      term
      |> Map.to_list()
      |> Enum.sort_by(fn {key, _} -> sort_key(key) end)
      |> Enum.map_intersperse(", ", fn {key, value} ->
        [iodata(key), ": ", iodata(value)]
      end)

    ["{", pairs, "}"]
  end

  def iodata(term) do
    raise ArgumentError, "pytest: cannot encode #{inspect(term)}"
  end

  defp sort_key(key) when is_atom(key), do: {0, Atom.to_string(key)}
  defp sort_key(key) when is_binary(key), do: {1, key}
  defp sort_key(key) when is_integer(key), do: {2, key}
  defp sort_key(key) when is_float(key), do: {3, key}
  defp sort_key(key), do: {4, inspect(key)}

  defp float_lit(n) do
    text = :erlang.float_to_binary(n, [:short])
    if String.contains?(text, ".") or String.contains?(text, "e"), do: text, else: text <> ".0"
  end

  defp str(text), do: "\"" <> str_body(text) <> "\""

  defp str_body(<<>>), do: ""

  defp str_body(<<char::utf8, rest::binary>>) do
    str_char(char) <> str_body(rest)
  end

  defp str_body(<<byte, rest::binary>>) do
    "\\x" <> hex(byte) <> str_body(rest)
  end

  defp str_char(?"), do: "\\\""
  defp str_char(?\\), do: "\\\\"
  defp str_char(?\n), do: "\\n"
  defp str_char(?\r), do: "\\r"
  defp str_char(?\t), do: "\\t"
  defp str_char(char) when char < 32 or char == 127, do: "\\u" <> hex4(char)
  defp str_char(char) when char > 0xFFFF, do: "\\U" <> hex8(char)
  defp str_char(char) when char > 126, do: <<char::utf8>>
  defp str_char(char), do: <<char>>

  defp hex(byte), do: byte |> Integer.to_string(16) |> String.pad_leading(2, "0")

  defp hex4(char),
    do: char |> Integer.to_string(16) |> String.downcase() |> String.pad_leading(4, "0")

  defp hex8(char),
    do: char |> Integer.to_string(16) |> String.downcase() |> String.pad_leading(8, "0")
end
