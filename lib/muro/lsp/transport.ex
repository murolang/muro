defmodule Muro.Lsp.Transport do
  @moduledoc false

  @type io_handle :: {:binary | :text, IO.device(), keyword() | nil}

  @doc """
  Switch `device` to raw 8-bit binary mode when supported so LSP
  `Content-Length` byte framing works with UTF-8 payloads without
  double-encoding. Falls back to text mode on `StringIO` devices.
  """
  def prepare(device \\ :standard_io) do
    prev =
      case :io.getopts(device) do
        opts when is_list(opts) -> Keyword.take(opts, [:encoding, :binary])
        _ -> nil
      end

    case :io.setopts(device, encoding: :latin1, binary: true) do
      :ok -> {:binary, device, prev}
      _ -> {:text, device, prev}
    end
  end

  @doc "Restore previous device options saved by `prepare/1`."
  def restore({_mode, _device, nil}), do: :ok

  def restore({_mode, device, prev}) when is_list(prev) do
    _ = :io.setopts(device, prev)
    :ok
  end

  @doc "Encode a JSON-RPC message map with `Content-Length` framing."
  def encode(message) when is_map(message) do
    body = JSON.encode!(message)
    "Content-Length: #{byte_size(body)}\r\n\r\n" <> body
  end

  @doc "Write a framed JSON-RPC message to the prepared transport handle or callback."
  def write_message({:binary, device, _prev}, message) when is_map(message) do
    IO.binwrite(device, encode(message))
  end

  def write_message({:text, device, _prev}, message) when is_map(message) do
    IO.write(device, encode(message))
  end

  def write_message(writer, message) when is_function(writer, 1) and is_map(message) do
    writer.(encode(message))
  end

  @doc """
  Read one framed JSON-RPC message from `handle`.

  Returns `{:ok, map}`, `:eof`, `{:error, {:parse_error, reason}}`,
  or `{:error, reason}`.

  A header that is not UTF-8, or a `Content-Length` that is missing or
  not a non-negative integer, is an error. The caller must stop reading:
  the body boundary is unknown, so continuing would desync the stream.
  """
  def read_message({mode, device, _prev}) when mode in [:binary, :text] do
    try do
      case read_headers(mode, device, nil, false) do
        :eof ->
          :eof

        {:ok, len} ->
          case read_body(mode, device, len) do
            {:ok, body} -> decode_body(body)
            other -> other
          end

        {:error, _} = err ->
          err
      end
    rescue
      e in [ArgumentError, UnicodeConversionError, ErlangError] ->
        {:error, {:malformed_header, Exception.message(e)}}
    end
  end

  @doc """
  Decode all complete framed JSON-RPC messages from a binary stream buffer.

  Returns `{messages, rest}` where `messages` is a list of decoded JSON
  values (or `{:error, reason}` tuples on malformed JSON) and `rest` is
  the unconsumed trailing bytes.

  An invalid or non-UTF-8 header stops the decode. `messages` ends with
  the error and `rest` is empty, so the following bytes are not parsed
  as another frame.
  """
  def decode_stream(buffer) when is_binary(buffer) do
    decode_stream(buffer, [])
  end

  defp decode_stream(buffer, acc) do
    case :binary.match(buffer, "\r\n\r\n") do
      {header_end, 4} ->
        header = binary_part(buffer, 0, header_end)
        after_header = binary_part(buffer, header_end + 4, byte_size(buffer) - header_end - 4)

        case parse_content_length(header) do
          {:ok, len} when byte_size(after_header) >= len ->
            body = binary_part(after_header, 0, len)
            rest = binary_part(after_header, len, byte_size(after_header) - len)
            decode_stream(rest, [decode_body_value(body) | acc])

          {:ok, _len} ->
            {Enum.reverse(acc), buffer}

          {:error, reason} ->
            {Enum.reverse([{:error, reason} | acc]), <<>>}
        end

      :nomatch ->
        {Enum.reverse(acc), buffer}
    end
  end

  defp decode_body(body) do
    case decode_body_value(body) do
      {:error, reason} -> {:error, {:parse_error, inspect(reason)}}
      msg when is_map(msg) -> {:ok, msg}
      _other -> {:error, {:parse_error, "JSON-RPC message must be an object"}}
    end
  end

  defp decode_body_value(body) do
    case JSON.decode(body) do
      {:ok, msg} -> msg
      {:error, reason} -> {:error, reason}
    end
  end

  defp parse_content_length(header) do
    if not String.valid?(header) do
      {:error, :malformed_header}
    else
      header
      |> String.split("\r\n")
      |> Enum.reduce({:error, :missing_content_length}, fn line, acc ->
        case {acc, parse_header_line(line)} do
          {{:error, :invalid_content_length}, _} -> acc
          {{:error, :malformed_header}, _} -> acc
          {_acc, {:content_length, n}} -> {:ok, n}
          {_acc, :invalid_content_length} -> {:error, :invalid_content_length}
          {_acc, :malformed_header} -> {:error, :malformed_header}
          {acc, :other} -> acc
        end
      end)
    end
  end

  defp read_headers(mode, device, content_length, seen_any?) do
    case read_line(mode, device) do
      :eof ->
        :eof

      {:error, reason} ->
        {:error, reason}

      line when is_binary(line) ->
        case consume_header_line(line, content_length, seen_any?) do
          {:continue, next_len, seen?} ->
            read_headers(mode, device, next_len, seen?)

          other ->
            other
        end
    end
  end

  defp consume_header_line(line, content_length, seen_any?) do
    if not String.valid?(line) do
      {:error, :malformed_header}
    else
      trimmed = String.trim_trailing(line, "\n") |> String.trim_trailing("\r")

      cond do
        trimmed == "" and is_integer(content_length) and content_length >= 0 ->
          {:ok, content_length}

        trimmed == "" and seen_any? ->
          {:error, :missing_content_length}

        trimmed == "" ->
          {:continue, nil, false}

        true ->
          case parse_header_line(trimmed) do
            {:content_length, n} -> {:continue, n, true}
            :invalid_content_length -> {:error, :invalid_content_length}
            :malformed_header -> {:error, :malformed_header}
            :other -> {:continue, content_length, true}
          end
      end
    end
  end

  defp parse_header_line(line) do
    if not String.valid?(line) do
      :malformed_header
    else
      case String.split(line, ":", parts: 2) do
        [name, value] ->
          if String.downcase(String.trim(name)) == "content-length" do
            case Integer.parse(String.trim(value)) do
              {n, ""} when n >= 0 -> {:content_length, n}
              _ -> :invalid_content_length
            end
          else
            :other
          end

        _ ->
          :other
      end
    end
  end

  defp read_line(:binary, device), do: IO.binread(device, :line)
  defp read_line(:text, device), do: IO.read(device, :line)

  defp read_body(_mode, _device, 0), do: {:ok, <<>>}

  defp read_body(:binary, device, len) do
    read_binary_exact(device, len, [])
  end

  defp read_body(:text, device, len) do
    read_text_bytes(device, len, [])
  end

  defp read_binary_exact(_device, 0, acc) do
    {:ok, IO.iodata_to_binary(Enum.reverse(acc))}
  end

  defp read_binary_exact(device, remaining, acc) when remaining > 0 do
    case IO.binread(device, remaining) do
      :eof ->
        :eof

      {:error, reason} ->
        {:error, reason}

      chunk when is_binary(chunk) ->
        got = byte_size(chunk)

        if got == 0 do
          :eof
        else
          read_binary_exact(device, remaining - got, [chunk | acc])
        end
    end
  end

  defp read_text_bytes(_device, remaining, acc) when remaining <= 0 do
    {:ok, IO.iodata_to_binary(Enum.reverse(acc))}
  end

  defp read_text_bytes(device, remaining, acc) do
    case IO.read(device, 1) do
      :eof ->
        :eof

      {:error, reason} ->
        {:error, reason}

      chunk when is_binary(chunk) ->
        got = byte_size(chunk)

        if got == 0 do
          :eof
        else
          read_text_bytes(device, remaining - got, [chunk | acc])
        end
    end
  end
end
