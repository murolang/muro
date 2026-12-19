defmodule Muro.Lsp.Position do
  @moduledoc false

  alias Muro.{Lexer, Print}

  @type encoding :: :utf16 | :utf8

  @doc "Convert a UTF-8 byte offset into `src` to a 0-based LSP Position map."
  def byte_to_lsp(src, byte_off, encoding \\ :utf16)
      when is_binary(src) and is_integer(byte_off) do
    n = clamp(byte_off, 0, byte_size(src))
    {line1, col1} = Print.byte_to_pos(src, n)
    loc_to_lsp(src, {line1, col1}, encoding)
  end

  @doc """
  Convert a Muro 1-based `{line, utf8_byte_column}` location to a
  0-based LSP Position map using `encoding` (`:utf16` or `:utf8`).
  """
  def loc_to_lsp(src, {line1, col1}, encoding \\ :utf16)
      when is_binary(src) and is_integer(line1) and is_integer(col1) do
    lines = String.split(src, "\n")
    line_count = length(lines)
    line0 = clamp(line1 - 1, 0, max(line_count - 1, 0))
    line_text = Enum.at(lines, line0, "")
    byte_col0 = clamp(col1 - 1, 0, byte_size(line_text))
    char0 = byte_col_to_char(line_text, byte_col0, encoding)
    %{"line" => line0, "character" => char0}
  end

  @doc "Convert a 0-based LSP Position map to a UTF-8 byte offset in `src`."
  def lsp_to_byte(src, pos, encoding \\ :utf16)

  def lsp_to_byte(src, %{"line" => line0, "character" => char0}, encoding)
      when is_binary(src) and is_integer(line0) and is_integer(char0) do
    lines = String.split(src, "\n")
    line_count = length(lines)

    cond do
      line0 < 0 ->
        0

      line0 >= line_count ->
        byte_size(src)

      true ->
        line_start = line_start_offset(lines, line0, 0)
        line_text = Enum.at(lines, line0, "")
        byte_col = char_to_byte_col(line_text, max(char0, 0), encoding)
        clamp(line_start + byte_col, 0, byte_size(src))
    end
  end

  def lsp_to_byte(_src, _pos, _encoding), do: :error

  @doc "Convert a half-open UTF-8 byte range `[a, b)` in `src` to an LSP Range map."
  def byte_range_to_lsp(src, a, b, encoding \\ :utf16)
      when is_binary(src) and is_integer(a) and is_integer(b) do
    a = clamp(a, 0, byte_size(src))
    b = clamp(max(b, a), 0, byte_size(src))
    %{"start" => byte_to_lsp(src, a, encoding), "end" => byte_to_lsp(src, b, encoding)}
  end

  @doc """
  Build a non-empty LSP Range starting at Muro 1-based `{line1, col1}`.

  When a non-whitespace token starts at or covers that byte offset, the
  range spans that token. Otherwise it spans one character (or stays a
  zero-width point at end of line).
  """
  def point_range(src, {line1, col1}, encoding \\ :utf16)
      when is_binary(src) and is_integer(line1) and is_integer(col1) do
    case Print.pos_to_byte(src, max(line1, 1), max(col1, 1)) do
      off when is_integer(off) ->
        {a, b} = token_extent_at(src, off)
        byte_range_to_lsp(src, a, b, encoding)

      nil ->
        pos = loc_to_lsp(src, {line1, col1}, encoding)
        %{"start" => pos, "end" => pos}
    end
  end

  @doc """
  Trim trailing whitespace and comments from a parser declaration
  `{start_byte, end_byte}` extent so the span ends on the declaration's
  last token.
  """
  def trimmed_extent(src, {a, b})
      when is_binary(src) and is_integer(a) and is_integer(b) do
    a = clamp(a, 0, byte_size(src))
    b = clamp(max(b, a), 0, byte_size(src))

    if b <= a do
      {a, b}
    else
      slice = binary_part(src, a, b - a)

      last_end =
        slice
        |> Lexer.tokenize()
        |> Enum.reduce(nil, fn
          {kind, _s, e}, _acc when kind not in [:whitespace, :comment] -> a + e
          _tok, acc -> acc
        end)

      case last_end do
        e when is_integer(e) and e >= a -> {a, e}
        _ -> {a, b}
      end
    end
  end

  @doc "Return the byte extent `{a, b}` of the token at `off`, or a 1-scalar fallback."
  def token_extent_at(src, off) when is_binary(src) and is_integer(off) do
    n = byte_size(src)

    cond do
      n == 0 ->
        {0, 0}

      off >= n ->
        {n, n}

      off < 0 ->
        {0, 0}

      true ->
        # Tokenize only the line containing `off` for speed on large files.
        {line_start, line_end} = line_bounds(src, off)
        rel = off - line_start
        line_slice = binary_part(src, line_start, line_end - line_start)

        found =
          line_slice
          |> Lexer.tokenize()
          |> Enum.find(fn
            {kind, s, e} when kind != :whitespace -> rel >= s and rel < e
            _ -> false
          end)

        case found do
          {_kind, s, e} ->
            {line_start + s, line_start + e}

          nil ->
            next = next_scalar_end(src, off)
            {off, next}
        end
    end
  end

  @doc """
  Apply LSP `contentChanges` (full or incremental) to `text`.

  Returns `{:ok, binary}` or `{:error, :invalid_range | :invalid_content_change}`
  when a change is not a full-document replacement or a range whose
  `line` and `character` are non-negative integers.
  """
  def apply_content_changes(text, changes, encoding \\ :utf16)
      when is_binary(text) and is_list(changes) do
    Enum.reduce_while(changes, {:ok, text}, fn change, {:ok, acc} ->
      case apply_one_change(acc, change, encoding) do
        {:ok, next} -> {:cont, {:ok, next}}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp apply_one_change(text, %{"range" => range, "text" => replacement}, encoding)
       when is_binary(replacement) do
    case range do
      %{"start" => start_pos, "end" => end_pos} when is_map(start_pos) and is_map(end_pos) ->
        with {:ok, a} <- position_byte(text, start_pos, encoding),
             {:ok, b} <- position_byte(text, end_pos, encoding) do
          b = max(a, b)

          {:ok,
           binary_part(text, 0, a) <> replacement <> binary_part(text, b, byte_size(text) - b)}
        end

      _ ->
        {:error, :invalid_range}
    end
  end

  defp apply_one_change(_text, %{"text" => full} = change, _encoding)
       when is_binary(full) and not is_map_key(change, "range") do
    {:ok, full}
  end

  defp apply_one_change(_text, _change, _encoding), do: {:error, :invalid_content_change}

  defp position_byte(text, %{"line" => line, "character" => char}, encoding)
       when is_integer(line) and is_integer(char) and line >= 0 and char >= 0 do
    case lsp_to_byte(text, %{"line" => line, "character" => char}, encoding) do
      off when is_integer(off) -> {:ok, off}
      :error -> {:error, :invalid_range}
    end
  end

  defp position_byte(_text, _pos, _encoding), do: {:error, :invalid_range}

  @doc "True when `inner` range is completely contained in `outer` range."
  def range_contains?(
        %{"start" => os, "end" => oe},
        %{"start" => is, "end" => ie}
      ) do
    pos_le?(os, is) and pos_le?(is, ie) and pos_le?(ie, oe)
  end

  defp pos_le?(%{"line" => l1, "character" => c1}, %{"line" => l2, "character" => c2}) do
    l1 < l2 or (l1 == l2 and c1 <= c2)
  end

  defp byte_col_to_char(line, byte_col, :utf8) do
    clean = String.trim_trailing(line, "\r")
    clamp(byte_col, 0, byte_size(clean))
  end

  defp byte_col_to_char(line, byte_col, :utf16) do
    clean = String.trim_trailing(line, "\r")
    prefix = binary_part(clean, 0, clamp(byte_col, 0, byte_size(clean)))
    count_utf16(prefix, 0)
  end

  defp count_utf16(<<>>, acc), do: acc

  defp count_utf16(<<cp::utf8, rest::binary>>, acc) when cp > 0xFFFF do
    count_utf16(rest, acc + 2)
  end

  defp count_utf16(<<_cp::utf8, rest::binary>>, acc) do
    count_utf16(rest, acc + 1)
  end

  defp count_utf16(<<_byte, rest::binary>>, acc) do
    count_utf16(rest, acc + 1)
  end

  defp char_to_byte_col(line, char0, :utf8) do
    clean = String.trim_trailing(line, "\r")
    snap_utf8_boundary(clean, clamp(char0, 0, byte_size(clean)), 0)
  end

  defp char_to_byte_col(line, char0, :utf16) do
    clean = String.trim_trailing(line, "\r")
    take_utf16_bytes(clean, char0, 0)
  end

  defp snap_utf8_boundary(_bin, target, acc) when acc >= target, do: acc
  defp snap_utf8_boundary(<<>>, _target, acc), do: acc

  defp snap_utf8_boundary(<<cp::utf8, rest::binary>>, target, acc) do
    len = byte_size(<<cp::utf8>>)
    if acc + len <= target, do: snap_utf8_boundary(rest, target, acc + len), else: acc
  end

  defp snap_utf8_boundary(<<_byte, rest::binary>>, target, acc) do
    snap_utf8_boundary(rest, target, acc + 1)
  end

  defp take_utf16_bytes(_bin, rem, acc) when rem <= 0, do: acc
  defp take_utf16_bytes(<<>>, _rem, acc), do: acc

  defp take_utf16_bytes(<<cp::utf8, rest::binary>>, rem, acc) when cp > 0xFFFF do
    take_utf16_bytes(rest, rem - 2, acc + 4)
  end

  defp take_utf16_bytes(<<cp::utf8, rest::binary>>, rem, acc) do
    take_utf16_bytes(rest, rem - 1, acc + utf8_len(cp))
  end

  defp take_utf16_bytes(<<_byte, rest::binary>>, rem, acc) do
    take_utf16_bytes(rest, rem - 1, acc + 1)
  end

  defp utf8_len(cp) when cp < 0x80, do: 1
  defp utf8_len(cp) when cp < 0x800, do: 2
  defp utf8_len(_cp), do: 3

  defp line_start_offset(_lines, 0, acc), do: acc

  defp line_start_offset([line | rest], n, acc) do
    line_start_offset(rest, n - 1, acc + byte_size(line) + 1)
  end

  defp line_start_offset([], _n, acc), do: acc

  defp line_bounds(src, off) do
    start = find_line_start(src, off)
    stop = find_line_end(src, off)
    {start, stop}
  end

  defp find_line_start(_src, 0), do: 0

  defp find_line_start(src, i) do
    if binary_part(src, i - 1, 1) == "\n", do: i, else: find_line_start(src, i - 1)
  end

  defp find_line_end(src, i) do
    n = byte_size(src)

    cond do
      i >= n -> n
      binary_part(src, i, 1) == "\n" -> i
      true -> find_line_end(src, i + 1)
    end
  end

  defp next_scalar_end(src, off) do
    n = byte_size(src)

    if off >= n do
      n
    else
      case binary_part(src, off, n - off) do
        <<"\n", _::binary>> -> off
        <<"\r", _::binary>> -> off
        <<cp::utf8, _::binary>> -> off + byte_size(<<cp::utf8>>)
        _ -> off + 1
      end
    end
  end

  defp clamp(val, lo, hi), do: val |> max(lo) |> min(hi)
end
