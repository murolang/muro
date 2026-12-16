defmodule Muro.Lower.Rust.Lexer do
  @moduledoc """
  Hand-written lexer for the pure Rust subset accepted by `muro lower --from rust`.

  Every token carries a 1-based `{line, col}` location. Unknown characters,
  unterminated comments, and malformed literals fail with `line:col` messages.
  Out-of-subset tokens such as strings, chars, floats, and lifetimes are
  lexed as explicit token kinds so the parser can report precise refusals.
  """

  @type span :: {pos_integer(), pos_integer()}
  @type token ::
          {:kw, String.t(), span()}
          | {:ident, String.t(), span()}
          | {:underscore, String.t(), span()}
          | {:int_lit, non_neg_integer(), String.t() | nil, span()}
          | {:float_lit, String.t(), span()}
          | {:str_lit, String.t(), span()}
          | {:byte_str_lit, String.t(), span()}
          | {:char_lit, String.t(), span()}
          | {:byte_lit, String.t(), span()}
          | {:lifetime, String.t(), span()}
          | {:sym, String.t(), span()}
          | {:eof, nil, span()}

  @keywords MapSet.new(~w(
    as async await break const continue crate dyn else enum extern false fn
    for if impl in let loop macro_rules match mod move mut pub ref return
    self Self static struct super trait true type union unsafe use where
    while yield try abstract become box do final macro override priv typeof
    unsized virtual
  ))

  @float_suffixes MapSet.new(~w(f16 f32 f64 f128))

  @spec tokenize(String.t()) :: {:ok, [token()]} | {:error, String.t()}
  def tokenize(source) when is_binary(source) do
    scan(source, 1, 1, [])
  end

  defp scan(<<>>, line, col, acc) do
    {:ok, Enum.reverse([{:eof, nil, {line, col}} | acc])}
  end

  # Whitespace
  defp scan(<<"\r\n", rest::binary>>, line, _col, acc) do
    scan(rest, line + 1, 1, acc)
  end

  defp scan(<<"\n", rest::binary>>, line, _col, acc) do
    scan(rest, line + 1, 1, acc)
  end

  defp scan(<<c, rest::binary>>, line, col, acc) when c in [?\s, ?\t, ?\r] do
    scan(rest, line, col + 1, acc)
  end

  # Line comment (including /// and //!)
  defp scan(<<"//", rest::binary>>, line, _col, acc) do
    {rest2, line2, col2} = skip_line_comment(rest, line)
    scan(rest2, line2, col2, acc)
  end

  # Nested block comment /* ... */
  defp scan(<<"/*", rest::binary>>, line, col, acc) do
    case skip_block_comment(rest, line, col + 2, 1, {line, col}) do
      {:ok, rest2, line2, col2} -> scan(rest2, line2, col2, acc)
      {:error, _} = err -> err
    end
  end

  # Raw identifier r#ident
  defp scan(<<"r#", c, _rest::binary>>, line, col, _acc)
       when c in ?a..?z or c in ?A..?Z or c == ?_ do
    {:error, "#{line}:#{col}: raw identifiers ('r#...') are not supported"}
  end

  # Raw string r"..." / r#"..."# and raw byte string br"..." / br#"..."#
  defp scan(<<"br\"", rest::binary>>, line, col, acc) do
    case scan_raw_string(rest, 0, line, col + 3, {line, col}) do
      {:ok, rest2, line2, col2} ->
        scan(rest2, line2, col2, [{:byte_str_lit, "br\"...\"", {line, col}} | acc])

      {:error, _} = err ->
        err
    end
  end

  defp scan(<<"br#", rest::binary>>, line, col, acc) do
    case scan_raw_string_hashes(rest, 1, line, col + 3, {line, col}) do
      {:ok, rest2, line2, col2} ->
        scan(rest2, line2, col2, [{:byte_str_lit, "br#\"...\"#", {line, col}} | acc])

      {:error, _} = err ->
        err
    end
  end

  defp scan(<<"r\"", rest::binary>>, line, col, acc) do
    case scan_raw_string(rest, 0, line, col + 2, {line, col}) do
      {:ok, rest2, line2, col2} ->
        scan(rest2, line2, col2, [{:str_lit, "r\"...\"", {line, col}} | acc])

      {:error, _} = err ->
        err
    end
  end

  defp scan(<<"r#", rest::binary>>, line, col, acc) do
    case scan_raw_string_hashes(rest, 1, line, col + 2, {line, col}) do
      {:ok, rest2, line2, col2} ->
        scan(rest2, line2, col2, [{:str_lit, "r#\"...\"#", {line, col}} | acc])

      {:error, _} = err ->
        err
    end
  end

  # Byte string b"..."
  defp scan(<<"b\"", rest::binary>>, line, col, acc) do
    case scan_quoted(rest, ?", line, col + 2, {line, col}, "byte string literal") do
      {:ok, raw, rest2, line2, col2} ->
        scan(rest2, line2, col2, [{:byte_str_lit, "b\"" <> raw <> "\"", {line, col}} | acc])

      {:error, _} = err ->
        err
    end
  end

  # Byte literal b'x'
  defp scan(<<"b'", rest::binary>>, line, col, acc) do
    case scan_quoted(rest, ?', line, col + 2, {line, col}, "byte literal") do
      {:ok, raw, rest2, line2, col2} ->
        scan(rest2, line2, col2, [{:byte_lit, "b'" <> raw <> "'", {line, col}} | acc])

      {:error, _} = err ->
        err
    end
  end

  # C string literal c"..."
  defp scan(<<"c\"", rest::binary>>, line, col, acc) do
    case scan_quoted(rest, ?", line, col + 2, {line, col}, "C string literal") do
      {:ok, raw, rest2, line2, col2} ->
        scan(rest2, line2, col2, [{:str_lit, "c\"" <> raw <> "\"", {line, col}} | acc])

      {:error, _} = err ->
        err
    end
  end

  # String literal "..."
  defp scan(<<"\"", rest::binary>>, line, col, acc) do
    case scan_quoted(rest, ?", line, col + 1, {line, col}, "string literal") do
      {:ok, raw, rest2, line2, col2} ->
        scan(rest2, line2, col2, [{:str_lit, raw, {line, col}} | acc])

      {:error, _} = err ->
        err
    end
  end

  # Char literal or lifetime starting with '
  defp scan(<<"'", rest::binary>>, line, col, acc) do
    case scan_tick(rest, line, col) do
      {:ok, tok, rest2, line2, col2} -> scan(rest2, line2, col2, [tok | acc])
      {:error, _} = err -> err
    end
  end

  # Numbers (integer or float)
  defp scan(<<c, _rest::binary>> = src, line, col, acc) when c in ?0..?9 do
    case scan_number(src, line, col) do
      {:ok, tok, rest2, col2} -> scan(rest2, line, col2, [tok | acc])
      {:error, _} = err -> err
    end
  end

  # Identifiers & keywords
  defp scan(<<c, _rest::binary>> = src, line, col, acc)
       when c in ?a..?z or c in ?A..?Z or c == ?_ do
    {word, rest2, len} = take_ident(src)

    tok =
      cond do
        word == "_" -> {:underscore, "_", {line, col}}
        MapSet.member?(@keywords, word) -> {:kw, word, {line, col}}
        true -> {:ident, word, {line, col}}
      end

    scan(rest2, line, col + len, [tok | acc])
  end

  # 3-character symbols
  defp scan(<<sym::binary-size(3), rest::binary>>, line, col, acc)
       when sym in ["..=", "<<=", ">>="] do
    scan(rest, line, col + 3, [{:sym, sym, {line, col}} | acc])
  end

  # 2-character symbols
  defp scan(<<sym::binary-size(2), rest::binary>>, line, col, acc)
       when sym in [
              "::",
              "->",
              "=>",
              "..",
              "==",
              "!=",
              "<=",
              ">=",
              "&&",
              "||",
              "<<",
              ">>",
              "+=",
              "-=",
              "*=",
              "/=",
              "%=",
              "&=",
              "|=",
              "^="
            ] do
    scan(rest, line, col + 2, [{:sym, sym, {line, col}} | acc])
  end

  # 1-character symbols
  defp scan(<<c, rest::binary>>, line, col, acc)
       when c in ~c"+-*/%!&|^=<>(){}[],;:.?\#@" do
    scan(rest, line, col + 1, [{:sym, <<c>>, {line, col}} | acc])
  end

  # Anything else is an unrecognized character
  defp scan(src, line, col, _acc) do
    {ch, _} = String.next_codepoint(src)
    {:error, "#{line}:#{col}: unexpected character #{inspect(ch)}"}
  end

  # -- comments ---------------------------------------------------------------

  defp skip_line_comment(<<"\r\n", rest::binary>>, line), do: {rest, line + 1, 1}
  defp skip_line_comment(<<"\n", rest::binary>>, line), do: {rest, line + 1, 1}
  defp skip_line_comment(<<>>, line), do: {<<>>, line, 1}
  defp skip_line_comment(<<_::utf8, rest::binary>>, line), do: skip_line_comment(rest, line)

  defp skip_block_comment(<<>>, _line, _col, _depth, {sl, sc}) do
    {:error, "#{sl}:#{sc}: unterminated block comment"}
  end

  defp skip_block_comment(<<"/*", rest::binary>>, line, col, depth, start) do
    skip_block_comment(rest, line, col + 2, depth + 1, start)
  end

  defp skip_block_comment(<<"*/", rest::binary>>, line, col, 1, _start) do
    {:ok, rest, line, col + 2}
  end

  defp skip_block_comment(<<"*/", rest::binary>>, line, col, depth, start) do
    skip_block_comment(rest, line, col + 2, depth - 1, start)
  end

  defp skip_block_comment(<<"\r\n", rest::binary>>, line, _col, depth, start) do
    skip_block_comment(rest, line + 1, 1, depth, start)
  end

  defp skip_block_comment(<<"\n", rest::binary>>, line, _col, depth, start) do
    skip_block_comment(rest, line + 1, 1, depth, start)
  end

  defp skip_block_comment(<<_::utf8, rest::binary>>, line, col, depth, start) do
    skip_block_comment(rest, line, col + 1, depth, start)
  end

  # -- strings, chars, lifetimes ----------------------------------------------

  defp scan_quoted(src, quote_ch, line, col, start, label) do
    scan_quoted_loop(src, quote_ch, line, col, start, label, [])
  end

  defp scan_quoted_loop(<<>>, _q, _line, _col, {sl, sc}, label, _acc) do
    {:error, "#{sl}:#{sc}: unterminated #{label}"}
  end

  defp scan_quoted_loop(<<q, rest::binary>>, q, line, col, _start, _label, acc) do
    {:ok, acc |> Enum.reverse() |> IO.iodata_to_binary(), rest, line, col + 1}
  end

  defp scan_quoted_loop(<<"\\", c::utf8, rest::binary>>, q, line, col, start, label, acc) do
    {line2, col2} = if c == ?\n, do: {line + 1, 1}, else: {line, col + 2}
    scan_quoted_loop(rest, q, line2, col2, start, label, [<<"\\", c::utf8>> | acc])
  end

  defp scan_quoted_loop(<<"\r\n", rest::binary>>, q, line, _col, start, label, acc) do
    scan_quoted_loop(rest, q, line + 1, 1, start, label, ["\r\n" | acc])
  end

  defp scan_quoted_loop(<<"\n", rest::binary>>, q, line, _col, start, label, acc) do
    scan_quoted_loop(rest, q, line + 1, 1, start, label, ["\n" | acc])
  end

  defp scan_quoted_loop(<<c::utf8, rest::binary>>, q, line, col, start, label, acc) do
    scan_quoted_loop(rest, q, line, col + 1, start, label, [<<c::utf8>> | acc])
  end

  defp scan_raw_string_hashes(<<"#", rest::binary>>, hashes, line, col, start) do
    scan_raw_string_hashes(rest, hashes + 1, line, col + 1, start)
  end

  defp scan_raw_string_hashes(<<"\"", rest::binary>>, hashes, line, col, start) do
    scan_raw_string(rest, hashes, line, col + 1, start)
  end

  defp scan_raw_string_hashes(_rest, _hashes, _line, _col, {sl, sc}) do
    {:error, "#{sl}:#{sc}: malformed raw string literal"}
  end

  defp scan_raw_string(<<>>, _hashes, _line, _col, {sl, sc}) do
    {:error, "#{sl}:#{sc}: unterminated raw string literal"}
  end

  defp scan_raw_string(<<"\"", rest::binary>>, hashes, line, col, start) do
    close = String.duplicate("#", hashes)

    if String.starts_with?(rest, close) do
      rest2 = binary_part(rest, hashes, byte_size(rest) - hashes)
      {:ok, rest2, line, col + 1 + hashes}
    else
      scan_raw_string(rest, hashes, line, col + 1, start)
    end
  end

  defp scan_raw_string(<<"\r\n", rest::binary>>, hashes, line, _col, start) do
    scan_raw_string(rest, hashes, line + 1, 1, start)
  end

  defp scan_raw_string(<<"\n", rest::binary>>, hashes, line, _col, start) do
    scan_raw_string(rest, hashes, line + 1, 1, start)
  end

  defp scan_raw_string(<<_::utf8, rest::binary>>, hashes, line, col, start) do
    scan_raw_string(rest, hashes, line, col + 1, start)
  end

  # Disambiguate `'a'` (char literal) vs `'a` / `'static` / `'_` (lifetime).
  defp scan_tick(<<"\\", _rest::binary>> = src, line, col) do
    case scan_quoted(src, ?', line, col + 1, {line, col}, "char literal") do
      {:ok, raw, rest2, line2, col2} ->
        {:ok, {:char_lit, "'" <> raw <> "'", {line, col}}, rest2, line2, col2}

      {:error, _} = err ->
        err
    end
  end

  defp scan_tick(<<c::utf8, "'", rest::binary>>, line, col) when c != ?' and c != ?\n do
    {:ok, {:char_lit, "'" <> <<c::utf8>> <> "'", {line, col}}, rest, line, col + 3}
  end

  defp scan_tick(<<c, _rest::binary>> = src, line, col)
       when c in ?a..?z or c in ?A..?Z or c == ?_ do
    {word, rest2, len} = take_ident(src)
    {:ok, {:lifetime, "'" <> word, {line, col}}, rest2, line, col + 1 + len}
  end

  defp scan_tick(_src, line, col) do
    {:error, "#{line}:#{col}: malformed char literal or lifetime"}
  end

  # -- numbers ----------------------------------------------------------------

  defp scan_number(<<"0x", rest::binary>>, line, col),
    do: scan_radix(rest, 16, "hexadecimal", line, col, col + 2)

  defp scan_number(<<"0X", rest::binary>>, line, col),
    do: scan_radix(rest, 16, "hexadecimal", line, col, col + 2)

  defp scan_number(<<"0b", rest::binary>>, line, col),
    do: scan_radix(rest, 2, "binary", line, col, col + 2)

  defp scan_number(<<"0B", rest::binary>>, line, col),
    do: scan_radix(rest, 2, "binary", line, col, col + 2)

  defp scan_number(<<"0o", rest::binary>>, line, col),
    do: scan_radix(rest, 8, "octal", line, col, col + 2)

  defp scan_number(<<"0O", rest::binary>>, line, col),
    do: scan_radix(rest, 8, "octal", line, col, col + 2)

  defp scan_number(src, line, col) do
    {digits_raw, rest1, len1} = take_digits(src, 10)
    col1 = col + len1

    case rest1 do
      # Decimal point followed by a digit -> float literal (e.g. `1.5`, `0.0f64`)
      <<".", d, _::binary>> when d in ?0..?9 ->
        <<".", after_dot::binary>> = rest1
        {frac_raw, rest2, len2} = take_digits(after_dot, 10)
        {exp_raw, rest3, len3} = take_optional_exp(rest2)
        {suf_raw, rest4, len4} = take_optional_suffix(rest3)
        raw = digits_raw <> "." <> frac_raw <> exp_raw <> (suf_raw || "")
        {:ok, {:float_lit, raw, {line, col}}, rest4, col1 + 1 + len2 + len3 + len4}

      # Exponent without decimal point (e.g. `1e5`, `2E-3`) -> float literal
      <<e, _::binary>> when e in [?e, ?E] ->
        case take_optional_exp(rest1) do
          {"", _, _} ->
            # Not a valid exponent, treat as suffix (will fail cleanly as bad suffix)
            finish_int(digits_raw, 10, rest1, line, col, col1)

          {exp_raw, rest2, len2} ->
            {suf_raw, rest3, len3} = take_optional_suffix(rest2)
            raw = digits_raw <> exp_raw <> (suf_raw || "")
            {:ok, {:float_lit, raw, {line, col}}, rest3, col1 + len2 + len3}
        end

      _ ->
        finish_int(digits_raw, 10, rest1, line, col, col1)
    end
  end

  defp scan_radix(rest, base, label, line, start_col, col) do
    {digits_raw, rest1, len1} = take_digits(rest, base)
    cleaned = String.replace(digits_raw, "_", "")

    if cleaned == "" do
      {:error, "#{line}:#{start_col}: empty #{label} integer literal"}
    else
      finish_int(digits_raw, base, rest1, line, start_col, col + len1)
    end
  end

  defp finish_int(digits_raw, base, rest, line, start_col, col) do
    {suffix, rest2, suf_len} = take_optional_suffix(rest)
    cleaned = String.replace(digits_raw, "_", "")

    if suffix != nil and MapSet.member?(@float_suffixes, suffix) and base == 10 do
      {:ok, {:float_lit, digits_raw <> suffix, {line, start_col}}, rest2, col + suf_len}
    else
      case Integer.parse(cleaned, base) do
        {val, ""} ->
          {:ok, {:int_lit, val, suffix, {line, start_col}}, rest2, col + suf_len}

        _ ->
          {:error, "#{line}:#{start_col}: malformed integer literal #{inspect(digits_raw)}"}
      end
    end
  end

  defp take_digits(src, base), do: take_digits(src, base, [], 0)

  defp take_digits(<<c, rest::binary>>, base, acc, n) do
    if digit_in_base?(c, base) or c == ?_ do
      take_digits(rest, base, [c | acc], n + 1)
    else
      {acc |> Enum.reverse() |> List.to_string(), <<c, rest::binary>>, n}
    end
  end

  defp take_digits(<<>>, _base, acc, n) do
    {acc |> Enum.reverse() |> List.to_string(), <<>>, n}
  end

  defp digit_in_base?(c, 2), do: c in [?0, ?1]
  defp digit_in_base?(c, 8), do: c in ?0..?7
  defp digit_in_base?(c, 10), do: c in ?0..?9
  defp digit_in_base?(c, 16), do: c in ?0..?9 or c in ?a..?f or c in ?A..?F

  defp take_optional_exp(<<e, sign, d, _::binary>> = src)
       when e in [?e, ?E] and sign in [?+, ?-] and d in ?0..?9 do
    <<_, _, rest::binary>> = src
    {digits, rest2, len} = take_digits(rest, 10)
    {<<e, sign>> <> digits, rest2, 2 + len}
  end

  defp take_optional_exp(<<e, d, _::binary>> = src) when e in [?e, ?E] and d in ?0..?9 do
    <<_, rest::binary>> = src
    {digits, rest2, len} = take_digits(rest, 10)
    {<<e>> <> digits, rest2, 1 + len}
  end

  defp take_optional_exp(src), do: {"", src, 0}

  defp take_optional_suffix(<<c, _::binary>> = src) when c in ?a..?z or c in ?A..?Z or c == ?_ do
    {word, rest, len} = take_ident(src)
    {word, rest, len}
  end

  defp take_optional_suffix(src), do: {nil, src, 0}

  # -- identifiers ------------------------------------------------------------

  defp take_ident(src), do: take_ident(src, [], 0)

  defp take_ident(<<c, rest::binary>>, acc, n)
       when c in ?a..?z or c in ?A..?Z or c in ?0..?9 or c == ?_ do
    take_ident(rest, [c | acc], n + 1)
  end

  defp take_ident(rest, acc, n) do
    {acc |> Enum.reverse() |> List.to_string(), rest, n}
  end
end
