defmodule Muro.Emit.Lean.Idents.Source do
  @moduledoc false

  # Lean text the emitter writes: `.lean` sources in this directory, and
  # Lean string literals in the sibling `.ex` files (moduledocs skipped).
  # Session, choreography, and family wrappers are included when present.

  @leanish ~r/(:=|theorem|inductive|structure|namespace|set_option|deriving|example|by rfl|if not|\bdef |\bmatch |\bfun )/

  def read(path) do
    cond do
      String.ends_with?(path, ".lean") -> File.read!(path)
      String.ends_with?(path, ".ex") -> from_ex(File.read!(path))
      true -> ""
    end
  end

  defp from_ex(src) do
    case Code.string_to_quoted(src, existing: :keep, columns: false) do
      {:ok, ast} ->
        ast =
          Macro.prewalk(ast, fn
            {:@, _, [{name, _, _}]} when name in [:moduledoc, :doc, :typedoc] ->
              :ok

            other ->
              other
          end)

        {_, acc} = Macro.prewalk(ast, [], &take/2)
        acc |> Enum.reverse() |> Enum.join("\n")

      {:error, _} ->
        ""
    end
  end

  # Replace the node so child fragments are not collected again.
  # A leftover `fun (` without its `=>` would swallow later patterns.
  defp take({:<<>>, _, parts}, acc) do
    text = flatten(parts)
    if leanish?(text), do: {:ok, [text | acc]}, else: {:ok, acc}
  end

  defp take(bin, acc) when is_binary(bin) do
    if leanish?(bin), do: {bin, [bin | acc]}, else: {bin, acc}
  end

  defp take(other, acc), do: {other, acc}

  defp flatten(parts) do
    Enum.map_join(parts, fn
      bin when is_binary(bin) -> bin
      _ -> " "
    end)
  end

  defp leanish?(text), do: Regex.match?(@leanish, text)

  def paths do
    __DIR__
    |> Path.join("lean*")
    |> Path.wildcard()
    |> Enum.reject(&String.ends_with?(&1, "lean_idents.ex"))
    |> Enum.sort()
  end

  def hash(paths) do
    paths
    |> Enum.map_join(<<?\n>>, fn path ->
      path <> <<?\t>> <> Base.encode16(:crypto.hash(:sha256, File.read!(path)))
    end)
    |> then(&:crypto.hash(:sha256, &1))
  end
end

defmodule Muro.Emit.Lean.Idents do
  @moduledoc false

  # Bare identifiers in Lean text, and the names a template itself binds
  # or defines. `external/1` is the Lean environment names a template
  # refers to, which the emitter must reserve or qualify.

  alias Muro.Emit.Lean.{Name, Runtime}
  alias Muro.Emit.Lean.Idents.Source

  @source_paths Source.paths()
  @sources_hash Source.hash(@source_paths)

  for path <- @source_paths, do: @external_resource(path)

  @fragments Enum.map_join(@source_paths, "\n", &Source.read/1)

  @ident ~r/\A(?:\p{L}|_)(?:\p{L}|\p{N}|_|')*/u
  @guillemet ~r/\A«[^»]*»/u

  @header_kw ~w(def class inductive structure theorem)
  @top_kw ~w(def class inductive structure theorem namespace instance end deriving mutual)

  @doc false
  def emitter_source, do: Runtime.templates() <> <<?\n>> <> @fragments

  @doc false
  # Mix only watches this file and `@external_resource` paths that existed
  # at the last compile. A new `lean*` file, or a change we hashed, must
  # rebuild the reserved set.
  def __mix_recompile__? do
    paths = Source.paths()
    paths != @source_paths or Source.hash(paths) != @sources_hash
  end

  @doc false
  # Bare identifiers that are not keywords, not bound in `text`, and not
  # a helper `text` itself defines.
  def external(text) when is_binary(text) do
    defined = MapSet.new(bound(text) ++ Name.keywords() ++ Runtime.names())

    text
    |> bare()
    |> Enum.reject(&MapSet.member?(defined, &1))
    |> Enum.uniq()
    |> Enum.sort()
  end

  @doc false
  def bare(text) when is_binary(text) do
    text
    |> tokens()
    |> Enum.flat_map(fn
      {:ident, name, false} -> [name]
      _ -> []
    end)
  end

  @doc false
  def bound(text) when is_binary(text) do
    text
    |> tokens()
    |> collect_bound([])
    |> Enum.uniq()
  end

  # -- tokenize --------------------------------------------------------------

  # `{:ident, name, qualified?}` is qualified when the ident is
  # immediately preceded by `.`.
  defp tokens(text), do: tokens(text, false, [])

  defp tokens(<<>>, _dot, acc), do: Enum.reverse(acc)

  defp tokens(<<"--", rest::binary>>, _dot, acc) do
    tokens(drop_line(rest), false, acc)
  end

  defp tokens(<<"/-", rest::binary>>, _dot, acc) do
    tokens(drop_block(rest, 1), false, acc)
  end

  defp tokens(<<"\"", rest::binary>>, _dot, acc) do
    tokens(drop_string(rest), false, acc)
  end

  defp tokens(<<".", rest::binary>>, _dot, acc) do
    tokens(rest, true, [{:dot, true} | acc])
  end

  # Type and term arrows end a binder scan. These are not in the ASCII
  # symbol set below, so they must be matched here: otherwise `→` is
  # skipped as a codepoint and `| some_2 : Nat → Wrap` binds `Nat` and
  # `Wrap`.
  defp tokens(<<"→", rest::binary>>, _dot, acc) do
    tokens(rest, false, [{:sym, :arrow} | acc])
  end

  defp tokens(<<"↦", rest::binary>>, _dot, acc) do
    tokens(rest, false, [{:sym, :arrow} | acc])
  end

  defp tokens(<<"->", rest::binary>>, _dot, acc) do
    tokens(rest, false, [{:sym, :arrow} | acc])
  end

  defp tokens(<<"⟨", rest::binary>>, _dot, acc) do
    tokens(rest, false, [{:sym, :langle} | acc])
  end

  defp tokens(<<"⟩", rest::binary>>, _dot, acc) do
    tokens(rest, false, [{:sym, :rangle} | acc])
  end

  defp tokens(<<"«", _::binary>> = text, dot, acc) do
    case Regex.run(@guillemet, text) do
      [tok] ->
        raw = tok |> String.trim_leading("«") |> String.trim_trailing("»")
        tokens(drop_bytes(text, byte_size(tok)), false, [{:ident, raw, dot} | acc])

      _ ->
        tokens(drop_bytes(text, 1), false, acc)
    end
  end

  defp tokens(<<c, rest::binary>> = text, dot, acc) do
    cond do
      ident_start?(c) or utf8_letter?(text) ->
        case Regex.run(@ident, text) do
          [tok] ->
            tokens(drop_bytes(text, byte_size(tok)), false, [{:ident, tok, dot} | acc])

          _ ->
            tokens(rest, false, acc)
        end

      c in [?(, ?), ?[, ?], ?{, ?}, ?:, ?,, ?;, ?|, ?=, ?!, ?<, ?>, ?*] ->
        {sym, rest} = take_sym(text)
        tokens(rest, false, [sym | acc])

      true ->
        # Skip a whole codepoint. Stepping one byte would leave a
        # broken UTF-8 tail after `⟨` or a similar operator. Arrows
        # are tokenized above, not skipped here.
        case text do
          <<_::utf8, rest::binary>> -> tokens(rest, false, acc)
          <<_, rest::binary>> -> tokens(rest, false, acc)
        end
    end
  end

  defp drop_bytes(text, n), do: binary_part(text, n, byte_size(text) - n)

  defp ident_start?(c), do: (c >= ?A and c <= ?Z) or (c >= ?a and c <= ?z) or c == ?_

  defp utf8_letter?(<<c, _::binary>>) when c < 128, do: false
  defp utf8_letter?(text), do: Regex.match?(~r/\A\p{L}/u, text)

  defp take_sym(<<":=", rest::binary>>), do: {{:sym, :assign}, rest}
  # Longest first: `::` is list cons, not a type annotation.
  defp take_sym(<<"::", rest::binary>>), do: {{:sym, :cons}, rest}
  defp take_sym(<<"=>", rest::binary>>), do: {{:sym, :arrow}, rest}
  # Longest first: `|||` must not become `||` plus a pattern `|`.
  defp take_sym(<<"|||", rest::binary>>), do: {{:sym, :other}, rest}
  defp take_sym(<<"<|>", rest::binary>>), do: {{:sym, :other}, rest}
  defp take_sym(<<"|>.", rest::binary>>), do: {{:sym, :other}, rest}
  defp take_sym(<<"||", rest::binary>>), do: {{:sym, :other}, rest}
  defp take_sym(<<"|>", rest::binary>>), do: {{:sym, :other}, rest}
  defp take_sym(<<"<|", rest::binary>>), do: {{:sym, :other}, rest}
  defp take_sym(<<"&&", rest::binary>>), do: {{:sym, :other}, rest}
  defp take_sym(<<"==", rest::binary>>), do: {{:sym, :other}, rest}
  defp take_sym(<<"!=", rest::binary>>), do: {{:sym, :other}, rest}
  defp take_sym(<<"<=", rest::binary>>), do: {{:sym, :other}, rest}
  defp take_sym(<<">=", rest::binary>>), do: {{:sym, :other}, rest}
  defp take_sym(<<":", rest::binary>>), do: {{:sym, :colon}, rest}
  defp take_sym(<<"(", rest::binary>>), do: {{:sym, :lpar}, rest}
  defp take_sym(<<")", rest::binary>>), do: {{:sym, :rpar}, rest}
  defp take_sym(<<"{", rest::binary>>), do: {{:sym, :lcurly}, rest}
  defp take_sym(<<"}", rest::binary>>), do: {{:sym, :rcurly}, rest}
  defp take_sym(<<"[", rest::binary>>), do: {{:sym, :lsquare}, rest}
  defp take_sym(<<"]", rest::binary>>), do: {{:sym, :rsquare}, rest}
  defp take_sym(<<",", rest::binary>>), do: {{:sym, :comma}, rest}
  defp take_sym(<<";", rest::binary>>), do: {{:sym, :semi}, rest}
  defp take_sym(<<"|", rest::binary>>), do: {{:sym, :bar}, rest}
  defp take_sym(<<_, rest::binary>>), do: {{:sym, :other}, rest}

  defp drop_line(<<"\n", rest::binary>>), do: rest
  defp drop_line(<<>>), do: <<>>
  defp drop_line(<<_::utf8, rest::binary>>), do: drop_line(rest)

  defp drop_block(<<>>, _n), do: <<>>
  defp drop_block(<<"/-", rest::binary>>, n), do: drop_block(rest, n + 1)
  defp drop_block(<<"-/", rest::binary>>, 1), do: rest
  defp drop_block(<<"-/", rest::binary>>, n), do: drop_block(rest, n - 1)
  defp drop_block(<<_::utf8, rest::binary>>, n), do: drop_block(rest, n)

  defp drop_string(<<>>), do: <<>>
  defp drop_string(<<"\\\\", rest::binary>>), do: drop_string(rest)
  defp drop_string(<<"\\\"", rest::binary>>), do: drop_string(rest)
  defp drop_string(<<"\"", rest::binary>>), do: rest
  defp drop_string(<<_::utf8, rest::binary>>), do: drop_string(rest)

  # -- binders and definitions ----------------------------------------------

  defp collect_bound([], acc), do: acc

  # A name interpolated out of a template flattens to a space
  # (`namespace  \nstructure …`). The next token is then the following
  # declaration, not the namespace name.
  defp collect_bound([{:ident, "namespace", false} | rest], acc) do
    case rest do
      [{:ident, name, false} | rest] when name not in @top_kw ->
        collect_bound(rest, [name | acc])

      _ ->
        collect_bound(rest, acc)
    end
  end

  defp collect_bound([{:ident, kw, false} | rest], acc) when kw in @header_kw do
    # A name interpolated out of a Lean template flattens to a space
    # (`def  (st : _)`, `structure  where`). Still collect parameters
    # and fields, as for an anonymous `instance`. `where` after a
    # missing name is the field section, not the declaration name.
    case rest do
      [{:ident, "where", false} | _] = rest
      when kw in ~w(class structure inductive) ->
        {names, rest} = take_header(rest, kw, [])
        collect_bound(rest, names ++ acc)

      [{:ident, name, false} | rest] ->
        {names, rest} = take_header(rest, kw, [])
        collect_bound(rest, [name | names ++ acc])

      _ ->
        {names, rest} = take_header(rest, kw, [])
        collect_bound(rest, names ++ acc)
    end
  end

  defp collect_bound([{:ident, "instance", false} | rest], acc) do
    case rest do
      [{:ident, name, false} | rest] ->
        {names, rest} = take_header(rest, "instance", [])
        collect_bound(rest, [name | names ++ acc])

      _ ->
        {names, rest} = take_header(rest, "instance", [])
        collect_bound(rest, names ++ acc)
    end
  end

  defp collect_bound([{:ident, "let", false} | rest], acc) do
    {names, rest} = take_let_binders(rest)
    collect_bound(rest, names ++ acc)
  end

  defp collect_bound([{:ident, "fun", false} | rest], acc) do
    {names, rest} = take_fun_binders(rest, [])
    collect_bound(rest, names ++ acc)
  end

  defp collect_bound([{:sym, :bar} | rest], acc) do
    {names, rest} = take_pattern_binders(rest, [])
    collect_bound(rest, names ++ acc)
  end

  defp collect_bound([_ | rest], acc), do: collect_bound(rest, acc)

  # Binders last until the type `:`. Parentheses in the type are not
  # binders (`theorem t : f ((255 : Nat)) := rfl`).
  defp take_header([{:sym, :colon} | rest], kw, acc), do: take_type(rest, kw, acc)
  defp take_header([{:sym, :assign} | rest], _kw, acc), do: {acc, rest}

  defp take_header([{:ident, "where", false} | rest], kw, acc)
       when kw in ~w(class structure inductive) do
    take_fields(rest, acc)
  end

  defp take_header([{:ident, "where", false} | rest], _kw, acc), do: {acc, rest}

  defp take_header([{:sym, :lcurly} | rest], kw, acc) do
    {names, rest} = binders_in(rest, :rcurly)
    take_header(rest, kw, names ++ acc)
  end

  defp take_header([{:sym, :lpar} | rest], kw, acc) do
    {names, rest} = binders_in(rest, :rpar)
    take_header(rest, kw, names ++ acc)
  end

  defp take_header([{:sym, :lsquare} | rest], kw, acc) do
    {_skipped, rest} = skip_to(rest, :rsquare, 0)
    take_header(rest, kw, acc)
  end

  # Equation-style defs (`def f : α → α` then `| x =>`) have no `:=`.
  # Stop so a later `def` is not swallowed.
  defp take_header([{:ident, kw, false} | _] = rest, _kw, acc) when kw in @top_kw,
    do: {acc, rest}

  defp take_header([{:sym, :bar} | _] = rest, _kw, acc), do: {acc, rest}

  defp take_header([], _kw, acc), do: {acc, []}
  defp take_header([_ | rest], kw, acc), do: take_header(rest, kw, acc)

  defp take_type([{:sym, :assign} | rest], _kw, acc), do: {acc, rest}

  defp take_type([{:ident, "where", false} | rest], kw, acc)
       when kw in ~w(class structure inductive) do
    take_fields(rest, acc)
  end

  defp take_type([{:ident, "where", false} | rest], _kw, acc), do: {acc, rest}

  defp take_type([{:ident, kw, false} | _] = rest, _kw, acc) when kw in @top_kw,
    do: {acc, rest}

  defp take_type([{:sym, :bar} | _] = rest, _kw, acc), do: {acc, rest}
  defp take_type([], _kw, acc), do: {acc, []}
  defp take_type([_ | rest], kw, acc), do: take_type(rest, kw, acc)

  defp binders_in(tokens, stop) do
    {names, rest, at} = idents_until_colon(tokens, stop, [])

    # A typed telescope (`(lab : PlanMsg)`) skips the type until `stop`.
    # An untyped group (`(.msg PlanRole.release …)`) already stopped at
    # `stop`; searching for another one would swallow the rest of the
    # file, including later `theorem` names.
    case at do
      :colon -> {names, skip_after_type(rest, stop)}
      _ -> {names, rest}
    end
  end

  defp idents_until_colon([{:sym, :colon} | rest], _stop, acc), do: {acc, rest, :colon}
  defp idents_until_colon([{:sym, stop} | rest], stop, acc), do: {acc, rest, :stop}

  # `Tree.node` or `PlanRole.a`: the prefix is not a binder.
  defp idents_until_colon([{:ident, _, false}, {:dot, _} | _] = tokens, stop, acc) do
    idents_until_colon(skip_path(tokens), stop, acc)
  end

  defp idents_until_colon([{:ident, name, false} | rest], stop, acc),
    do: idents_until_colon(rest, stop, [name | acc])

  defp idents_until_colon([], _stop, acc), do: {acc, [], :eof}
  defp idents_until_colon([_ | rest], stop, acc), do: idents_until_colon(rest, stop, acc)

  # Drop a dotted path `Tree.node` or `PlanRole.a.b`, including the
  # prefix and every segment after a dot.
  defp skip_path([{:ident, _, _}, {:dot, _} | rest]), do: skip_path(rest)
  defp skip_path([{:ident, _, _} | rest]), do: rest
  defp skip_path(rest), do: rest

  defp skip_after_type(tokens, stop), do: elem(skip_to(tokens, stop, 0), 1)

  defp skip_to([], _stop, _depth), do: {[], []}
  defp skip_to([{:sym, stop} | rest], stop, 0), do: {[], rest}

  defp skip_to([{:sym, open} | rest], stop, depth)
       when open in [:lpar, :lcurly, :lsquare, :langle] do
    skip_to(rest, stop, depth + 1)
  end

  defp skip_to([{:sym, close} | rest], stop, depth)
       when close in [:rpar, :rcurly, :rsquare, :rangle] and depth > 0 do
    skip_to(rest, stop, depth - 1)
  end

  defp skip_to([_ | rest], stop, depth), do: skip_to(rest, stop, depth)

  defp take_fields([{:ident, kw, false} | _] = rest, acc) when kw in @top_kw,
    do: {acc, rest}

  defp take_fields([{:ident, name, false}, {:sym, :colon} | rest], acc) do
    take_fields(skip_type(rest), [name | acc])
  end

  defp take_fields(tokens, acc), do: {acc, tokens}

  defp skip_type([{:ident, kw, false} | _] = rest) when kw in @top_kw, do: rest
  defp skip_type([{:ident, _, false}, {:sym, :colon} | _] = rest), do: rest
  defp skip_type([]), do: []
  defp skip_type([_ | rest]), do: skip_type(rest)

  defp take_let_binders([{:ident, "rec", false} | rest]), do: take_let_binders(rest)

  defp take_let_binders([{:ident, name, false} | rest]), do: {[name], rest}

  # Destructuring: `let (p2, rest) :=`, `let {x, y} :=`, `let ⟨x, y⟩ :=`.
  defp take_let_binders([{:sym, :lpar} | rest]) do
    {names, rest} = binders_in(rest, :rpar)
    {names, skip_to_assign(rest)}
  end

  defp take_let_binders([{:sym, :lcurly} | rest]) do
    {names, rest} = binders_in(rest, :rcurly)
    {names, skip_to_assign(rest)}
  end

  defp take_let_binders([{:sym, :langle} | rest]) do
    {names, rest} = binders_in(rest, :rangle)
    {names, skip_to_assign(rest)}
  end

  defp take_let_binders(rest), do: {[], rest}

  defp skip_to_assign([{:sym, :assign} | rest]), do: rest
  defp skip_to_assign([]), do: []
  defp skip_to_assign([_ | rest]), do: skip_to_assign(rest)

  defp take_fun_binders([{:sym, :arrow} | rest], acc), do: {acc, rest}

  # A type annotation is not a binder (`fun x : Nat → …`).
  defp take_fun_binders([{:sym, :colon} | rest], acc), do: {acc, rest}

  defp take_fun_binders([{:ident, kw, false} | _] = rest, acc) when kw in @top_kw,
    do: {acc, rest}

  defp take_fun_binders([{:ident, _, false}, {:dot, _} | _] = tokens, acc) do
    take_fun_binders(skip_path(tokens), acc)
  end

  defp take_fun_binders([{:ident, name, false} | rest], acc) do
    take_fun_binders(rest, [name | acc])
  end

  defp take_fun_binders([{:sym, :lpar} | rest], acc) do
    {names, rest} = binders_in(rest, :rpar)
    take_fun_binders(rest, names ++ acc)
  end

  defp take_fun_binders([{:sym, :lcurly} | rest], acc) do
    {names, rest} = binders_in(rest, :rcurly)
    take_fun_binders(rest, names ++ acc)
  end

  defp take_fun_binders([{:sym, :langle} | rest], acc) do
    {names, rest} = binders_in(rest, :rangle)
    take_fun_binders(rest, names ++ acc)
  end

  defp take_fun_binders([], acc), do: {acc, []}
  defp take_fun_binders([_ | rest], acc), do: take_fun_binders(rest, acc)

  defp take_pattern_binders([{:sym, :arrow} | rest], acc), do: {acc, rest}

  defp take_pattern_binders([{:sym, :bar} | _] = rest, acc), do: {acc, rest}

  defp take_pattern_binders([{:ident, kw, false} | _] = rest, acc) when kw in @top_kw,
    do: {acc, rest}

  # Parenthesized telescopes (`| msg (fr to : PlanRole) (lab : PlanMsg)`).
  # Binders sit before the colon; the type is skipped.
  defp take_pattern_binders([{:sym, :lpar} | rest], acc) do
    {names, rest} = binders_in(rest, :rpar)
    take_pattern_binders(rest, names ++ acc)
  end

  defp take_pattern_binders([{:sym, :lcurly} | rest], acc) do
    {names, rest} = binders_in(rest, :rcurly)
    take_pattern_binders(rest, names ++ acc)
  end

  defp take_pattern_binders([{:sym, :langle} | rest], acc) do
    {names, rest} = binders_in(rest, :rangle)
    take_pattern_binders(rest, names ++ acc)
  end

  # A top-level type is not a binder (`| some_2 : Nat → Wrap`).
  defp take_pattern_binders([{:sym, :colon} | rest], acc), do: {acc, rest}

  # `Tree.node l r`: skip the path, then bind `l` and `r`.
  defp take_pattern_binders([{:ident, _, false}, {:dot, _} | _] = tokens, acc) do
    take_pattern_binders(skip_path(tokens), acc)
  end

  defp take_pattern_binders([{:ident, name, false} | rest], acc),
    do: take_pattern_binders(rest, [name | acc])

  defp take_pattern_binders([], acc), do: {acc, []}
  defp take_pattern_binders([_ | rest], acc), do: take_pattern_binders(rest, acc)
end
