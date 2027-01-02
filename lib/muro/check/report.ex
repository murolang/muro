defmodule Muro.Check.Report do
  @moduledoc false

  alias Muro.Print

  @schema "muro.check/v1"
  @loc ~r/\A(?<file>.+?):(?<line>\d+):(?<col>\d+): (?<rest>.*)\z/s
  @hole ~r/(?<line>\d+):(?<col>\d+): unsolved hole/

  @doc "The document name. A later shape uses a new name."
  def schema, do: @schema

  @doc """
  One document for `surveys`, in the order given.

  Each survey is the map `Muro.Load.survey/2` returns, or the same
  shape for the built-in book (`path` nil, `src` nil). `version` is
  `Mix.Tasks.Muro.version/0`.
  """
  def document(surveys, version) when is_list(surveys) and is_binary(version) do
    %{
      "schema" => @schema,
      "version" => version,
      "files" => Enum.map(surveys, &file(&1, version))
    }
  end

  @doc "One JSON value and a trailing newline."
  def encode(doc) do
    JSON.encode!(doc) <> "\n"
  end

  defp file(survey, version) do
    {local, imported} = Muro.Doc.partition(survey.decls, survey.path)
    {defs, leftover} = definitions(survey, local)
    diags = diagnostics(survey) ++ leftover

    %{
      "path" => survey.given,
      "version" => version,
      "status" => file_status(survey.outcome, defs, diags),
      "diagnostics" => diags,
      "definitions" => defs,
      "docs" => imported
    }
  end

  defp file_status(outcome, defs, diags) do
    failed? =
      Enum.any?(defs, &(&1["status"] == "failed")) or
        Enum.any?(diags, &definite?(&1["text"]))

    unknown? =
      Enum.any?(defs, &(&1["status"] == "unknown")) or
        Enum.any?(diags, &(not definite?(&1["text"])))

    cond do
      failed? -> "failed"
      outcome == :refused and not unknown? -> "failed"
      unknown? or outcome == :refused -> "unknown"
      true -> "proved"
    end
  end

  defp definite?(text) do
    not (String.contains?(text, "out of fuel") or
           String.contains?(text, "unsolved hole") or
           states_bound_text?(text))
  end

  defp definitions(survey, local) do
    src = survey.src
    entry = survey.path
    {grouped, order} = group_failures(survey.failures, known_names(survey))
    names = MapSet.new(entry_decls(survey), &Map.get(&1, :name))

    {defs, used} =
      Enum.map_reduce(entry_decls(survey), MapSet.new(), fn decl, used ->
        name = Map.get(decl, :name)
        messages = messages_for(decl, Map.get(grouped, name, []), src, survey)
        {status, reason, messages} = judge(decl, messages, survey)
        parties = parties(decl, messages, survey)

        defn =
          %{
            "name" => name,
            "kind" => kind(decl),
            "status" => status,
            "range" => decl_range(decl, src, entry),
            "messages" => messages,
            "reason" => reason,
            "parties" => parties
          }
          |> put_present("doc", doc_text(local, name))
          |> put_present("equation", Muro.Doc.equation(decl, survey.decls))
          |> put_present("refutes", refutes(decl, status, survey))

        {defn, if(is_binary(name), do: MapSet.put(used, name), else: used)}
      end)

    # First-seen order is book order. Prelude failures therefore follow
    # the prelude source, not the alphabetical order of a map.
    leftover =
      order
      |> Enum.reject(fn name ->
        is_binary(name) and MapSet.member?(names, name) and MapSet.member?(used, name)
      end)
      |> Enum.flat_map(fn name ->
        Enum.map(Map.fetch!(grouped, name), &failure_diagnostic(name, &1, survey))
      end)

    {defs, leftover}
  end

  defp entry_decls(survey) do
    entry = survey.path

    survey.decls
    |> Enum.filter(fn decl ->
      Map.get(decl, :kind) not in [:import, :doc] and
        not Map.get(decl, :quotient_internal, false) and
        (entry == nil or Map.get(decl, :file) in [nil, entry])
    end)
    |> sort_source_order()
  end

  # `Muro.Load.supply/2` moves unsupplied `param` entries after other
  # declarations. Restore source order using the parser's byte extents
  # when every entry declaration carries one.
  defp sort_source_order(decls) do
    if Enum.all?(decls, &match?(%{extent: {a, _b}} when is_integer(a), &1)) do
      decls
      |> Enum.with_index()
      |> Enum.sort_by(fn {%{extent: {a, _b}}, idx} -> {a, idx} end)
      |> Enum.map(&elem(&1, 0))
    else
      decls
    end
  end

  defp doc_text(_local, name) when not is_binary(name), do: nil
  defp doc_text(local, name), do: Map.get(local, name)

  defp put_present(map, _key, nil), do: map
  defp put_present(map, key, value), do: Map.put(map, key, value)

  # The checker already withholds `proved` from an axiom dependence.
  # The line is consulted again so a later change to that rule cannot
  # mark a dependent proof as refuted.
  defp refutes(decl, "proved", survey) do
    if Muro.Doc.refuted?(Map.get(decl, :type)) and axiom_line(decl, survey) == nil, do: true
  end

  defp refutes(_decl, _status, _survey), do: nil

  defp kind(decl) do
    case Map.get(decl, :kind) do
      nil -> mode_kind(Map.get(decl, :mode))
      kind when is_atom(kind) -> Atom.to_string(kind)
      other -> to_string(other)
    end
  end

  defp mode_kind(:spec), do: "spec"
  defp mode_kind(:run), do: "run"
  defp mode_kind(:evidence), do: "evidence"
  defp mode_kind(other), do: to_string(other)

  defp judge(decl, messages, survey) do
    cond do
      not survey.checked ->
        {"unknown", "not checked", messages}

      fuel = Enum.find(messages, &fuel?/1) ->
        {"unknown", fuel["text"], messages}

      bound = Enum.find(messages, &states_bound?/1) ->
        {"unknown", bound["text"], messages}

      Enum.any?(messages, &hole?/1) ->
        {"unknown", "unsolved hole", messages}

      Enum.any?(messages, &(&1["severity"] == "error")) ->
        {"failed", nil, messages}

      Map.get(decl, :kind) == :axiom ->
        {"unknown", "axiom", messages}

      line = axiom_line(decl, survey) ->
        {"unknown", line, messages ++ [note(line, decl_range(decl, survey.src, survey.path))]}

      true ->
        {"proved", nil, messages}
    end
  end

  defp fuel?(message), do: String.contains?(message["text"], "out of fuel")
  defp states_bound?(message), do: states_bound_text?(message["text"])
  defp hole?(message), do: String.contains?(message["text"], "unsolved hole")

  defp states_bound_text?(text) when is_binary(text) do
    String.contains?(text, "reachable states; the search stopped")
  end

  defp states_bound_text?(_other), do: false

  defp axiom_line(decl, survey) do
    name = Map.get(decl, :name)

    Enum.find(survey.axioms, fn line ->
      String.starts_with?(line, "#{name}: depends on ")
    end)
  end

  defp note(text, range) do
    %{"severity" => "info", "text" => text, "range" => range}
  end

  defp messages_for(_decl, [], _src, _survey), do: []

  defp messages_for(decl, parsed, src, survey) do
    Enum.map(parsed, fn item ->
      range = message_range(item, src, survey, decl)

      %{
        "severity" => "error",
        "text" => item.text,
        "range" => range
      }
    end)
  end

  defp message_range(item, src, _survey, _decl) do
    cond do
      hole = hole_range(src, item.text) -> hole
      item.line != nil -> point(item.line, item.col)
      true -> nil
    end
  end

  # The hole message records the `?` token. Use that span when the
  # byte at the recorded position is `?`. Otherwise the caller keeps
  # the checker's point and leaves the end unset.
  defp hole_range(src, text) when is_binary(src) do
    case Regex.run(@hole, text) do
      [_, line, col] ->
        line = String.to_integer(line)
        col = String.to_integer(col)

        case Print.pos_to_byte(src, line, col) do
          off when is_integer(off) ->
            if off < byte_size(src) and binary_part(src, off, 1) == "?" do
              {eline, ecol} = Print.byte_to_pos(src, off + 1)

              %{
                "start" => %{"line" => line, "column" => col},
                "end" => %{"line" => eline, "column" => ecol}
              }
            else
              nil
            end

          _ ->
            nil
        end

      _ ->
        nil
    end
  end

  defp hole_range(_, _), do: nil

  defp parties(decl, messages, survey) do
    cond do
      Map.get(decl, :kind) == :meet and
          Enum.any?(messages, &String.contains?(&1["text"], "diverged")) ->
        [
          party(decl.left, "left", find_decl(survey, decl.left), survey),
          party(decl.right, "right", find_decl(survey, decl.right), survey)
        ]

      Map.get(decl, :kind) == :choreography ->
        case role_names(decl, messages) do
          [] -> nil
          names -> Enum.map(names, &role_party(&1, decl, survey))
        end

      true ->
        nil
    end
  end

  # Roles are the declaration's role list. A clause is that role, as one
  # identifier, followed by `: branches`. The scan takes the longest
  # identifier, so `al` is not read out of `al'ice`.
  defp role_names(decl, messages) do
    roles = MapSet.new(Map.get(decl, :roles, []))

    messages
    |> Enum.flat_map(fn message -> branch_roles(message["text"], roles) end)
    |> Enum.uniq()
  end

  defp branch_roles(text, roles) when is_binary(text) do
    scan_branch_roles(text, roles, [])
  end

  defp branch_roles(_, _), do: []

  defp scan_branch_roles(<<>>, _roles, acc), do: Enum.reverse(acc)

  defp scan_branch_roles(<<c, _::binary>> = text, roles, acc)
       when c in ?a..?z or c in ?A..?Z or c == ?_ do
    {name, rest} = take_ident(text)

    acc =
      if MapSet.member?(roles, name) and String.starts_with?(rest, ": branches") do
        [name | acc]
      else
        acc
      end

    scan_branch_roles(rest, roles, acc)
  end

  defp scan_branch_roles(<<_, rest::binary>>, roles, acc), do: scan_branch_roles(rest, roles, acc)

  defp role_party(name, decl, survey) do
    range =
      case role_extent(decl, name) do
        {a, b} -> byte_range(survey.src, a, b)
        _ -> nil
      end

    party(name, nil, nil, survey, range)
  end

  defp role_extent(decl, name) do
    Enum.find_value(Map.get(decl, :role_at, []), fn
      %{name: ^name, extent: extent} -> extent
      _ -> nil
    end)
  end

  defp party(name, side, decl, survey) do
    party(name, side, decl, survey, decl && decl_range(decl, survey.src, survey.path))
  end

  defp party(name, side, _decl, _survey, range) do
    %{"name" => name, "side" => side, "range" => range}
  end

  defp find_decl(survey, name) when is_binary(name) do
    Enum.find(survey.decls, &(Map.get(&1, :name) == name))
  end

  defp find_decl(_, _), do: nil

  defp decl_range(decl, src, entry) do
    if Map.get(decl, :file) in [nil, entry] do
      case Map.get(decl, :extent) do
        {a, b} -> byte_range(src, a, b)
        _ -> nil
      end
    else
      foreign_range(decl)
    end
  end

  defp foreign_range(decl) do
    case Map.get(decl, :extent) do
      {a, b} ->
        case foreign_source(Map.get(decl, :file)) do
          src when is_binary(src) -> byte_range(src, a, b)
          _ -> point_from_loc(decl)
        end

      _ ->
        point_from_loc(decl)
    end
  end

  defp foreign_source("std:" <> name) do
    case Muro.Std.source(name) do
      {:ok, bytes} -> bytes
      :error -> nil
    end
  end

  defp foreign_source("core-erlang:" <> name) do
    case Muro.CoreErlang.source(name) do
      {:ok, bytes} -> bytes
      :error -> nil
    end
  end

  defp foreign_source(path) when is_binary(path) do
    case File.read(path) do
      {:ok, bytes} -> bytes
      _ -> nil
    end
  end

  defp foreign_source(_), do: nil

  defp byte_range(src, a, b)
       when is_binary(src) and is_integer(a) and is_integer(b) and a >= 0 and b >= a and
              b <= byte_size(src) do
    {sl, sc} = Print.byte_to_pos(src, a)
    {el, ec} = Print.byte_to_pos(src, b)
    %{"start" => %{"line" => sl, "column" => sc}, "end" => %{"line" => el, "column" => ec}}
  end

  defp byte_range(_, _, _), do: nil

  defp point_from_loc(decl) do
    case Map.get(decl, :loc) do
      {line, col} when is_integer(line) and is_integer(col) -> point(line, col)
      {_file, line, col} when is_integer(line) and is_integer(col) -> point(line, col)
      _ -> nil
    end
  end

  defp point(line, col) do
    %{"start" => %{"line" => line, "column" => col}, "end" => nil}
  end

  defp diagnostics(survey) do
    case survey.error do
      nil -> []
      msg -> Enum.map(split_error(msg), &diagnostic(&1, survey))
    end
  end

  defp split_error(msg) do
    lines = String.split(msg, "\n")

    if lines != [] and Enum.all?(lines, &match?(%{file: file} when file != nil, parse_piece(&1))) do
      lines
    else
      String.split(msg, "\n\n")
    end
  end

  defp diagnostic(text, survey) when is_binary(text) do
    diagnostic(parse_piece(text), survey, nil)
  end

  defp diagnostic(item, survey, name) do
    path = diagnostic_path(item, survey)
    range = diagnostic_range(item, survey, path, name)

    %{
      "severity" => "error",
      "text" => item.text,
      "range" => range,
      "path" => path
    }
  end

  # A prelude failure is stamped with the entry path by the checker,
  # at the prelude's own line. That line is not a position in the
  # entry file. The range is the prelude declaration's extent.
  defp failure_diagnostic(name, item, survey) do
    # A doc refusal names the documented definition. That name may be a
    # prelude definition, or a definition in another file. The point in
    # the message is the clause, so the prelude extent is the wrong span.
    if doc_refusal?(item.text) do
      diagnostic(item, survey, nil)
    else
      case prelude_decl(name) do
        nil ->
          diagnostic(item, survey, name)

        decl ->
          %{
            "severity" => "error",
            "text" => item.text,
            "range" => prelude_range(decl),
            "path" => "prelude"
          }
      end
    end
  end

  defp doc_refusal?(text) when is_binary(text) do
    String.starts_with?(text, "doc ") and
      (String.ends_with?(text, ": not a definition in scope") or
         String.ends_with?(text, ": this name already has a doc"))
  end

  defp doc_refusal?(_), do: false

  defp prelude_decl(name) when is_binary(name) do
    Enum.find(Muro.Prelude.book(), &(Map.get(&1, :name) == name))
  end

  defp prelude_decl(_), do: nil

  defp prelude_range(decl) do
    case Map.get(decl, :extent) do
      {a, b} -> byte_range(Muro.Prelude.source(), a, b)
      _ -> point_from_loc(decl)
    end
  end

  defp diagnostic_path(item, survey) do
    cond do
      item.file in [nil, survey.display, survey.given] -> nil
      true -> item.file
    end
  end

  defp diagnostic_range(item, _survey, nil, _name) do
    if item.line, do: point(item.line, item.col), else: nil
  end

  defp diagnostic_range(item, survey, path, name) do
    case foreign_decl(survey, path, item, name) do
      nil ->
        if item.line, do: point(item.line, item.col), else: nil

      decl ->
        case foreign_range(decl) do
          %{"end" => %{"line" => _, "column" => _}} = range -> range
          _ -> if item.line, do: point(item.line, item.col), else: nil
        end
    end
  end

  defp foreign_decl(survey, path, item, name) do
    name = if is_binary(name), do: name, else: name_of(item.text, names_at(survey, path))

    if is_binary(name) do
      Enum.find(survey.decls, fn decl ->
        Map.get(decl, :name) == name and display_file(decl) == path
      end)
    else
      nil
    end
  end

  defp names_at(survey, path) do
    for decl <- survey.decls,
        name = Map.get(decl, :name),
        is_binary(name) and display_file(decl) == path,
        into: MapSet.new(),
        do: name
  end

  defp display_file(decl) do
    case Map.get(decl, :loc) do
      {file, _line, _col} when is_binary(file) -> file
      _ -> nil
    end
  end

  # `item.name` is the declaration. A message is parsed only when the
  # checker did not record one. That parse takes one identifier by the
  # same grammar as `Muro.Parser`, and keeps it only when the whole
  # identifier is a known declaration name.
  defp group_failures(items, known) do
    {order, grouped} =
      Enum.reduce(items, {[], %{}}, fn item, acc ->
        pieces = if item.name == nil, do: String.split(item.message, "\n\n"), else: [item.message]

        Enum.reduce(pieces, acc, fn piece, {order, grouped} ->
          parsed = parse_piece(piece)
          name = if is_binary(item.name), do: item.name, else: name_of(parsed.text, known)
          order = if Map.has_key?(grouped, name), do: order, else: [name | order]
          grouped = Map.update(grouped, name, [parsed], &(&1 ++ [parsed]))
          {order, grouped}
        end)
      end)

    {grouped, Enum.reverse(order)}
  end

  defp known_names(survey) do
    decl_names =
      for decl <- survey.decls, name = Map.get(decl, :name), is_binary(name), do: name

    pre_names =
      for decl <- Muro.Prelude.book(), name = Map.get(decl, :name), is_binary(name), do: name

    MapSet.new(decl_names ++ pre_names)
  end

  defp parse_piece(text) do
    case Regex.run(@loc, text) do
      [_, file, line, col, rest] ->
        %{
          file: file,
          line: String.to_integer(line),
          col: String.to_integer(col),
          text: rest
        }

      _ ->
        %{file: nil, line: nil, col: nil, text: text}
    end
  end

  defp name_of(text, known) when is_binary(text) do
    case leading_ident(text) do
      name when is_binary(name) -> if MapSet.member?(known, name), do: name, else: nil
      _ -> nil
    end
  end

  defp name_of(_, _), do: nil

  # The parser's identifier: a letter or `_`, then letters, digits, `_`,
  # `-`, and `'`. The match is the longest such run.
  defp leading_ident(<<c, _::binary>> = text) when c in ?a..?z or c in ?A..?Z or c == ?_ do
    {name, _} = take_ident(text)
    name
  end

  defp leading_ident(_), do: nil

  defp take_ident(text), do: take_ident(text, "")

  defp take_ident(<<c, rest::binary>>, acc)
       when c in ?a..?z or c in ?A..?Z or c in ?0..?9 or c == ?_ or c == ?- or c == ?' do
    take_ident(rest, acc <> <<c>>)
  end

  defp take_ident(rest, acc), do: {acc, rest}
end
