defmodule Muro.Lsp.Diagnostics do
  @moduledoc false

  alias Muro.{Check, Lexer, Prelude, Print}
  alias Muro.Lsp.{Position, StdFiles, Uri}

  @loc ~r/\A(?<file>.+?):(?<line>\d+):(?<col>\d+): (?<rest>.*)\z/s
  @hole ~r/(?<line>\d+):(?<col>\d+): unsolved hole/
  @inner_loc ~r/(?:^|:\s+)(?<line>\d+):(?<col>\d+): /

  @severity_error 1
  @severity_warning 2

  @doc """
  Build LSP diagnostics and side tables (holes, refusals by declaration)
  from a `Muro.Load.survey/2` report.

  Matches `Muro.Load.diagnose/2` and `muro check`: every failing
  declaration, parse error, import error, duplicate name, and unsupplied
  param is reported. `out of fuel` is emitted with warning severity and
  code `"out-of-fuel"` so editors treat it as distinct from a type error.
  """
  def build(survey, opts \\ []) when is_map(survey) do
    encoding = Keyword.get(opts, :encoding, :utf16)
    sources = Keyword.get(opts, :sources, %{})
    workspace_root = Keyword.get(opts, :workspace_root)
    uri = Keyword.get(opts, :uri) || Uri.path_to_uri(survey.path)

    ctx = %{
      survey: survey,
      src: survey.src || "",
      uri: uri,
      encoding: encoding,
      sources: sources,
      workspace_root: workspace_root,
      own_decls: own_decls(survey),
      own_all: own_all(survey),
      imports: scan_imports(survey.src || "")
    }

    error_entries = error_diagnostics(ctx)
    failure_entries = failure_diagnostics(ctx)
    all_entries = error_entries ++ failure_entries

    diagnostics = Enum.map(all_entries, & &1.diagnostic)
    holes = for %{hole: hole} when not is_nil(hole) <- all_entries, do: hole

    refusals =
      all_entries
      |> Enum.filter(&is_binary(&1.decl_name))
      |> Enum.group_by(& &1.decl_name, fn entry ->
        %{
          text: entry.text,
          code: entry.code,
          severity: entry.diagnostic["severity"],
          explanation: explain_refusal(entry.text),
          range: entry.diagnostic["range"]
        }
      end)

    %{diagnostics: diagnostics, holes: holes, refusals: refusals}
  end

  @doc "Return a concise explanation for a checker refusal message, or nil."
  def explain_refusal(text) when is_binary(text) do
    cond do
      Check.out_of_fuel?(text) ->
        "The checker stopped reducing at its fuel bound. This is not a type error and not acceptance. Raise --fuel and check again."

      String.contains?(text, "unsolved hole") ->
        "An open hole (?) must be filled before the book is accepted."

      String.contains?(text, "a run depends on") ->
        "A run definition cannot depend on an axiom, directly or transitively."

      String.contains?(text, "cannot convert") ->
        "The inferred type or value did not convert with the expected type."

      mode_wall_error?(text) ->
        "Violates the mode wall: spec cannot enter evidence or run, and evidence cannot enter run."

      termination_error?(text) ->
        "Termination or productivity check failed. Note: reusing an affine variable inside a recursive def can also trigger a descent error; check if a binder needs +."

      linearity_error?(text) ->
        "Quantity or linearity check failed: affine binders may be used at most once, linear (%1) binders must be used once, and reusable binders need +."

      String.contains?(text, "diverged") ->
        "The two conforming processes in this meeting do not match step for step."

      String.contains?(text, ": branches") ->
        "A role in this choreography cannot distinguish which branch was chosen."

      String.contains?(text, "duplicate name") ->
        "Two declarations in scope share the same name."

      String.contains?(text, "is supplied by a file that imports this one") ->
        "This param must be supplied by an importing book with a matching declaration and mode."

      true ->
        nil
    end
  end

  def explain_refusal(_), do: nil

  # -- survey.error ----------------------------------------------------------

  defp error_diagnostics(%{survey: %{error: nil}}), do: []

  defp error_diagnostics(%{survey: %{error: msg}} = ctx) when is_binary(msg) do
    pieces = split_error(msg)
    parsed = Enum.map(pieces, &parse_piece/1)

    parsed
    |> Enum.with_index()
    |> Enum.map(fn {item, idx} ->
      related = duplicate_related(item, parsed, idx, ctx)
      entry_from_piece(item, nil, :error, related, ctx)
    end)
  end

  defp duplicate_related(%{text: "duplicate name " <> _ = text}, all, idx, ctx) do
    all
    |> Enum.with_index()
    |> Enum.flat_map(fn
      {other, other_idx} when other_idx != idx and other.text == text ->
        case piece_location(other, ctx) do
          nil -> []
          loc -> [%{"location" => loc, "message" => "conflicting declaration"}]
        end

      _ ->
        []
    end)
  end

  defp duplicate_related(_, _, _, _), do: []

  # -- survey.failures -------------------------------------------------------

  defp failure_diagnostics(%{survey: %{failures: []}}), do: []

  defp failure_diagnostics(%{survey: %{failures: items}} = ctx) do
    expanded =
      Enum.flat_map(items, fn item ->
        pieces = if item.name == nil, do: String.split(item.message, "\n\n"), else: [item.message]

        Enum.map(pieces, fn piece ->
          parsed = parse_piece(piece)
          %{name: item.name, kind: item.kind, parsed: parsed}
        end)
      end)

    expanded
    |> Enum.with_index()
    |> Enum.map(fn {item, idx} ->
      extra_related = duplicate_doc_related(item, expanded, idx, ctx)
      entry_from_failure(item, extra_related, ctx)
    end)
  end

  defp duplicate_doc_related(%{kind: :doc, name: name, parsed: %{text: text}}, all, idx, ctx)
       when is_binary(name) do
    if String.ends_with?(text, ": this name already has a doc") do
      all
      |> Enum.with_index()
      |> Enum.flat_map(fn
        {%{kind: :doc, name: ^name, parsed: other}, other_idx} when other_idx != idx ->
          case piece_location(other, ctx) do
            nil -> []
            loc -> [%{"location" => loc, "message" => "other doc clause for #{name}"}]
          end

        _ ->
          []
      end)
    else
      []
    end
  end

  defp duplicate_doc_related(_, _, _, _), do: []

  defp entry_from_failure(%{name: name, kind: kind, parsed: parsed}, extra_related, ctx) do
    cond do
      prelude_failure?(name, parsed, ctx) ->
        prelude_entry(name, parsed, ctx)

      foreign_piece?(parsed, ctx) ->
        foreign_entry(name, parsed, extra_related, ctx)

      true ->
        local_failure_entry(name, kind, parsed, extra_related, ctx)
    end
  end

  defp entry_from_piece(parsed, name, kind, extra_related, ctx) do
    cond do
      foreign_piece?(parsed, ctx) ->
        foreign_entry(name, parsed, extra_related, ctx)

      true ->
        local_failure_entry(name, kind, parsed, extra_related, ctx)
    end
  end

  defp prelude_failure?(name, parsed, ctx) when is_binary(name) do
    not doc_refusal?(parsed.text) and
      not Enum.any?(ctx.own_decls, &(Map.get(&1, :name) == name)) and
      prelude_decl(name) != nil
  end

  defp prelude_failure?(_, _, _), do: false

  defp prelude_entry(name, parsed, ctx) do
    decl = prelude_decl(name)
    related = prelude_related(decl, name, ctx)
    range = zero_range()
    {severity, code} = classify_severity_and_code(parsed.text, :failure)

    diag =
      base_diagnostic(range, severity, code, "prelude: " <> parsed.text)
      |> put_related(related)

    %{diagnostic: diag, decl_name: nil, text: parsed.text, code: code, hole: nil}
  end

  defp prelude_related(decl, name, ctx) do
    with {:ok, path} <- StdFiles.resolve("prelude", ctx.workspace_root) do
      pre_src = Prelude.source()
      range = decl_lsp_range(decl, pre_src, ctx.encoding) || zero_range()

      [
        %{
          "location" => %{"uri" => Uri.path_to_uri(path), "range" => range},
          "message" => "prelude declaration #{name}"
        }
      ]
    else
      _ -> []
    end
  end

  defp foreign_entry(name, parsed, extra_related, ctx) do
    import_range = import_range_for(parsed.file, ctx)
    {severity, code} = classify_severity_and_code(parsed.text, :failure)

    target_rel =
      case foreign_location(parsed, name, ctx) do
        nil -> []
        loc -> [%{"location" => loc, "message" => parsed.text}]
      end

    message = "#{parsed.file}: #{parsed.text}"

    diag =
      base_diagnostic(import_range, severity, code, message)
      |> put_related(target_rel ++ extra_related)

    %{diagnostic: diag, decl_name: nil, text: parsed.text, code: code, hole: nil}
  end

  defp local_failure_entry(name, kind, parsed, extra_related, ctx) do
    decl = find_local_decl(name, kind, parsed, ctx)
    hole = hole_info(parsed.text, decl, ctx)
    range = local_range(parsed, decl, hole, ctx)
    {severity, code} = classify_severity_and_code(parsed.text, kind)

    related =
      extra_related ++
        hole_related(hole, decl, ctx) ++
        party_related(decl, parsed.text, ctx) ++
        axiom_related(parsed.text, ctx)

    diag =
      base_diagnostic(range, severity, code, parsed.text)
      |> put_related(related)

    decl_name = if decl, do: Map.get(decl, :name), else: name

    %{
      diagnostic: diag,
      decl_name: decl_name,
      text: parsed.text,
      code: code,
      hole: hole
    }
  end

  # -- ranges ----------------------------------------------------------------

  defp local_range(_parsed, _decl, %{range: range}, _ctx), do: range

  defp local_range(parsed, decl, nil, ctx) do
    cond do
      inner = inner_loc_range(parsed.text, decl, ctx) ->
        inner

      decl != nil and decl_loc_matches?(decl, parsed) and is_tuple(Map.get(decl, :extent)) ->
        decl_lsp_range(decl, ctx.src, ctx.encoding)

      parsed.line != nil and parsed.col != nil ->
        Position.point_range(ctx.src, {parsed.line, parsed.col}, ctx.encoding)

      decl != nil and is_tuple(Map.get(decl, :extent)) ->
        decl_lsp_range(decl, ctx.src, ctx.encoding)

      true ->
        zero_range()
    end
  end

  defp inner_loc_range(text, decl, ctx) do
    case Regex.run(@inner_loc, text) do
      [_, line_s, col_s] ->
        line = String.to_integer(line_s)
        col = String.to_integer(col_s)

        case Print.pos_to_byte(ctx.src, line, col) do
          off when is_integer(off) ->
            if inside_decl?(off, decl) do
              Position.point_range(ctx.src, {line, col}, ctx.encoding)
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

  defp inside_decl?(_off, nil), do: true

  defp inside_decl?(off, %{extent: {a, b}}) when is_integer(a) and is_integer(b) do
    off >= a and off <= b
  end

  defp inside_decl?(_off, _decl), do: true

  defp decl_loc_matches?(_decl, %{line: nil}), do: true

  defp decl_loc_matches?(decl, %{line: line, col: col}) do
    case Map.get(decl, :loc) do
      {^line, ^col} -> true
      {_file, ^line, ^col} -> true
      _ -> false
    end
  end

  defp decl_lsp_range(decl, src, encoding) when is_map(decl) and is_binary(src) do
    case Map.get(decl, :extent) do
      {a, b} when is_integer(a) and is_integer(b) ->
        {ta, tb} = Position.trimmed_extent(src, {a, b})
        Position.byte_range_to_lsp(src, ta, tb, encoding)

      _ ->
        case Map.get(decl, :loc) do
          {line, col} when is_integer(line) and is_integer(col) ->
            Position.point_range(src, {line, col}, encoding)

          {_file, line, col} when is_integer(line) and is_integer(col) ->
            Position.point_range(src, {line, col}, encoding)

          _ ->
            nil
        end
    end
  end

  defp decl_lsp_range(_, _, _), do: nil

  defp hole_info(text, decl, ctx) do
    case Regex.run(@hole, text) do
      [_, line_s, col_s] ->
        line = String.to_integer(line_s)
        col = String.to_integer(col_s)

        case Print.pos_to_byte(ctx.src, line, col) do
          off when is_integer(off) and off < byte_size(ctx.src) ->
            if binary_part(ctx.src, off, 1) == "?" do
              range = Position.byte_range_to_lsp(ctx.src, off, off + 1, ctx.encoding)

              %{
                start_byte: off,
                end_byte: off + 1,
                range: range,
                message: strip_outer_prefix(text),
                decl_name: decl && Map.get(decl, :name)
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

  defp strip_outer_prefix(text) do
    case Regex.run(~r/(\d+:\d+: unsolved hole.*)\z/s, text) do
      [_, body] -> body
      _ -> text
    end
  end

  defp hole_related(nil, _decl, _ctx), do: []

  defp hole_related(_hole, nil, _ctx), do: []

  defp hole_related(_hole, decl, ctx) do
    case decl_name_range(decl, ctx.src, ctx.encoding) do
      nil ->
        []

      range ->
        name = Map.get(decl, :name)

        [
          %{
            "location" => %{"uri" => ctx.uri, "range" => range},
            "message" => "open hole in declaration #{name}"
          }
        ]
    end
  end

  # -- related information for meets, choreographies, axioms -----------------

  defp party_related(%{kind: :meet, left: left, right: right}, text, ctx) do
    if String.contains?(text, "diverged") do
      [
        party_loc(left, "left party #{left}", ctx),
        party_loc(right, "right party #{right}", ctx)
      ]
      |> Enum.reject(&is_nil/1)
    else
      []
    end
  end

  defp party_related(%{kind: :choreography} = decl, text, ctx) do
    roles = MapSet.new(Map.get(decl, :roles, []))

    text
    |> branch_roles(roles)
    |> Enum.uniq()
    |> Enum.flat_map(fn role ->
      case role_extent(decl, role) do
        {a, b} ->
          range = Position.byte_range_to_lsp(ctx.src, a, b, ctx.encoding)

          [
            %{
              "location" => %{"uri" => ctx.uri, "range" => range},
              "message" => "role #{role} branches disagree"
            }
          ]

        _ ->
          []
      end
    end)
  end

  defp party_related(_, _, _), do: []

  defp party_loc(name, label, ctx) do
    case Enum.find(ctx.survey.decls, &(Map.get(&1, :name) == name)) do
      nil ->
        nil

      decl ->
        case decl_location(decl, ctx) do
          nil -> nil
          loc -> %{"location" => loc, "message" => label}
        end
    end
  end

  defp axiom_related(text, ctx) do
    if String.contains?(text, "a run depends on") do
      ctx.survey.decls
      |> Enum.filter(&(Map.get(&1, :kind) == :axiom))
      |> Enum.filter(fn ax -> String.contains?(text, ax.name) end)
      |> Enum.flat_map(fn ax ->
        case decl_location(ax, ctx) do
          nil -> []
          loc -> [%{"location" => loc, "message" => "axiom #{ax.name} declared here"}]
        end
      end)
    else
      []
    end
  end

  defp decl_location(decl, ctx) do
    file = Map.get(decl, :file)

    cond do
      file in [nil, ctx.survey.path] ->
        case decl_lsp_range(decl, ctx.src, ctx.encoding) do
          nil -> nil
          range -> %{"uri" => ctx.uri, "range" => range}
        end

      is_binary(file) ->
        with {:ok, target_path} <- StdFiles.resolve(file, ctx.workspace_root),
             {:ok, target_src} <- StdFiles.source_for(file, ctx.sources) do
          range = decl_lsp_range(decl, target_src, ctx.encoding) || zero_range()
          %{"uri" => Uri.path_to_uri(target_path), "range" => range}
        else
          _ -> nil
        end

      true ->
        nil
    end
  end

  defp foreign_location(parsed, name, ctx) do
    case resolve_foreign_file(parsed.file, ctx) do
      {:ok, file_id, target_path, target_src} ->
        decl = find_foreign_decl(file_id, parsed.file, name, ctx)

        range =
          cond do
            decl != nil and is_binary(target_src) ->
              decl_lsp_range(decl, target_src, ctx.encoding) ||
                point_or_zero(target_src, parsed, ctx.encoding)

            is_binary(target_src) and parsed.line != nil ->
              Position.point_range(target_src, {parsed.line, parsed.col}, ctx.encoding)

            parsed.line != nil ->
              %{
                "start" => %{
                  "line" => max(parsed.line - 1, 0),
                  "character" => max(parsed.col - 1, 0)
                },
                "end" => %{
                  "line" => max(parsed.line - 1, 0),
                  "character" => max(parsed.col - 1, 0)
                }
              }

            true ->
              zero_range()
          end

        %{"uri" => Uri.path_to_uri(target_path), "range" => range}

      :error ->
        nil
    end
  end

  defp piece_location(parsed, ctx) do
    if foreign_piece?(parsed, ctx) do
      foreign_location(parsed, nil, ctx)
    else
      range =
        if parsed.line != nil do
          Position.point_range(ctx.src, {parsed.line, parsed.col}, ctx.encoding)
        else
          zero_range()
        end

      %{"uri" => ctx.uri, "range" => range}
    end
  end

  defp resolve_foreign_file(file, ctx) when is_binary(file) do
    cond do
      String.starts_with?(file, "std:") ->
        with {:ok, path} <- StdFiles.resolve(file, ctx.workspace_root) do
          src =
            case StdFiles.source_for(file, ctx.sources) do
              {:ok, s} -> s
              _ -> nil
            end

          {:ok, file, path, src}
        end

      file == "prelude" ->
        with {:ok, path} <- StdFiles.resolve("prelude", ctx.workspace_root) do
          {:ok, "prelude", path, Prelude.source()}
        end

      true ->
        path = resolve_relative_foreign(file, ctx)

        src =
          case StdFiles.source_for(path, ctx.sources) do
            {:ok, s} -> s
            _ -> nil
          end

        {:ok, path, path, src}
    end
  end

  defp resolve_foreign_file(_, _), do: :error

  defp resolve_relative_foreign(file, ctx) do
    if Path.type(file) == :absolute do
      Path.expand(file)
    else
      bases =
        [ctx.workspace_root, Path.dirname(ctx.survey.path), File.cwd!()]
        |> Enum.filter(&(is_binary(&1) and &1 != ""))
        |> Enum.uniq()

      candidates = Enum.map(bases, &Path.expand(file, &1))

      Enum.find(candidates, fn cand ->
        Map.has_key?(ctx.sources, cand) or
          Map.has_key?(ctx.sources, Muro.Manifest.canonical(cand)) or
          File.regular?(cand)
      end) || List.first(candidates) || Path.expand(file)
    end
  end

  defp find_foreign_decl(_file_id, _display, nil, _ctx), do: nil

  defp find_foreign_decl(file_id, display, name, ctx) do
    Enum.find(ctx.survey.decls, fn decl ->
      Map.get(decl, :name) == name and
        (Map.get(decl, :file) == file_id or display_file(decl) == display)
    end)
  end

  defp import_range_for(foreign_file, ctx) do
    matched =
      Enum.find(ctx.imports, &import_matches_file?(&1, foreign_file, ctx)) ||
        List.first(ctx.imports)

    case matched do
      nil -> zero_range()
      imp -> decl_lsp_range(imp, ctx.src, ctx.encoding) || zero_range()
    end
  end

  defp import_matches_file?(%{path: path}, foreign_file, _ctx) when path == foreign_file, do: true

  defp import_matches_file?(%{path: "pkg:" <> _ = path}, foreign_file, _ctx)
       when is_binary(foreign_file) do
    case Muro.Load.classify_import(path) do
      {:pkg, name, rel} ->
        display = "muro_deps/" <> name <> "/" <> rel
        foreign_file == display or String.ends_with?(foreign_file, "/" <> display)

      _ ->
        false
    end
  end

  defp import_matches_file?(%{path: "std:" <> _}, _foreign_file, _ctx), do: false
  defp import_matches_file?(%{path: "pkg:" <> _}, _foreign_file, _ctx), do: false

  defp import_matches_file?(%{path: path}, foreign_file, ctx) when is_binary(foreign_file) do
    imp_path = Path.expand(path, Path.dirname(ctx.survey.path))
    target = resolve_relative_foreign(foreign_file, ctx)
    Muro.Manifest.canonical(imp_path) == Muro.Manifest.canonical(target)
  end

  defp import_matches_file?(_imp, _foreign_file, _ctx), do: false

  # -- classification --------------------------------------------------------

  defp classify_severity_and_code(text, kind) do
    cond do
      Check.out_of_fuel?(text) ->
        {@severity_warning, "out-of-fuel"}

      String.contains?(text, "unsolved hole") ->
        {@severity_error, "unsolved-hole"}

      kind == :doc or doc_refusal?(text) ->
        {@severity_error, "doc-error"}

      String.contains?(text, "a run depends on") ->
        {@severity_error, "axiom-in-run"}

      String.contains?(text, "cannot convert") ->
        {@severity_error, "conversion"}

      mode_wall_error?(text) ->
        {@severity_error, "mode-wall"}

      termination_error?(text) ->
        {@severity_error, "termination"}

      linearity_error?(text) ->
        {@severity_error, "linearity"}

      String.contains?(text, "duplicate name") ->
        {@severity_error, "duplicate-name"}

      String.contains?(text, "diverged") or String.contains?(text, ": branches") ->
        {@severity_error, "protocol-error"}

      String.contains?(text, "missing file") or String.contains?(text, "import cycle") or
          String.contains?(text, "unknown standard library book") ->
        {@severity_error, "import-error"}

      String.contains?(text, "expected ") or String.contains?(text, "unexpected end of file") or
          String.contains?(text, "trailing input") ->
        {@severity_error, "parse-error"}

      true ->
        {@severity_error, "check-error"}
    end
  end

  defp mode_wall_error?(text) do
    String.contains?(text, "no promotion") or
      String.contains?(text, "not allowed in") or
      String.contains?(text, "spec-headed") or
      String.contains?(text, "spec in evidence") or
      String.contains?(text, "spec in run") or
      String.contains?(text, "evidence in run") or
      String.contains?(text, "cannot promote") or
      String.contains?(text, "is spec") or
      String.contains?(text, "is evidence")
  end

  defp termination_error?(text) do
    String.contains?(text, "recursive call does not descend") or
      String.contains?(text, "unguarded recursive call") or
      String.contains?(text, "not strictly positive") or
      String.contains?(text, "recursive definition must be applied")
  end

  defp linearity_error?(text) do
    String.contains?(text, "used more than once") or
      String.contains?(text, "not used") or
      String.contains?(text, "linear") or
      String.contains?(text, "affine")
  end

  # -- helpers ---------------------------------------------------------------

  defp base_diagnostic(range, severity, code, message) do
    %{
      "range" => range,
      "severity" => severity,
      "code" => code,
      "source" => "muro",
      "message" => message
    }
  end

  defp put_related(diag, []), do: diag
  defp put_related(diag, related), do: Map.put(diag, "relatedInformation", related)

  defp zero_range do
    %{
      "start" => %{"line" => 0, "character" => 0},
      "end" => %{"line" => 0, "character" => 0}
    }
  end

  defp point_or_zero(src, %{line: line, col: col}, encoding)
       when is_integer(line) and is_integer(col) do
    Position.point_range(src, {line, col}, encoding)
  end

  defp point_or_zero(_, _, _), do: zero_range()

  defp split_error(msg) do
    lines = String.split(msg, "\n")

    if lines != [] and Enum.all?(lines, &match?(%{file: file} when file != nil, parse_piece(&1))) do
      lines
    else
      String.split(msg, "\n\n")
    end
  end

  defp parse_piece(text) do
    # Strip optional leading `in package <name>\n` header before `file:line:col:`.
    cleaned =
      case Regex.run(~r/\Ain package [a-z][a-z0-9_]*\n(.*)\z/s, text) do
        [_, rest] -> rest
        _ -> text
      end

    case Regex.run(@loc, cleaned) do
      [_, file, line, col, rest] ->
        %{
          file: file,
          line: String.to_integer(line),
          col: String.to_integer(col),
          text: rest
        }

      _ ->
        case Regex.run(~r/\A(?<line>\d+):(?<col>\d+): (?<rest>.*)\z/s, cleaned) do
          [_, line, col, rest] ->
            %{
              file: nil,
              line: String.to_integer(line),
              col: String.to_integer(col),
              text: rest
            }

          _ ->
            %{file: nil, line: nil, col: nil, text: text}
        end
    end
  end

  defp foreign_piece?(%{file: nil}, _ctx), do: false

  defp foreign_piece?(%{file: file}, %{survey: survey} = ctx) do
    file not in [survey.display, survey.given, survey.path] and
      (String.starts_with?(file, "std:") or
         file == "prelude" or
         Muro.Manifest.canonical(resolve_relative_foreign(file, ctx)) !=
           Muro.Manifest.canonical(Path.expand(survey.path)))
  end

  defp find_local_decl(name, kind, parsed, ctx) do
    cond do
      kind == :doc ->
        Enum.find(ctx.own_all, fn d ->
          Map.get(d, :kind) == :doc and Map.get(d, :name) == name and
            decl_loc_matches?(d, parsed)
        end)

      is_binary(name) ->
        Enum.find(ctx.own_all, fn d ->
          Map.get(d, :kind) != :doc and Map.get(d, :name) == name and
            decl_loc_matches?(d, parsed)
        end) ||
          Enum.find(ctx.own_decls, &(Map.get(&1, :name) == name))

      parsed.line != nil ->
        Enum.find(ctx.own_all, &decl_loc_matches?(&1, parsed))

      true ->
        nil
    end
  end

  defp own_decls(survey) do
    entry = survey.path

    Enum.filter(survey.decls, fn d ->
      Map.get(d, :kind) not in [:import, :doc] and
        (entry == nil or Map.get(d, :file) in [nil, entry])
    end)
  end

  defp own_all(survey) do
    entry = survey.path

    Enum.filter(survey.decls, fn d ->
      entry == nil or Map.get(d, :file) in [nil, entry]
    end)
  end

  @doc false
  def scan_imports(src) when is_binary(src) do
    src
    |> Lexer.tokenize()
    |> Enum.reject(&(elem(&1, 0) in [:whitespace, :comment]))
    |> extract_imports(src, [])
  end

  defp extract_imports([], _src, acc), do: Enum.reverse(acc)

  defp extract_imports([{_, a, b}, {:string, sa, sb} | rest], src, acc) do
    if binary_part(src, a, b - a) == "import" and sb - sa >= 2 and
         binary_part(src, sa, 1) == "\"" and binary_part(src, sb - 1, 1) == "\"" do
      path = binary_part(src, sa + 1, sb - sa - 2)
      imp = %{kind: :import, path: path, extent: {a, sb}, string_span: {sa, sb}}
      extract_imports(rest, src, [imp | acc])
    else
      extract_imports([{:string, sa, sb} | rest], src, acc)
    end
  end

  defp extract_imports([_ | rest], src, acc), do: extract_imports(rest, src, acc)

  defp prelude_decl(name) when is_binary(name) do
    Enum.find(Prelude.book(), &(Map.get(&1, :name) == name))
  end

  defp prelude_decl(_), do: nil

  defp doc_refusal?(text) when is_binary(text) do
    String.starts_with?(text, "doc ") and
      (String.ends_with?(text, ": not a definition in scope") or
         String.ends_with?(text, ": this name already has a doc"))
  end

  defp doc_refusal?(_), do: false

  defp display_file(decl) do
    case Map.get(decl, :loc) do
      {file, _line, _col} when is_binary(file) -> file
      _ -> nil
    end
  end

  defp decl_name_range(%{name: name, extent: {a, b}}, src, encoding)
       when is_binary(name) and is_binary(src) do
    {ta, tb} = Position.trimmed_extent(src, {a, b})
    slice = binary_part(src, ta, max(tb - ta, 0))

    found =
      slice
      |> Lexer.tokenize()
      |> Enum.find(fn {kind, s, e} ->
        kind not in [:whitespace, :comment, :string] and binary_part(slice, s, e - s) == name
      end)

    case found do
      {_, s, e} -> Position.byte_range_to_lsp(src, ta + s, ta + e, encoding)
      nil -> Position.byte_range_to_lsp(src, ta, tb, encoding)
    end
  end

  defp decl_name_range(_, _, _), do: nil

  defp role_extent(decl, name) do
    Enum.find_value(Map.get(decl, :role_at, []), fn
      %{name: ^name, extent: extent} -> extent
      _ -> nil
    end)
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

  defp take_ident(text), do: take_ident(text, "")

  defp take_ident(<<c, rest::binary>>, acc)
       when c in ?a..?z or c in ?A..?Z or c in ?0..?9 or c == ?_ or c == ?- or c == ?' do
    take_ident(rest, acc <> <<c>>)
  end

  defp take_ident(rest, acc), do: {acc, rest}
end
