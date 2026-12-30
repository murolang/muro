defmodule Muro.Lsp.Analyze do
  @moduledoc false

  alias Muro.{Ast, Check, Doc, Lexer, Load, Prelude, Print, Std}
  alias Muro.Lsp.{Diagnostics, Position, StdFiles, Uri}

  # LSP SymbolKind constants (LSP 3.17)
  @sk_namespace 3
  @sk_constructor 9
  @sk_interface 11
  @sk_function 12
  @sk_variable 13
  @sk_constant 14
  @sk_object 19
  @sk_struct 23
  @sk_event 24

  @doc """
  Parse and check an open document (with in-memory `sources` overlays)
  using the same path as `muro check` (`Muro.Load.survey/2`).

  Never raises on syntax or checker errors.
  """
  def analyze(path, src, opts \\ []) when is_binary(path) and is_binary(src) do
    expanded = Path.expand(path)
    uri = Keyword.get(opts, :uri) || Uri.path_to_uri(expanded)
    encoding = Keyword.get(opts, :encoding, :utf16)
    fuel = Keyword.get(opts, :fuel, Check.default_fuel())
    workspace_root = Keyword.get(opts, :workspace_root)
    sources = Keyword.get(opts, :sources, %{}) |> Map.put(expanded, src)

    survey =
      try do
        {:ok, report} = Load.survey(expanded, fuel: fuel, label: expanded, sources: sources)
        report
      rescue
        e ->
          crash_survey(expanded, src, Exception.message(e))
      catch
        kind, reason ->
          crash_survey(expanded, src, "#{kind}: #{inspect(reason)}")
      end

    diag_result =
      Diagnostics.build(survey,
        uri: uri,
        encoding: encoding,
        sources: sources,
        workspace_root: workspace_root
      )

    {local_docs, _imported_docs} = Doc.partition(survey.decls, survey.path)
    all_decls = Prelude.for_check(survey.decls)
    own_decls = own_decls(survey)
    own_all = own_all(survey)
    imports = Diagnostics.scan_imports(src)

    imported_files =
      survey.decls
      |> Enum.map(&Map.get(&1, :file))
      |> Enum.reject(&(&1 in [nil, survey.path] or Std.std_id?(&1)))
      |> Enum.flat_map(fn f ->
        exp = Path.expand(f)
        [exp, Muro.Manifest.canonical(exp)]
      end)
      |> MapSet.new()

    axioms_by_name =
      Enum.reduce(survey.axioms, %{}, fn line, acc ->
        case String.split(line, ": depends on ", parts: 2) do
          [name, deps] -> Map.put(acc, name, deps)
          _ -> acc
        end
      end)

    %{
      path: expanded,
      uri: uri,
      src: src,
      encoding: encoding,
      workspace_root: workspace_root,
      sources: sources,
      survey: survey,
      own_decls: own_decls,
      own_all: own_all,
      imports: imports,
      all_decls: all_decls,
      local_docs: local_docs,
      imported_files: imported_files,
      diagnostics: diag_result.diagnostics,
      holes: diag_result.holes,
      refusals: diag_result.refusals,
      axioms_by_name: axioms_by_name
    }
  end

  # -- Document Symbols ------------------------------------------------------

  @doc "Build hierarchical LSP `DocumentSymbol` entries for the document."
  def document_symbols(analysis, encoding \\ nil) when is_map(analysis) do
    enc = encoding || analysis.encoding
    src = analysis.src

    analysis.own_decls
    |> Enum.map(&decl_symbol(&1, src, enc))
    |> Enum.reject(&is_nil/1)
  end

  defp decl_symbol(decl, src, enc) do
    case decl_byte_span(decl, src) do
      nil ->
        nil

      {a, b} ->
        range = Position.byte_range_to_lsp(src, a, b, enc)
        name = symbol_name(decl)
        sel_span = find_decl_name_span(decl, src, {a, b})
        sel_range = clamped_selection_range(src, sel_span, range, enc)
        children = decl_children(decl, src, {a, b}, range, enc)

        symbol = %{
          "name" => name,
          "kind" => symbol_kind(decl),
          "range" => range,
          "selectionRange" => sel_range
        }

        symbol =
          case symbol_detail(decl) do
            detail when is_binary(detail) and detail != "" -> Map.put(symbol, "detail", detail)
            _ -> symbol
          end

        if children == [], do: symbol, else: Map.put(symbol, "children", children)
    end
  end

  defp decl_children(%{kind: :data, ctors: ctors, params: params}, src, {a, b}, parent_range, enc) do
    ctor_spans(ctors, src, {a, b})
    |> Enum.map(fn {ctor, full_span, name_span} ->
      {ca, cb} = clamp_span(full_span, {a, b})
      range = Position.byte_range_to_lsp(src, ca, cb, enc)
      range = if Position.range_contains?(parent_range, range), do: range, else: parent_range
      sel = clamped_selection_range(src, name_span, range, enc)

      child = %{
        "name" => ctor.name,
        "kind" => @sk_constructor,
        "range" => range,
        "selectionRange" => sel
      }

      case print_ctor_type(params, ctor) do
        ty when is_binary(ty) -> Map.put(child, "detail", ty)
        _ -> child
      end
    end)
  end

  defp decl_children(%{kind: :family, rules: rules}, src, {a, b}, parent_range, enc)
       when is_list(rules) do
    Enum.flat_map(rules, fn rule ->
      case rule_symbol(rule, src, {a, b}, parent_range, enc) do
        nil -> []
        sym -> [sym]
      end
    end)
  end

  defp decl_children(_, _, _, _, _), do: []

  defp rule_symbol(%{ctor: name, loc: {line, col}} = rule, src, {a, b}, parent_range, enc)
       when is_binary(name) do
    case Print.pos_to_byte(src, line, col) do
      off when is_integer(off) and off >= a and off <= b ->
        {sa, sb} = clamp_span({off, off + byte_size(name)}, {a, b})
        range = Position.byte_range_to_lsp(src, sa, sb, enc)
        range = if Position.range_contains?(parent_range, range), do: range, else: parent_range
        detail = if Map.get(rule, :once) == true, do: "once", else: "rule"

        %{
          "name" => name,
          "detail" => detail,
          "kind" => @sk_event,
          "range" => range,
          "selectionRange" => range
        }

      _ ->
        nil
    end
  end

  defp rule_symbol(_, _, _, _, _), do: nil

  defp symbol_name(%{name: name}) when is_binary(name), do: name

  defp symbol_name(%{kind: :move, mark: mark, scheme: s, place: p}),
    do: "move #{mark} #{s} : #{p}"

  defp symbol_name(%{kind: :contract, family: f, entry: e}), do: "contract #{f} : #{e}"
  defp symbol_name(%{kind: kind}), do: to_string(kind)
  defp symbol_name(_), do: "declaration"

  defp symbol_kind(%{kind: :data}), do: @sk_struct
  defp symbol_kind(%{kind: :axiom}), do: @sk_constant
  defp symbol_kind(%{kind: :param}), do: @sk_variable
  defp symbol_kind(%{kind: k}) when k in [:session, :choreography, :talk], do: @sk_interface
  defp symbol_kind(%{kind: :family}), do: @sk_namespace

  defp symbol_kind(%{kind: k})
       when k in [:meet, :endpoint, :seat, :link, :place, :scheme],
       do: @sk_object

  defp symbol_kind(%{kind: :repr}), do: @sk_struct

  defp symbol_kind(%{kind: k})
       when k in [:conform, :read, :prefix, :move, :temporal, :contract],
       do: @sk_event

  defp symbol_kind(%{kind: :relay}), do: @sk_function
  defp symbol_kind(_), do: @sk_function

  defp symbol_detail(%{kind: :data} = d), do: print_data_sort(d)
  defp symbol_detail(%{kind: :axiom, type: ty}), do: "axiom evidence : #{print_named(ty)}"
  defp symbol_detail(%{kind: :param, mode: m, type: ty}), do: "param #{m} : #{print_named(ty)}"
  defp symbol_detail(%{kind: :session, mult: :linear}), do: "session %1"
  defp symbol_detail(%{kind: :session}), do: "session"
  defp symbol_detail(%{kind: :conform, session: s}), do: "conform : #{format_session_ref(s)}"
  defp symbol_detail(%{kind: :meet, left: l, right: r}), do: "meet : #{l} with #{r}"

  defp symbol_detail(%{kind: :family, meeting: m, key: nil}), do: "family : #{m} per key"

  defp symbol_detail(%{kind: :family, meeting: m, key: k}),
    do: "family : #{m} per key of #{k}"

  defp symbol_detail(%{kind: :temporal, meeting: m}), do: "temporal : #{m}"

  defp symbol_detail(%{kind: :choreography, roles: rs}),
    do: "choreography (#{Enum.join(rs, ", ")})"

  defp symbol_detail(%{kind: :repr}), do: "repr"
  defp symbol_detail(%{kind: :talk}), do: "talk"
  defp symbol_detail(%{kind: :endpoint, session: s, scheme: sc}), do: "endpoint : #{s} at #{sc}"
  defp symbol_detail(%{kind: :place}), do: "place"
  defp symbol_detail(%{kind: :scheme}), do: "scheme"
  defp symbol_detail(%{kind: :read, endpoint: e, place: p}), do: "read : #{e} at #{p}"
  defp symbol_detail(%{kind: :prefix, session: s}), do: "prefix : #{format_session_ref(s)}"
  defp symbol_detail(%{kind: :seat, party: p, place: pl}), do: "seat : #{p} at #{pl}"
  defp symbol_detail(%{kind: :link, left: l, right: r}), do: "link : #{l} with #{r}"
  defp symbol_detail(%{kind: :relay}), do: "endpoint function"

  defp symbol_detail(%{mode: mode, type: ty} = d) do
    tag = if mode == :run and Map.get(d, :export) == false, do: "run internal", else: "#{mode}"
    "#{tag} : #{print_named(ty)}"
  end

  defp symbol_detail(_), do: nil

  # -- Hover -----------------------------------------------------------------

  @doc "Return an LSP `Hover` map for the symbol or binder at `lsp_pos`, or `nil`."
  def hover(analysis, lsp_pos, encoding \\ nil) when is_map(analysis) and is_map(lsp_pos) do
    enc = encoding || analysis.encoding
    src = analysis.src

    case Position.lsp_to_byte(src, lsp_pos, enc) do
      off when is_integer(off) ->
        case hole_at(analysis.holes, off) do
          %{message: msg, range: range} ->
            markdown_hover(
              "```text\n#{msg}\n```\n\n#{Diagnostics.explain_refusal(msg)}",
              range
            )

          nil ->
            case resolve_at(analysis, off) do
              {:binder, binder, tok_span} ->
                md = format_binder_hover(binder)
                markdown_hover(md, span_to_lsp(src, tok_span, enc))

              {:ctor, data_decl, ctor, tok_span} ->
                md = format_ctor_hover(data_decl, ctor, analysis)
                markdown_hover(md, span_to_lsp(src, tok_span, enc))

              {:decl, decl, tok_span} ->
                md = format_decl_hover(decl, analysis)
                markdown_hover(md, span_to_lsp(src, tok_span, enc))

              _ ->
                nil
            end
        end

      _ ->
        nil
    end
  end

  # -- Go to Definition ------------------------------------------------------

  @doc "Return an LSP `Location` map for the symbol or binder at `lsp_pos`, or `nil`."
  def definition(analysis, lsp_pos, encoding \\ nil) when is_map(analysis) and is_map(lsp_pos) do
    enc = encoding || analysis.encoding
    src = analysis.src

    case Position.lsp_to_byte(src, lsp_pos, enc) do
      off when is_integer(off) ->
        case resolve_at(analysis, off) do
          {:binder, %{def_span: {a, b}}, _tok_span} ->
            %{"uri" => analysis.uri, "range" => Position.byte_range_to_lsp(src, a, b, enc)}

          {:import_target, imp, _tok_span} ->
            import_target_location(imp, analysis)

          {:ctor, data_decl, ctor, _tok_span} ->
            ctor_location(data_decl, ctor, analysis, enc)

          {:decl, decl, _tok_span} ->
            decl_target_location(decl, analysis, enc)

          _ ->
            nil
        end

      _ ->
        nil
    end
  end

  # -- Cursor resolution -----------------------------------------------------

  defp resolve_at(analysis, off) do
    src = analysis.src

    case token_at_cursor(src, off) do
      nil ->
        nil

      {:string, s, e} ->
        case Enum.find(analysis.imports, fn %{string_span: {sa, sb}} -> sa == s and sb == e end) do
          %{kind: :import} = imp -> {:import_target, imp, {s, e}}
          _ -> nil
        end

      {_kind, s, e} ->
        word = binary_part(src, s, e - s)
        tok_span = {s, e}

        case find_enclosing_decl(analysis.own_all, s) do
          nil ->
            lookup_global(word, tok_span, analysis)

          decl ->
            resolve_in_decl(decl, word, tok_span, analysis)
        end
    end
  end

  defp resolve_in_decl(%{kind: :import}, _word, _tok_span, _analysis), do: nil

  defp resolve_in_decl(%{kind: :doc, name: name} = decl, word, tok_span, analysis) do
    if word == name and not on_decl_keyword?(decl, tok_span, analysis.src) do
      lookup_global(name, tok_span, analysis)
    else
      nil
    end
  end

  defp resolve_in_decl(%{kind: :data} = decl, word, tok_span, analysis) do
    src = analysis.src
    span = decl_byte_span(decl, src)
    name_span = find_decl_name_span(decl, src, span)

    cond do
      tok_span == name_span ->
        {:decl, decl, tok_span}

      ctor = find_ctor_at_name(decl, word, tok_span, src, span) ->
        {:ctor, decl, ctor, tok_span}

      binder = find_data_param_binder(decl, word, tok_span, src, span) ->
        {:binder, binder, tok_span}

      true ->
        lookup_global(word, tok_span, analysis)
    end
  end

  defp resolve_in_decl(%{kind: :axiom, type: ty} = decl, word, tok_span, analysis) do
    src = analysis.src
    span = decl_byte_span(decl, src)
    name_span = find_decl_name_span(decl, src, span)

    cond do
      tok_span == name_span ->
        {:decl, decl, tok_span}

      found = walk_term_for_token(ty, Map.get(decl, :type_span), tok_span, src, analysis) ->
        found

      true ->
        lookup_global(word, tok_span, analysis)
    end
  end

  defp resolve_in_decl(%{type: ty, body: body} = decl, word, tok_span, analysis)
       when not is_map_key(decl, :kind) do
    src = analysis.src
    span = decl_byte_span(decl, src)
    name_span = find_decl_name_span(decl, src, span)

    cond do
      tok_span == name_span ->
        {:decl, decl, tok_span}

      found = walk_term_for_token(ty, Map.get(decl, :type_span), tok_span, src, analysis) ->
        found

      found = walk_term_for_token(body, Map.get(decl, :body_span), tok_span, src, analysis) ->
        found

      true ->
        lookup_global(word, tok_span, analysis)
    end
  end

  defp resolve_in_decl(decl, word, tok_span, analysis) do
    src = analysis.src
    span = decl_byte_span(decl, src)
    name_span = find_decl_name_span(decl, src, span)

    cond do
      tok_span == name_span and is_binary(Map.get(decl, :name)) ->
        {:decl, decl, tok_span}

      binder = find_session_param_binder(decl, word, tok_span, src, span) ->
        {:binder, binder, tok_span}

      true ->
        lookup_global(word, tok_span, analysis)
    end
  end

  defp on_decl_keyword?(decl, {s, _e}, src) do
    case decl_byte_span(decl, src) do
      {a, _b} -> s == a
      _ -> false
    end
  end

  # -- AST + span lexical binder resolution ----------------------------------

  defp walk_term_for_token(_term, nil, _tok_span, _src, _analysis), do: nil

  defp walk_term_for_token(term, span, tok_span, src, analysis) do
    walk_node(term, span, [], tok_span, src, analysis)
  end

  defp walk_node({:var, name}, {loc, []}, env, {ts, te} = tok_span, src, analysis) do
    case loc_to_byte(src, loc) do
      off when is_integer(off) ->
        # Exact match on the identifier token, or on an infix operator (`⊎`, `::`)
        # desugared to `{:var, "Either"}` / `{:var, "cons"}`.
        if ts == off or (off >= ts and off < te) do
          case find_binder(env, name) do
            nil -> lookup_global(name, tok_span, analysis)
            binder -> {:binder, binder, tok_span}
          end
        else
          nil
        end

      _ ->
        nil
    end
  end

  defp walk_node({tag, q, a, x, b}, {loc, [sa, sb]}, env, tok_span, src, analysis)
       when tag in [:pi, :lam] do
    node_off = loc_to_byte(src, loc)
    a_off = loc_to_byte(src, elem(sa, 0))
    binder_span = find_binder_token_between(src, x, node_off, a_off)

    binder = %{
      name: x,
      qty: q,
      type_named: a,
      type_names: env_names(env),
      def_span: binder_span
    }

    cond do
      binder_span != nil and binder_span == tok_span ->
        {:binder, binder, tok_span}

      found = walk_node(a, sa, env, tok_span, src, analysis) ->
        found

      true ->
        walk_node(b, sb, [binder | env], tok_span, src, analysis)
    end
  end

  defp walk_node(
         {:mnat, e, x, p, z, y, s},
         {_loc, [se, sp, sz, ss]},
         env,
         tok_span,
         src,
         analysis
       ) do
    e_off = loc_to_byte(src, elem(se, 0))
    p_off = loc_to_byte(src, elem(sp, 0))
    z_off = loc_to_byte(src, elem(sz, 0))
    s_off = loc_to_byte(src, elem(ss, 0))

    motive_span = find_last_token_between(src, x, e_off, p_off)
    suc_span = find_last_token_between(src, y, z_off, s_off)

    motive_binder = %{
      name: x,
      qty: :affine,
      type_named: :nat,
      type_names: env_names(env),
      def_span: motive_span
    }

    suc_binder = %{
      name: y,
      qty: :affine,
      type_named: :nat,
      type_names: env_names(env),
      def_span: suc_span
    }

    cond do
      motive_span != nil and motive_span == tok_span ->
        {:binder, motive_binder, tok_span}

      suc_span != nil and suc_span == tok_span ->
        {:binder, suc_binder, tok_span}

      found = walk_node(e, se, env, tok_span, src, analysis) ->
        found

      found = walk_node(p, sp, [motive_binder | env], tok_span, src, analysis) ->
        found

      found = walk_node(z, sz, env, tok_span, src, analysis) ->
        found

      true ->
        walk_node(s, ss, [suc_binder | env], tok_span, src, analysis)
    end
  end

  defp walk_node({:munit, e, x, p, u}, {_loc, [se, sp, su]}, env, tok_span, src, analysis) do
    walk_simple_match(e, se, x, :unit, p, sp, [{u, su}], env, tok_span, src, analysis)
  end

  defp walk_node({:memp, e, x, p}, {_loc, [se, sp]}, env, tok_span, src, analysis) do
    walk_simple_match(e, se, x, :empty, p, sp, [], env, tok_span, src, analysis)
  end

  defp walk_node({:matom, e, x, p, bs}, {_loc, [se, sp | sbs]}, env, tok_span, src, analysis) do
    bodies = Enum.zip(Enum.map(bs, &elem(&1, 1)), sbs)
    walk_simple_match(e, se, x, :atom, p, sp, bodies, env, tok_span, src, analysis)
  end

  defp walk_node({tag, e, x, p, bs}, {_loc, [se, sp | sbs]}, env, tok_span, src, analysis)
       when tag in [:mdata, :mwbool, :mopt] do
    e_off = loc_to_byte(src, elem(se, 0))
    p_off = loc_to_byte(src, elem(sp, 0))
    motive_span = find_last_token_between(src, x, e_off, p_off)
    scrut_type = infer_simple_type(e, env, analysis) || match_default_type(tag, bs, analysis)

    motive_binder = %{
      name: x,
      qty: :affine,
      type_named: scrut_type,
      type_names: env_names(env),
      def_span: motive_span
    }

    cond do
      motive_span != nil and motive_span == tok_span ->
        {:binder, motive_binder, tok_span}

      found = walk_node(e, se, env, tok_span, src, analysis) ->
        found

      found = walk_node(p, sp, [motive_binder | env], tok_span, src, analysis) ->
        found

      true ->
        walk_data_branches(bs, sbs, p_off, scrut_type, env, tok_span, src, analysis)
    end
  end

  defp walk_node({:letp, e, a, b, body}, {loc, [se, sbody]}, env, tok_span, src, analysis) do
    node_off = loc_to_byte(src, loc)
    e_off = loc_to_byte(src, elem(se, 0))
    {a_span, b_span} = find_pair_binders(src, a, b, node_off, e_off)
    {ty_a, ty_b} = pair_component_types(infer_simple_type(e, env, analysis))

    ba = %{name: a, qty: :affine, type_named: ty_a, type_names: env_names(env), def_span: a_span}
    bb = %{name: b, qty: :affine, type_named: ty_b, type_names: env_names(env), def_span: b_span}

    cond do
      a_span != nil and a_span == tok_span ->
        {:binder, ba, tok_span}

      b_span != nil and b_span == tok_span ->
        {:binder, bb, tok_span}

      found = walk_node(e, se, env, tok_span, src, analysis) ->
        found

      true ->
        walk_node(body, sbody, [bb, ba | env], tok_span, src, analysis)
    end
  end

  defp walk_node({:pathp, x, ty, a, b}, {_loc, [sty, sa, sb]}, env, tok_span, src, analysis) do
    b_off = loc_to_byte(src, elem(sb, 0))
    ty_off = loc_to_byte(src, elem(sty, 0))
    binder_span = find_binder_token_between(src, x, b_off, ty_off)

    binder = %{
      name: x,
      qty: :reuse,
      type_named: {:var, "I"},
      type_names: env_names(env),
      def_span: binder_span
    }

    cond do
      binder_span != nil and binder_span == tok_span ->
        {:binder, binder, tok_span}

      found = walk_node(a, sa, env, tok_span, src, analysis) ->
        found

      found = walk_node(b, sb, env, tok_span, src, analysis) ->
        found

      true ->
        walk_node(ty, sty, [binder | env], tok_span, src, analysis)
    end
  end

  defp walk_node({:coe, r, s, i, a, e}, {_loc, [sr, ss, sa, se]}, env, tok_span, src, analysis) do
    s_off = loc_to_byte(src, elem(ss, 0))
    a_off = loc_to_byte(src, elem(sa, 0))
    binder_span = find_ivl_line_binder(src, i, s_off, a_off)

    binder = %{
      name: i,
      qty: :reuse,
      type_named: {:var, "I"},
      type_names: env_names(env),
      def_span: binder_span
    }

    cond do
      binder_span != nil and binder_span == tok_span ->
        {:binder, binder, tok_span}

      found = walk_node(r, sr, env, tok_span, src, analysis) ->
        found

      found = walk_node(s, ss, env, tok_span, src, analysis) ->
        found

      found = walk_node(a, sa, [binder | env], tok_span, src, analysis) ->
        found

      true ->
        walk_node(e, se, env, tok_span, src, analysis)
    end
  end

  defp walk_node(
         {:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c},
         {_loc, [sr, ss, sa, sx, su0, su1, sc]},
         env,
         tok_span,
         src,
         analysis
       ) do
    mk_ivl = fn bname, prev_s, body_s ->
      span =
        find_ivl_line_binder(
          src,
          bname,
          loc_to_byte(src, elem(prev_s, 0)),
          loc_to_byte(src, elem(body_s, 0))
        )

      {span,
       %{
         name: bname,
         qty: :reuse,
         type_named: {:var, "I"},
         type_names: env_names(env),
         def_span: span
       }}
    end

    {sj, bj} = mk_ivl.(j, ss, sa)
    {sk0, bk0} = mk_ivl.(k0, sx, su0)
    {sk1, bk1} = mk_ivl.(k1, su0, su1)
    {sjc, bjc} = mk_ivl.(jc, su1, sc)

    cond do
      sj != nil and sj == tok_span -> {:binder, bj, tok_span}
      sk0 != nil and sk0 == tok_span -> {:binder, bk0, tok_span}
      sk1 != nil and sk1 == tok_span -> {:binder, bk1, tok_span}
      sjc != nil and sjc == tok_span -> {:binder, bjc, tok_span}
      found = walk_node(r, sr, env, tok_span, src, analysis) -> found
      found = walk_node(s, ss, env, tok_span, src, analysis) -> found
      found = walk_node(a, sa, [bj | env], tok_span, src, analysis) -> found
      found = walk_node(x, sx, env, tok_span, src, analysis) -> found
      found = walk_node(u0, su0, [bk0 | env], tok_span, src, analysis) -> found
      found = walk_node(u1, su1, [bk1 | env], tok_span, src, analysis) -> found
      true -> walk_node(c, sc, [bjc | env], tok_span, src, analysis)
    end
  end

  defp walk_node({:plam, x, body}, {loc, [sbody]}, env, tok_span, src, analysis) do
    node_off = loc_to_byte(src, loc)
    body_off = loc_to_byte(src, elem(sbody, 0))
    binder_span = find_binder_token_between(src, x, node_off, body_off)

    binder = %{
      name: x,
      qty: :reuse,
      type_named: {:var, "I"},
      type_names: env_names(env),
      def_span: binder_span
    }

    if binder_span != nil and binder_span == tok_span do
      {:binder, binder, tok_span}
    else
      walk_node(body, sbody, [binder | env], tok_span, src, analysis)
    end
  end

  defp walk_node({:rwt, eq, x, p, body}, {_loc, [seq, sp, sbody]}, env, tok_span, src, analysis) do
    eq_off = loc_to_byte(src, elem(seq, 0))
    p_off = loc_to_byte(src, elem(sp, 0))
    motive_span = find_last_token_between(src, x, eq_off, p_off)
    eq_elem_ty = idt_elem_type(infer_simple_type(eq, env, analysis))

    binder = %{
      name: x,
      qty: :affine,
      type_named: eq_elem_ty,
      type_names: env_names(env),
      def_span: motive_span
    }

    cond do
      motive_span != nil and motive_span == tok_span ->
        {:binder, binder, tok_span}

      found = walk_node(eq, seq, env, tok_span, src, analysis) ->
        found

      found = walk_node(p, sp, [binder | env], tok_span, src, analysis) ->
        found

      true ->
        walk_node(body, sbody, env, tok_span, src, analysis)
    end
  end

  defp walk_node({:nu, x, f}, {loc, [sf]}, env, tok_span, src, analysis) do
    node_off = loc_to_byte(src, loc)
    f_off = loc_to_byte(src, elem(sf, 0))
    x_span = find_binder_token_between(src, x, node_off, f_off)

    binder = %{
      name: x,
      qty: :affine,
      type_named: :typ,
      type_names: env_names(env),
      def_span: x_span
    }

    if x_span != nil and x_span == tok_span do
      {:binder, binder, tok_span}
    else
      walk_node(f, sf, [binder | env], tok_span, src, analysis)
    end
  end

  defp walk_node(term, {_loc, kids}, env, tok_span, src, analysis) do
    children = Ast.children(term)

    if length(children) == length(kids) do
      Enum.zip(children, kids)
      |> Enum.find_value(fn {c, cs} ->
        walk_node(c, cs, env, tok_span, src, analysis)
      end)
    else
      nil
    end
  end

  defp walk_simple_match(e, se, x, ty, p, sp, bodies, env, tok_span, src, analysis) do
    e_off = loc_to_byte(src, elem(se, 0))
    p_off = loc_to_byte(src, elem(sp, 0))
    motive_span = find_last_token_between(src, x, e_off, p_off)

    binder = %{
      name: x,
      qty: :affine,
      type_named: ty,
      type_names: env_names(env),
      def_span: motive_span
    }

    cond do
      motive_span != nil and motive_span == tok_span ->
        {:binder, binder, tok_span}

      found = walk_node(e, se, env, tok_span, src, analysis) ->
        found

      found = walk_node(p, sp, [binder | env], tok_span, src, analysis) ->
        found

      true ->
        Enum.find_value(bodies, fn {b, sb} -> walk_node(b, sb, env, tok_span, src, analysis) end)
    end
  end

  defp walk_data_branches(bs, sbs, prev_off, scrut_type, env, tok_span, src, analysis) do
    Enum.zip(bs, sbs)
    |> Enum.reduce_while({prev_off, nil}, fn {{cname, binders, body}, sbody}, {after_off, nil} ->
      body_off = loc_to_byte(src, elem(sbody, 0))
      {ctor_span, binder_spans} = find_branch_header(src, cname, binders, after_off, body_off)
      field_types = ctor_field_types(cname, scrut_type, length(binders), analysis)

      binder_infos =
        Enum.zip([binders, binder_spans, field_types])
        |> Enum.map(fn {bname, bspan, {qty, fty}} ->
          %{
            name: bname,
            qty: qty,
            type_named: fty,
            type_names: env_names(env),
            def_span: bspan
          }
        end)

      found =
        cond do
          ctor_span != nil and ctor_span == tok_span ->
            lookup_global(cname, tok_span, analysis)

          matched = Enum.find(binder_infos, &(&1.def_span != nil and &1.def_span == tok_span)) ->
            {:binder, matched, tok_span}

          true ->
            branch_env = Enum.reverse(binder_infos) ++ env
            walk_node(body, sbody, branch_env, tok_span, src, analysis)
        end

      if found do
        {:halt, {body_off, found}}
      else
        {:cont, {body_off || after_off, nil}}
      end
    end)
    |> elem(1)
  end

  # -- Data / session parameter binders -------------------------------------

  defp find_data_param_binder(%{params: params, indices: indices}, word, tok_span, src, {a, b}) do
    slice = binary_part(src, a, max(b - a, 0))
    where_off = find_where_offset(slice, a) || b

    all_params = params ++ indices

    Enum.find_value(all_params, fn {q, x, ty} ->
      if x == word do
        binder_span = find_binder_token_between(src, x, a, where_off)

        %{
          name: x,
          qty: q,
          type_named: ty,
          type_names: param_names_before(all_params, x),
          def_span: binder_span || tok_span
        }
      else
        nil
      end
    end)
  end

  defp find_data_param_binder(_, _, _, _, _), do: nil

  defp param_names_before(params, target) do
    params
    |> Enum.take_while(fn {_q, x, _ty} -> x != target end)
    |> Enum.map(&elem(&1, 1))
    |> Enum.reverse()
  end

  defp find_session_param_binder(%{kind: :session, params: params}, word, tok_span, src, {a, b})
       when is_list(params) and params != [] do
    param_names = Enum.map(params, &Atom.to_string/1)

    if word in param_names do
      def_span = find_binder_token_between(src, word, a, b)

      %{
        name: word,
        qty: :affine,
        type_named: :nat,
        type_names: [],
        def_span: def_span || tok_span
      }
    else
      nil
    end
  end

  defp find_session_param_binder(_, _, _, _, _), do: nil

  # -- Global name lookup ----------------------------------------------------

  defp lookup_global(name, tok_span, analysis) do
    case find_decl_or_ctor(analysis.all_decls, name) do
      {:decl, decl} -> {:decl, decl, tok_span}
      {:ctor, data_decl, ctor} -> {:ctor, data_decl, ctor, tok_span}
      nil -> nil
    end
  end

  defp find_decl_or_ctor(decls, name) do
    # Prefer a non-doc, non-repr declaration first, then constructors, then repr.
    case Enum.find(decls, fn d ->
           Map.get(d, :kind) not in [:doc, :import, :move, :contract, :repr] and
             Map.get(d, :name) == name
         end) do
      nil ->
        case find_ctor_in_decls(decls, name) do
          {:ok, data_decl, ctor} ->
            {:ctor, data_decl, ctor}

          :error ->
            case Enum.find(decls, &(Map.get(&1, :kind) == :repr and Map.get(&1, :name) == name)) do
              nil -> nil
              repr -> {:decl, repr}
            end
        end

      decl ->
        {:decl, decl}
    end
  end

  defp find_ctor_in_decls(decls, name) do
    Enum.find_value(decls, :error, fn
      %{kind: :data, ctors: ctors} = d ->
        case Enum.find(ctors, &(&1.name == name)) do
          nil -> nil
          ctor -> {:ok, d, ctor}
        end

      _ ->
        nil
    end)
  end

  # -- Formatting hover markdown --------------------------------------------

  defp format_binder_hover(binder) do
    q =
      if binder.qty == :reuse and binder.type_named in [{:var, "I"}, :ivl],
        do: "",
        else: qty_prefix(binder.qty)

    type_str =
      case binder.type_named do
        nil -> "_"
        ty -> print_named(ty, binder.type_names)
      end

    "```muro\n#{q}#{binder.name} : #{type_str}\n```\n\nLocal binder"
  end

  defp format_ctor_hover(data_decl, ctor, analysis) do
    ty = print_ctor_type(data_decl.params, ctor)
    header = "```muro\n#{ctor.name} : #{ty}\n```"
    origin = origin_label(data_decl, analysis)

    parts =
      [header] ++
        if(is_binary(Map.get(ctor, :doc)), do: [ctor.doc], else: []) ++
        ["Constructor of `#{data_decl.name}`" <> origin]

    Enum.join(parts, "\n\n")
  end

  defp format_decl_hover(decl, analysis) do
    sig = format_decl_signature(decl)
    name = Map.get(decl, :name)
    origin = origin_label(decl, analysis)

    doc_line =
      if is_binary(name) and Map.get(decl, :file) in [nil, analysis.path] and
           Map.get(decl, :prelude) != true do
        Map.get(analysis.local_docs, name)
      else
        nil
      end

    axiom_line =
      if is_binary(name) and Map.get(decl, :file) in [nil, analysis.path] do
        case Map.get(analysis.axioms_by_name, name) do
          nil -> nil
          deps -> "Depends on axiom: `#{deps}`"
        end
      else
        nil
      end

    refusal_section =
      if is_binary(name) and Map.get(decl, :file) in [nil, analysis.path] do
        format_refusals(Map.get(analysis.refusals, name, []))
      else
        nil
      end

    parts =
      ["```muro\n#{sig}\n```"] ++
        if(is_binary(doc_line), do: [doc_line], else: []) ++
        if(origin != "", do: ["Defined in#{origin}"], else: []) ++
        if(is_binary(axiom_line), do: [axiom_line], else: []) ++
        if(is_binary(refusal_section), do: [refusal_section], else: [])

    Enum.join(parts, "\n\n")
  end

  defp format_decl_signature(%{kind: :data} = d) do
    unboxed = if Map.get(d, :unboxed), do: "unboxed ", else: ""
    params = Enum.map_join(d.params, " ", &format_param_binder/1)
    params_part = if params == "", do: "", else: " " <> params
    sort = print_indices_sort(d.indices, Enum.map(d.params, &elem(&1, 1)) |> Enum.reverse())
    "#{unboxed}data #{d.name}#{params_part} : #{sort}"
  end

  defp format_decl_signature(%{kind: :axiom, name: name, mode: mode, type: ty}) do
    "axiom #{name} : #{mode} #{print_named(ty)}"
  end

  defp format_decl_signature(%{kind: :param, name: name, mode: mode, type: ty}) do
    "param #{name} : #{mode} #{print_named(ty)}"
  end

  defp format_decl_signature(%{kind: :session, name: name, mult: mult, params: params}) do
    mark = if mult == :linear, do: "%1 ", else: ""
    ps = Enum.map_join(params, " ", fn p -> "(#{p} : Nat)" end)
    ps_part = if ps == "", do: "", else: " " <> ps
    "session #{mark}#{name}#{ps_part}"
  end

  defp format_decl_signature(%{kind: :conform, name: name, session: s}) do
    "conform #{name} : #{format_session_ref(s)}"
  end

  defp format_decl_signature(%{kind: :meet, name: name, left: l, right: r, buffer: buf}) do
    buf_part = if is_integer(buf), do: " buffer #{buf}", else: ""
    "meet #{name} : #{l} with #{r}#{buf_part}"
  end

  defp format_decl_signature(%{kind: :family, name: name, meeting: m, key: key} = d) do
    key_part = if is_binary(key), do: " of #{key}", else: ""

    marks =
      []
      |> then(fn acc -> if Map.get(d, :redeliver), do: acc ++ ["may redeliver"], else: acc end)
      |> then(fn acc -> if Map.get(d, :revert), do: acc ++ ["may revert"], else: acc end)

    marks_part = if marks == [], do: "", else: " " <> Enum.join(marks, " ")
    "family #{name} : #{m} per key#{key_part}#{marks_part}"
  end

  defp format_decl_signature(%{kind: :temporal, name: name, meeting: m}) do
    "temporal #{name} : #{m}"
  end

  defp format_decl_signature(%{kind: :choreography, name: name, roles: roles}) do
    "choreography #{name} (roles #{Enum.join(roles, ", ")})"
  end

  defp format_decl_signature(%{kind: :repr, name: name}), do: "repr #{name}"
  defp format_decl_signature(%{kind: :talk, name: name}), do: "talk #{name}"

  defp format_decl_signature(%{kind: :endpoint, name: name, session: s, scheme: sc}),
    do: "endpoint #{name} := #{s} at #{sc}"

  defp format_decl_signature(%{kind: :place, name: name}), do: "place #{name}"
  defp format_decl_signature(%{kind: :scheme, name: name}), do: "scheme #{name}"

  defp format_decl_signature(%{kind: :read, mark: m, name: name, endpoint: e, place: p}),
    do: "read #{m} #{name} : #{e} at #{p}"

  defp format_decl_signature(%{kind: :prefix, name: name, session: s}),
    do: "prefix #{name} : #{format_session_ref(s)}"

  defp format_decl_signature(%{kind: :seat, name: name, party: p, place: pl, talk: t}),
    do: "seat #{name} : #{p} at #{pl} in #{t}"

  defp format_decl_signature(%{kind: :link, name: name, mark: m, left: l, right: r, talk: t}),
    do: "link #{name} : #{m} #{l} with #{r} in #{t}"

  defp format_decl_signature(%{kind: :relay, name: name}), do: "def #{name} : evidence (endpoint)"

  defp format_decl_signature(%{name: name, mode: mode, type: ty} = d) do
    tag = if mode == :run and Map.get(d, :export) == false, do: "run internal", else: "#{mode}"
    "def #{name} : #{tag} #{print_named(ty)}"
  end

  defp format_decl_signature(d), do: symbol_name(d)

  defp format_refusals([]), do: nil

  defp format_refusals(refusals) do
    refusals
    |> Enum.map(fn %{text: text, explanation: expl, code: code} ->
      heading = if code == "out-of-fuel", do: "**Out of fuel**", else: "**Refused**"

      case expl do
        nil -> "#{heading}: `#{text}`"
        e -> "#{heading}: `#{text}`\n\n#{e}"
      end
    end)
    |> Enum.join("\n\n")
  end

  defp origin_label(%{prelude: true}, _analysis), do: " `prelude`"

  defp origin_label(%{file: file}, analysis)
       when is_binary(file) and file != analysis.path do
    if Std.std_id?(file) do
      " `#{file}`"
    else
      rel =
        case Path.relative_to_cwd(file) do
          ^file -> Path.basename(file)
          r -> r
        end

      " `#{rel}`"
    end
  end

  defp origin_label(_, _), do: ""

  defp markdown_hover(md, range) do
    hover = %{"contents" => %{"kind" => "markdown", "value" => md}}
    if range, do: Map.put(hover, "range", range), else: hover
  end

  # -- Target locations for Go to Definition ---------------------------------

  defp decl_target_location(decl, analysis, enc) do
    with {:ok, target_uri, target_src} <- decl_target_file(decl, analysis) do
      span = decl_byte_span(decl, target_src)

      range =
        case span do
          {a, b} ->
            name_span = find_decl_name_span(decl, target_src, {a, b})
            Position.byte_range_to_lsp(target_src, elem(name_span, 0), elem(name_span, 1), enc)

          nil ->
            case Map.get(decl, :loc) do
              {line, col} -> Position.point_range(target_src, {line, col}, enc)
              {_f, line, col} -> Position.point_range(target_src, {line, col}, enc)
              _ -> zero_range()
            end
        end

      %{"uri" => target_uri, "range" => range}
    else
      _ -> nil
    end
  end

  defp ctor_location(data_decl, ctor, analysis, enc) do
    with {:ok, target_uri, target_src} <- decl_target_file(data_decl, analysis) do
      span = decl_byte_span(data_decl, target_src)

      range =
        case span do
          {a, b} ->
            case Enum.find(ctor_spans(data_decl.ctors, target_src, {a, b}), fn {c, _, _} ->
                   c.name == ctor.name
                 end) do
              {_, _, {na, nb}} -> Position.byte_range_to_lsp(target_src, na, nb, enc)
              nil -> Position.byte_range_to_lsp(target_src, a, b, enc)
            end

          nil ->
            zero_range()
        end

      %{"uri" => target_uri, "range" => range}
    else
      _ -> nil
    end
  end

  defp decl_target_file(%{prelude: true}, analysis) do
    with {:ok, path} <- StdFiles.resolve("prelude", analysis.workspace_root) do
      {:ok, Uri.path_to_uri(path), Prelude.source()}
    end
  end

  defp decl_target_file(%{file: file}, analysis) when file in [nil, analysis.path] do
    {:ok, analysis.uri, analysis.src}
  end

  defp decl_target_file(%{file: file}, analysis) when is_binary(file) do
    with {:ok, path} <- StdFiles.resolve(file, analysis.workspace_root),
         {:ok, src} <- StdFiles.source_for(file, analysis.sources) do
      {:ok, Uri.path_to_uri(path), src}
    end
  end

  defp decl_target_file(_, analysis), do: {:ok, analysis.uri, analysis.src}

  defp import_target_location(%{path: imp_path}, analysis) do
    case Load.classify_import(imp_path) do
      {:std, name} ->
        with {:ok, path} <- StdFiles.resolve(Std.id(name), analysis.workspace_root) do
          %{"uri" => Uri.path_to_uri(path), "range" => zero_range()}
        else
          _ -> nil
        end

      {:pkg, name, rel} ->
        case Muro.Manifest.find_root(analysis.path) do
          nil ->
            nil

          root ->
            path = Path.join([root, "muro_deps", name | String.split(rel, "/")])

            if File.regular?(path) do
              %{"uri" => Uri.path_to_uri(path), "range" => zero_range()}
            else
              nil
            end
        end

      :relative ->
        path = Path.expand(imp_path, Path.dirname(analysis.path))

        if Map.has_key?(analysis.sources, path) or File.regular?(path) do
          %{"uri" => Uri.path_to_uri(path), "range" => zero_range()}
        else
          nil
        end

      _ ->
        nil
    end
  end

  # -- Printing named terms via Muro.Print -----------------------------------

  defp print_named(term, env_names \\ []) do
    case Ast.to_db(term, env_names) do
      {:ok, db} -> Print.term(db, env_names)
      {:error, _} -> inspect(term)
    end
  end

  defp print_ctor_type(params, %{type: ty}) do
    wrapped =
      Enum.reduce(Enum.reverse(params), ty, fn {q, x, a}, acc ->
        {:pi, q, a, x, acc}
      end)

    print_named(wrapped)
  end

  defp print_data_sort(%{params: params, indices: indices}) do
    sort =
      List.foldr(params ++ indices, :typ, fn {q, x, a}, acc ->
        {:pi, q, a, x, acc}
      end)

    print_named(sort)
  end

  defp print_indices_sort(indices, env_names) do
    sort =
      List.foldr(indices, :typ, fn {q, x, a}, acc ->
        {:pi, q, a, x, acc}
      end)

    print_named(sort, env_names)
  end

  defp format_param_binder({q, x, ty}) do
    "(#{qty_prefix(q)}#{x} : #{print_named(ty)})"
  end

  defp qty_prefix({:grade, c, t}), do: "(#{Muro.Grade.show(c)}, #{Muro.Grade.show(t)}) "
  defp qty_prefix(:erased), do: "-"
  defp qty_prefix(:reuse), do: "+"
  defp qty_prefix(:linear), do: "%1 "
  defp qty_prefix(_), do: ""

  defp format_session_ref({:dual, ref}), do: "dual #{format_session_ref(ref)}"
  defp format_session_ref({:call, name, _args}), do: to_string(name)
  defp format_session_ref(name) when is_binary(name), do: name
  defp format_session_ref(other), do: inspect(other)

  # -- Simple type helpers for pattern binders -------------------------------

  defp infer_simple_type({:var, name}, env, analysis) do
    case find_binder(env, name) do
      %{type_named: ty} when not is_nil(ty) ->
        ty

      _ ->
        case find_decl_or_ctor(analysis.all_decls, name) do
          {:decl, %{type: ty}} -> ty
          _ -> nil
        end
    end
  end

  defp infer_simple_type({:app, _, _} = app, env, analysis) do
    {head, args} = app_spine(app, [])

    case infer_simple_type(head, env, analysis) do
      nil -> nil
      head_ty -> apply_pi_type(head_ty, args)
    end
  end

  defp infer_simple_type({:papp, p, r}, env, analysis) do
    case infer_simple_type(p, env, analysis) do
      {:pathp, x, ty, _a, _b} -> subst_named(ty, x, r)
      _ -> nil
    end
  end

  defp infer_simple_type({:coe, _r, s, i, a, _e}, _env, _analysis), do: subst_named(a, i, s)

  defp infer_simple_type({:hcom, _r, _s, j, a, x, _k0, _u0, _k1, _u1, _jc, _c}, _env, _analysis),
    do: subst_named(a, j, x)

  defp infer_simple_type({:trunc, _a}, _env, _analysis), do: :typ
  defp infer_simple_type({:trec, _a, b, _h, _f, _e}, _env, _analysis), do: b
  defp infer_simple_type({:quot, _a, _r}, _env, _analysis), do: :typ
  defp infer_simple_type({:qind, _a, _r, b, _h, _f, _resp, e}, _env, _analysis), do: {:app, b, e}
  defp infer_simple_type({:pdiscr, _b, _p}, _env, _analysis), do: :empty

  defp infer_simple_type(:i0, _env, _analysis), do: {:var, "I"}
  defp infer_simple_type(:i1, _env, _analysis), do: {:var, "I"}
  defp infer_simple_type({:ann, _e, ty}, _env, _analysis), do: ty
  defp infer_simple_type(_, _, _), do: nil

  defp app_spine({:app, f, a}, acc), do: app_spine(f, [a | acc])
  defp app_spine(h, acc), do: {h, acc}

  defp apply_pi_type(ty, []), do: ty

  defp apply_pi_type({:pi, _q, _a, x, b}, [arg | rest]) do
    apply_pi_type(subst_named(b, x, arg), rest)
  end

  defp apply_pi_type(_other, _args), do: nil

  defp match_default_type(:mwbool, _bs, _analysis), do: {:word, :bool, []}
  defp match_default_type(:mopt, _bs, _analysis), do: nil

  defp match_default_type(:mdata, [{cname, _, _} | _], analysis) do
    case find_ctor_in_decls(analysis.all_decls, cname) do
      {:ok, %{name: dname, params: params}, _ctor} ->
        Enum.reduce(params, {:var, dname}, fn {_q, x, _a}, acc -> {:app, acc, {:var, x}} end)

      :error ->
        nil
    end
  end

  defp match_default_type(_, _, _), do: nil

  defp ctor_field_types(cname, scrut_type, arity, analysis) do
    cond do
      cname == "wsome" and arity == 1 ->
        case scrut_type do
          {:word, :opt, [elem_ty]} -> [{:affine, elem_ty}]
          {:word, {:optk, :u8}, []} -> [{:affine, {:word, {:ty, :u8}, []}}]
          {:word, {:optk, :u32}, []} -> [{:affine, {:word, {:ty, :u32}, []}}]
          {:word, {:optk, :u64}, []} -> [{:affine, {:word, {:ty, :u64}, []}}]
          {:word, {:optk, :i64}, []} -> [{:affine, :i64}]
          _ -> [{:affine, nil}]
        end

      true ->
        case find_ctor_in_decls(analysis.all_decls, cname) do
          {:ok, data_decl, ctor} ->
            param_subst = build_param_subst(data_decl, scrut_type)
            ty = apply_subst_map(ctor.type, param_subst)
            peel_fields(ty, arity, [])

          :error ->
            List.duplicate({:affine, nil}, arity)
        end
    end
  end

  defp build_param_subst(%{name: dname, params: params}, scrut_type)
       when not is_nil(scrut_type) do
    case app_spine(scrut_type, []) do
      {{:var, ^dname}, args} ->
        Enum.zip(params, args)
        |> Map.new(fn {{_q, x, _a}, arg} -> {x, arg} end)

      _ ->
        %{}
    end
  end

  defp build_param_subst(_, _), do: %{}

  defp peel_fields(_ty, 0, acc), do: Enum.reverse(acc)

  defp peel_fields({:pi, q, a, _x, b}, n, acc) when n > 0 do
    peel_fields(b, n - 1, [{q, a} | acc])
  end

  defp peel_fields(_other, n, acc), do: Enum.reverse(acc) ++ List.duplicate({:affine, nil}, n)

  defp pair_component_types({:prod, a, b}), do: {a, b}
  defp pair_component_types(_), do: {nil, nil}

  defp idt_elem_type({:idt, a, _l, _r}), do: a
  defp idt_elem_type(_), do: nil

  defp apply_subst_map(term, map) when map_size(map) == 0, do: term

  defp apply_subst_map(term, map) do
    Enum.reduce(map, term, fn {k, v}, acc -> subst_named(acc, k, v) end)
  end

  defp subst_named({:var, x}, x, val), do: val
  defp subst_named({:var, _} = t, _x, _val), do: t

  defp subst_named({tag, q, a, x, b}, x, val) when tag in [:pi, :lam],
    do: {tag, q, subst_named(a, x, val), x, b}

  defp subst_named({tag, q, a, y, b}, x, val) when tag in [:pi, :lam],
    do: {tag, q, subst_named(a, x, val), y, subst_named(b, x, val)}

  defp subst_named({:app, f, a}, x, val),
    do: {:app, subst_named(f, x, val), subst_named(a, x, val)}

  defp subst_named({:prod, a, b}, x, val),
    do: {:prod, subst_named(a, x, val), subst_named(b, x, val)}

  defp subst_named({:su, t}, x, val), do: {:su, subst_named(t, x, val)}

  defp subst_named({:idt, a, l, r}, x, val),
    do: {:idt, subst_named(a, x, val), subst_named(l, x, val), subst_named(r, x, val)}

  defp subst_named({:pathp, x, a, l, r}, x, val),
    do: {:pathp, x, a, subst_named(l, x, val), subst_named(r, x, val)}

  defp subst_named({:pathp, y, a, l, r}, x, val),
    do: {:pathp, y, subst_named(a, x, val), subst_named(l, x, val), subst_named(r, x, val)}

  defp subst_named({:plam, x, t}, x, _val), do: {:plam, x, t}
  defp subst_named({:plam, y, t}, x, val), do: {:plam, y, subst_named(t, x, val)}

  defp subst_named({:papp, p, r}, x, val),
    do: {:papp, subst_named(p, x, val), subst_named(r, x, val)}

  defp subst_named({:coe, r, s, i, a, e}, x, val) do
    a1 = if(i == x, do: a, else: subst_named(a, x, val))
    {:coe, subst_named(r, x, val), subst_named(s, x, val), i, a1, subst_named(e, x, val)}
  end

  defp subst_named({:hcom, r, s, j, a, y, k0, u0, k1, u1, jc, c}, x, val) do
    a1 = if(j == x, do: a, else: subst_named(a, x, val))
    u01 = if(k0 == x, do: u0, else: subst_named(u0, x, val))
    u11 = if(k1 == x, do: u1, else: subst_named(u1, x, val))
    c1 = if(jc == x, do: c, else: subst_named(c, x, val))

    {:hcom, subst_named(r, x, val), subst_named(s, x, val), j, a1, subst_named(y, x, val), k0,
     u01, k1, u11, jc, c1}
  end

  defp subst_named({:trunc, a}, x, val), do: {:trunc, subst_named(a, x, val)}
  defp subst_named({:tinc, a}, x, val), do: {:tinc, subst_named(a, x, val)}

  defp subst_named({:tsquash, a, b, r}, x, val),
    do: {:tsquash, subst_named(a, x, val), subst_named(b, x, val), subst_named(r, x, val)}

  defp subst_named({:trec, a, b, h, f, e}, x, val) do
    {:trec, subst_named(a, x, val), subst_named(b, x, val), subst_named(h, x, val),
     subst_named(f, x, val), subst_named(e, x, val)}
  end

  defp subst_named({:quot, a, r}, x, val),
    do: {:quot, subst_named(a, x, val), subst_named(r, x, val)}

  defp subst_named({:qcls, a}, x, val), do: {:qcls, subst_named(a, x, val)}

  defp subst_named({:qeq, a, b, rel, r}, x, val) do
    {:qeq, subst_named(a, x, val), subst_named(b, x, val), subst_named(rel, x, val),
     subst_named(r, x, val)}
  end

  defp subst_named({:qsquash, p, q, r}, x, val),
    do: {:qsquash, subst_named(p, x, val), subst_named(q, x, val), subst_named(r, x, val)}

  defp subst_named({:qind, a, r, b, h, f, resp, e}, x, val) do
    {:qind, subst_named(a, x, val), subst_named(r, x, val), subst_named(b, x, val),
     subst_named(h, x, val), subst_named(f, x, val), subst_named(resp, x, val),
     subst_named(e, x, val)}
  end

  defp subst_named({:pdiscr, b, p}, x, val),
    do: {:pdiscr, subst_named(b, x, val), subst_named(p, x, val)}

  defp subst_named({:stream, a}, x, val), do: {:stream, subst_named(a, x, val)}

  defp subst_named({:word, op, args}, x, val),
    do: {:word, op, Enum.map(args, &subst_named(&1, x, val))}

  defp subst_named(other, _x, _val), do: other

  # -- Token & span scanning helpers ----------------------------------------

  defp token_at_cursor(src, off) do
    n = byte_size(src)

    if n == 0 do
      nil
    else
      tokens = Lexer.tokenize(src)

      direct =
        Enum.find(tokens, fn {kind, s, e} ->
          kind not in [:whitespace, :comment] and off >= s and off < e
        end)

      case direct do
        nil ->
          # Standard LSP behavior: cursor immediately after an identifier (`foo|`).
          Enum.find(tokens, fn {kind, s, e} ->
            kind not in [:whitespace, :comment, :punctuation] and off == e and e > s
          end)

        tok ->
          tok
      end
    end
  end

  defp find_enclosing_decl(decls, byte_off) do
    Enum.find(decls, fn decl ->
      case Map.get(decl, :extent) do
        {a, b} when is_integer(a) and is_integer(b) -> byte_off >= a and byte_off < b
        _ -> false
      end
    end)
  end

  defp decl_byte_span(%{extent: {a, b}}, src) when is_integer(a) and is_integer(b) do
    Position.trimmed_extent(src, {a, b})
  end

  defp decl_byte_span(_, _), do: nil

  defp find_decl_name_span(%{name: name} = decl, src, {a, b}) when is_binary(name) do
    slice = binary_part(src, a, max(b - a, 0))
    tokens = slice |> Lexer.tokenize() |> Enum.reject(&(elem(&1, 0) in [:whitespace, :comment]))
    # Skip leading declaration keywords (e.g. `unboxed data`, `session %1`, `read stay`).
    skip_count = leading_keyword_count(decl, tokens, slice)
    rest = Enum.drop(tokens, skip_count)

    case Enum.find(rest, fn {_k, s, e} -> binary_part(slice, s, e - s) == name end) do
      {_k, s, e} -> {a + s, a + e}
      nil -> {a, min(a + byte_size(name), b)}
    end
  end

  defp find_decl_name_span(_decl, _src, {a, b}), do: {a, b}

  defp leading_keyword_count(%{kind: :data, unboxed: true}, _, _), do: 2
  defp leading_keyword_count(%{kind: :read}, _, _), do: 2

  defp leading_keyword_count(%{kind: :session}, tokens, slice) do
    case tokens do
      [_, {_, s, e} | _] ->
        if binary_part(slice, s, e - s) in ["%0", "%1"], do: 2, else: 1

      _ ->
        1
    end
  end

  defp leading_keyword_count(_, _, _), do: 1

  defp ctor_spans(ctors, src, {a, b}) do
    slice = binary_part(src, a, max(b - a, 0))
    where_off = find_where_offset(slice, a) || a
    after_slice = binary_part(src, where_off, max(b - where_off, 0))

    tokens =
      after_slice
      |> Lexer.tokenize()
      |> Enum.reject(&(elem(&1, 0) in [:whitespace, :comment]))

    starts = scan_ctor_starts(tokens, after_slice, where_off, 0, [])

    matched =
      Enum.map(ctors, fn ctor ->
        case Enum.find(starts, fn {cname, _span} -> cname == ctor.name end) do
          {_cname, name_span} -> {ctor, name_span}
          nil -> {ctor, {a, a}}
        end
      end)

    matched
    |> Enum.with_index()
    |> Enum.map(fn {{ctor, {ns, ne}}, idx} ->
      next_start =
        case Enum.at(matched, idx + 1) do
          {_next, {next_ns, _}} when next_ns > ns -> next_ns
          _ -> b
        end

      full_span = Position.trimmed_extent(src, {ns, next_start})
      {ctor, full_span, {ns, ne}}
    end)
  end

  defp find_ctor_at_name(%{ctors: ctors}, word, tok_span, src, {a, b}) do
    ctor_spans(ctors, src, {a, b})
    |> Enum.find_value(fn {ctor, _full, name_span} ->
      if ctor.name == word and name_span == tok_span, do: ctor
    end)
  end

  defp find_ctor_at_name(_, _, _, _, _), do: nil

  defp find_where_offset(slice, base) do
    slice
    |> Lexer.tokenize()
    |> Enum.find_value(fn
      {kind, s, e} when kind not in [:whitespace, :comment, :string] ->
        if binary_part(slice, s, e - s) == "where", do: base + e

      _ ->
        nil
    end)
  end

  defp scan_ctor_starts([], _slice, _base, _depth, acc), do: Enum.reverse(acc)

  defp scan_ctor_starts([{_, s, e} | rest], slice, base, depth, acc) do
    text = binary_part(slice, s, e - s)

    cond do
      text in ["(", "{", "["] ->
        scan_ctor_starts(rest, slice, base, depth + 1, acc)

      text in [")", "}", "]"] ->
        scan_ctor_starts(rest, slice, base, max(depth - 1, 0), acc)

      depth == 0 ->
        case rest do
          [{_, cs, ce} | tail] ->
            if binary_part(slice, cs, ce - cs) == ":" do
              scan_ctor_starts(tail, slice, base, 0, [{text, {base + s, base + e}} | acc])
            else
              scan_ctor_starts(rest, slice, base, 0, acc)
            end

          [] ->
            Enum.reverse(acc)
        end

      true ->
        scan_ctor_starts(rest, slice, base, depth, acc)
    end
  end

  defp find_binder_token_between(src, name, lo, hi)
       when is_integer(lo) and is_integer(hi) and lo < hi and is_binary(name) do
    hi = min(hi, byte_size(src))
    lo = max(lo, 0)
    slice = binary_part(src, lo, hi - lo)

    slice
    |> Lexer.tokenize()
    |> Enum.find_value(fn
      {kind, s, e} when kind not in [:whitespace, :comment, :string] ->
        if binary_part(slice, s, e - s) == name, do: {lo + s, lo + e}

      _ ->
        nil
    end)
  end

  defp find_binder_token_between(_, _, _, _), do: nil

  defp find_last_token_between(src, name, lo, hi)
       when is_integer(lo) and is_integer(hi) and lo < hi and is_binary(name) do
    hi = min(hi, byte_size(src))
    lo = max(lo, 0)
    slice = binary_part(src, lo, hi - lo)

    slice
    |> Lexer.tokenize()
    |> Enum.reduce(nil, fn
      {kind, s, e}, acc when kind not in [:whitespace, :comment, :string] ->
        if binary_part(slice, s, e - s) == name, do: {lo + s, lo + e}, else: acc

      _, acc ->
        acc
    end)
  end

  defp find_last_token_between(_, _, _, _), do: nil

  defp find_ivl_line_binder(src, name, lo, hi)
       when is_integer(lo) and is_integer(hi) and lo < hi and is_binary(name) do
    hi = min(hi, byte_size(src))
    lo = max(lo, 0)
    slice = binary_part(src, lo, hi - lo)

    tokens =
      slice
      |> Lexer.tokenize()
      |> Enum.reject(&(elem(&1, 0) in [:whitespace, :comment, :string]))

    lam_idx =
      tokens
      |> Enum.with_index()
      |> Enum.reduce(nil, fn {{_, s, e}, i}, acc ->
        if binary_part(slice, s, e - s) in ["λ", "lam"], do: i, else: acc
      end)

    case lam_idx && Enum.drop(tokens, lam_idx + 1) do
      [{_, ps, pe}, {_, bs, be} | _] ->
        cond do
          binary_part(slice, ps, pe - ps) == "(" and binary_part(slice, bs, be - bs) == name ->
            {lo + bs, lo + be}

          binary_part(slice, ps, pe - ps) == name ->
            {lo + ps, lo + pe}

          true ->
            find_last_token_between(src, name, lo, hi)
        end

      [{_, bs, be} | _] ->
        if binary_part(slice, bs, be - bs) == name,
          do: {lo + bs, lo + be},
          else: find_last_token_between(src, name, lo, hi)

      _ ->
        find_last_token_between(src, name, lo, hi)
    end
  end

  defp find_ivl_line_binder(_, _, _, _), do: nil

  defp find_pair_binders(src, a, b, lo, hi)
       when is_integer(lo) and is_integer(hi) and lo < hi do
    hi = min(hi, byte_size(src))
    lo = max(lo, 0)
    slice = binary_part(src, lo, hi - lo)

    tokens =
      slice
      |> Lexer.tokenize()
      |> Enum.reject(&(elem(&1, 0) in [:whitespace, :comment, :string]))

    a_span =
      Enum.find_value(tokens, fn {_, s, e} ->
        if binary_part(slice, s, e - s) == a, do: {lo + s, lo + e}
      end)

    after_a = if a_span, do: elem(a_span, 1) - lo, else: 0

    b_span =
      Enum.find_value(tokens, fn {_, s, e} ->
        if s >= after_a and binary_part(slice, s, e - s) == b, do: {lo + s, lo + e}
      end)

    {a_span, b_span}
  end

  defp find_pair_binders(_, _, _, _, _), do: {nil, nil}

  defp find_branch_header(src, cname, binders, lo, hi)
       when is_integer(lo) and is_integer(hi) and lo < hi do
    hi = min(hi, byte_size(src))
    lo = max(lo, 0)
    slice = binary_part(src, lo, hi - lo)

    tokens =
      slice
      |> Lexer.tokenize()
      |> Enum.reject(&(elem(&1, 0) in [:whitespace, :comment, :string]))

    # Scan backward from `=>` to locate `| cname b1 ... bn =>`.
    arrow_idx =
      tokens
      |> Enum.with_index()
      |> Enum.reduce(nil, fn {{_, s, e}, i}, acc ->
        if binary_part(slice, s, e - s) == "=>", do: i, else: acc
      end)

    prefix = if arrow_idx, do: Enum.take(tokens, arrow_idx), else: tokens

    bar_idx =
      prefix
      |> Enum.with_index()
      |> Enum.reduce(nil, fn {{_, s, e}, i}, acc ->
        if binary_part(slice, s, e - s) == "|", do: i, else: acc
      end)

    header_tokens = if bar_idx, do: Enum.drop(prefix, bar_idx + 1), else: prefix

    case header_tokens do
      [{_, cs, ce} | rest] ->
        ctor_span =
          if binary_part(slice, cs, ce - cs) == cname, do: {lo + cs, lo + ce}, else: nil

        binder_spans = match_binder_tokens(binders, rest, slice, lo)
        {ctor_span, binder_spans}

      [] ->
        {nil, List.duplicate(nil, length(binders))}
    end
  end

  defp find_branch_header(_, _cname, binders, _, _),
    do: {nil, List.duplicate(nil, length(binders))}

  defp match_binder_tokens([], _tokens, _slice, _base), do: []

  defp match_binder_tokens([name | names], [{_, s, e} | rest], slice, base) do
    if binary_part(slice, s, e - s) == name do
      [{base + s, base + e} | match_binder_tokens(names, rest, slice, base)]
    else
      [nil | match_binder_tokens(names, rest, slice, base)]
    end
  end

  defp match_binder_tokens([_ | names], [], slice, base) do
    [nil | match_binder_tokens(names, [], slice, base)]
  end

  # -- Utility helpers -------------------------------------------------------

  defp find_binder(env, name) do
    Enum.find(env, &(&1.name == name))
  end

  defp env_names(env), do: Enum.map(env, & &1.name)

  defp hole_at(holes, off) do
    Enum.find(holes, fn %{start_byte: a, end_byte: b} ->
      off >= a and off <= b
    end)
  end

  defp loc_to_byte(src, {line, col}) when is_integer(line) and is_integer(col) do
    Print.pos_to_byte(src, line, col)
  end

  defp loc_to_byte(_, _), do: nil

  defp span_to_lsp(src, {a, b}, enc), do: Position.byte_range_to_lsp(src, a, b, enc)

  defp clamped_selection_range(src, {sa, sb}, parent_range, enc) do
    sel = Position.byte_range_to_lsp(src, sa, sb, enc)
    if Position.range_contains?(parent_range, sel), do: sel, else: parent_range
  end

  defp clamp_span({sa, sb}, {a, b}) do
    sa = sa |> max(a) |> min(b)
    sb = sb |> max(sa) |> min(b)
    {sa, sb}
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

  defp zero_range do
    %{
      "start" => %{"line" => 0, "character" => 0},
      "end" => %{"line" => 0, "character" => 0}
    }
  end

  defp crash_survey(path, src, msg) do
    %{
      given: path,
      path: path,
      display: path,
      src: src,
      decls: [],
      outcome: :refused,
      checked: false,
      error: "internal checker error: #{msg}",
      failures: [],
      axioms: []
    }
  end
end
