defmodule Muro.Emit.FamilyOutline do
  @moduledoc """
  The hold graph of a checked book, as JSON and as Mermaid.

  `json/1` is one object. `families` is the families in book order.
  A meeting family names its kind and that kind's constructors, in
  declaration order, and one rule per constructor. A rule is `never`,
  `earlier`, `any`, `named`, or `once`. `while` and `until` are the kinds that
  rule names, each once, while then until. An `once` rule has an empty
  `while`, one `until` kind, and `node` `"once"`. A once step with no
  hold has an empty `until` too. A family without that
  step has no `node` field. A constructor marked `never reverted` has
  `"one_way": true` on that rule. A rule without the mark has no
  `one_way` field. A rule whose constructor carries `doc "…"`, and an
  `once` rule that carries one, has that string as a last `"doc"`
  field. A rule without one has no `"doc"` key. A choreography family has
  `range` `"choreography"`, `kind` null, and empty `constructors` and
  `rules`. `subject` is the meeting or the choreography. `marks` is
  `redeliver` and `revert`. `contracts` are the entries declared on
  that family, in book order, spelled the way `Muro.Contract.spell/1`
  spells them. `temporals` are the formulas whose meeting is that
  family, in book order. A formula that holds has `result` `"holds"`,
  `detail` null, and the state and transition counts. A formula that
  does not has `result` `"fails"`, `detail` the checker's message, and
  null counts. `depends_on` is the contract the formula relies on, or
  null. This function does not type-check the book. A checked emit
  (`Muro.emit_family_json/1`, `mix muro.emit --backend family-json`)
  refuses a formula that fails.

  The formulas of one family are judged on one search: the family is
  checked once, `Muro.Family.Graph.prepare/2` runs once when a formula
  needs the graph, and each formula reads that search, as `muro check`
  does. The search is dropped before the next family is read. The
  verdicts and counts are the ones `muro check` prints.

  `json/2` takes options. `judge: false` judges no formula and builds
  no graph: every `temporals` entry has `result` `"not judged"`,
  `detail` null, and null counts, and every other field is the text
  `json/1` writes. `verdicts:` is a map from a temporal declaration's
  name to the `{:ok, states, transitions}` a check of this same book
  already returned (`Muro.Check.family_verdicts/0`). A formula in that
  map is written from it and not judged again. A family whose formulas
  are all in it builds no graph.

  `mermaid/1` is one diagram per family. A meeting family is
  `flowchart LR`: a bare node for a constructor no edge touches, in
  constructor order, a stadium node for each `for every key` step, then
  one edge per named `while` and `until`, in the order the rule was
  written. A constructor with `doc "…"` is `id["name<br/>doc"]`,
  including one an edge touches, and that line is added in constructor
  order before the stadium nodes. A step with a doc is
  `id(["name<br/>doc"])`. A quote, a hash, a colon, a semicolon, an
  ampersand, a bracket, a parenthesis, a carriage return, or a newline
  in that text is a Mermaid entity code. The `<br/>` is not. With no
  doc the diagram is the text it was. The edge runs from the named
  constructor to the held constructor. The label is `while` or
  `until`. `never`, `earlier`, and `any` are not edges. A constructor
  marked `never reverted` is `class <kind> oneway`, and the diagram
  defines that class with a dashed stroke. A family with no such rule
  has neither line. A choreography family is a `sequenceDiagram`:
  participants in role order, then each
  message, and a choice as `Note over role: chooses label` followed by
  that branch. A colon, a semicolon, a hash, a carriage return, or a
  newline in a label is a Mermaid entity code (`#58;`, `#59;`, `#35;`,
  `#13;`, `#10;`). One family is the diagram alone. Several families are
  separated by a blank line, and each diagram starts with
  `%% family <name>`. A name that is not a Mermaid identifier is a JSON
  string.

  Both texts end with one newline. A book with no family is a JSON
  object whose only key is `families` and whose value is an empty
  array, pretty-printed with two spaces, and a Mermaid text that is
  only that newline.
  """

  @doc """
  The hold graph as pretty JSON. `{:ok, text}` or `{:error, message}`.

  `opts` is `judge:` (default `true`) and `verdicts:` (default `%{}`),
  as the module documentation describes. Any other option is ignored.
  """
  def json(book, opts \\ []) when is_list(book) and is_list(opts) do
    fams = families(book)
    judge = judge_mode(opts)

    case Enum.reduce_while(fams, [], fn family, acc ->
           case family_json(book, family, judge) do
             {:ok, obj} -> {:cont, [obj | acc]}
             {:error, _} = err -> {:halt, err}
           end
         end) do
      {:error, _} = err ->
        err

      objs ->
        {:ok, encode({:obj, [{"families", Enum.reverse(objs)}]}) |> finish()}
    end
  end

  @doc "The hold graph as Mermaid. `{:ok, text}` or `{:error, message}`."
  def mermaid(book) when is_list(book) do
    fams = families(book)
    label? = length(fams) > 1

    case Enum.reduce_while(fams, [], fn family, acc ->
           case diagram(book, family, label?) do
             {:ok, text} -> {:cont, [text | acc]}
             {:error, _} = err -> {:halt, err}
           end
         end) do
      {:error, _} = err -> err
      parts -> {:ok, parts |> Enum.reverse() |> Enum.join("\n\n") |> finish()}
    end
  end

  defp families(book), do: Enum.filter(book, &match?(%{kind: :family}, &1))

  defp judge_mode(opts) do
    if Keyword.get(opts, :judge, true) == false do
      :unjudged
    else
      case Keyword.get(opts, :verdicts, %{}) do
        verdicts when is_map(verdicts) -> {:judge, verdicts}
        _ -> {:judge, %{}}
      end
    end
  end

  defp family_json(book, %{key: nil, meeting: subject} = family, judge) do
    {:ok, family_obj(book, family, "choreography", subject, nil, [], [], judge)}
  end

  defp family_json(book, %{meeting: subject, key: key, rules: rules} = family, judge) do
    case constructor_rows(book, key) do
      {:ok, rows} ->
        docs = Map.new(rows, &{&1.name, Map.get(&1, :doc)})

        {:ok,
         family_obj(
           book,
           family,
           "meeting",
           subject,
           key,
           Enum.map(rows, & &1.name),
           Enum.map(rules, &rule_json(&1, docs)),
           judge
         )}

      {:error, _} = err ->
        err
    end
  end

  defp family_obj(book, family, range, subject, kind, ctors, rules, judge) do
    {:obj,
     [
       {"name", family.name},
       {"range", range},
       {"subject", subject},
       {"kind", kind},
       {"constructors", ctors},
       {"rules", rules},
       {"marks",
        {:obj,
         [
           {"redeliver", Map.get(family, :redeliver, false) == true},
           {"revert", Map.get(family, :revert, false) == true}
         ]}},
       {"contracts", contracts(book, family.name)},
       {"temporals", temporals(book, family, judge)}
     ]}
  end

  defp constructor_rows(book, key) do
    case Enum.find(book, &match?(%{kind: :data, name: ^key}, &1)) do
      %{ctors: ctors} when is_list(ctors) -> {:ok, ctors}
      _ -> {:error, "family kind #{key} is not a data declaration"}
    end
  end

  defp rule_json(rule, docs), do: rule_body(rule, docs)

  defp rule_body(%{ctor: ctor, hold: hold} = rule, docs) when hold in [:never, :earlier, :any] do
    rule_obj(ctor, Atom.to_string(hold), [], [], Map.get(docs, ctor), rule)
  end

  defp rule_body(%{ctor: ctor, hold: {:named, %{while: while, until: until}}} = rule, docs) do
    rule_obj(ctor, "named", while, until, Map.get(docs, ctor), rule)
  end

  defp rule_body(%{ctor: ctor, hold: {:once, %{until: until}}} = rule, _docs) do
    {:obj,
     put_doc(
       one_way_fields(
         [
           {"constructor", ctor},
           {"hold", "once"},
           {"while", []},
           {"until", if(is_nil(until), do: [], else: [until])},
           {"node", "once"}
         ],
         rule
       ),
       Map.get(rule, :doc)
     )}
  end

  # Absent when the rule is not marked, so an unmarked graph stays the
  # text it already was. The field sits before `"doc"`, which stays last.
  defp one_way_fields(fields, %{one_way: true}), do: fields ++ [{"one_way", true}]
  defp one_way_fields(fields, _rule), do: fields

  defp rule_obj(ctor, hold, while, until, doc, rule) do
    {:obj,
     put_doc(
       one_way_fields(
         [
           {"constructor", ctor},
           {"hold", hold},
           {"while", while},
           {"until", until}
         ],
         rule
       ),
       doc
     )}
  end

  defp put_doc(fields, text) when is_binary(text), do: fields ++ [{"doc", text}]
  defp put_doc(fields, _), do: fields

  defp contracts(book, name) do
    book
    |> Enum.filter(&match?(%{kind: :contract, family: ^name}, &1))
    |> Enum.map(fn %{entry: entry, skip: skip} ->
      {:obj, [{"entry", Muro.Contract.spell(entry)}, {"skip", skip == true}]}
    end)
  end

  defp temporals(book, family, judge) do
    name = family.name
    decls = Enum.filter(book, &match?(%{kind: :temporal, meeting: ^name}, &1))

    decls
    |> Enum.zip(verdicts(book, family, decls, judge))
    |> Enum.map(fn {decl, verdict} -> temporal_json(decl, verdict) end)
  end

  # One verdict per declaration, in book order. A formula a check
  # already judged is read from `known`. The rest share one family check
  # and at most one search, which is dropped when this family is written.
  defp verdicts(_book, _family, decls, :unjudged), do: Enum.map(decls, fn _ -> :not_judged end)

  defp verdicts(book, family, decls, {:judge, known}) do
    left = Enum.reject(decls, &known?(known, &1))

    judge =
      case left do
        [] ->
          fn _formula -> nil end

        _ ->
          status = Muro.Family.check_decl(book, family, nil)
          prep = prep(book, family, status, Enum.map(left, & &1.formula))
          &Muro.Family.judge_formula(book, family, &1, status, prep)
      end

    verdicts =
      Enum.map(decls, fn decl ->
        if known?(known, decl), do: Map.fetch!(known, decl.name), else: judge.(decl.formula)
      end)

    if left != [], do: :erlang.garbage_collect()
    verdicts
  end

  defp known?(known, %{name: name}) do
    case Map.get(known, name) do
      {:ok, _, _} -> true
      {:lemma, _} -> true
      _ -> false
    end
  end

  # The search `muro check` builds for a family: once, and only when a
  # well-formed formula needs the graph. `:skip` lets each formula refuse
  # on its own, as `Muro.Family.judge_formula/4` does.
  defp prep(book, family, :ok, formulas) do
    if Muro.Family.needs_graph?(book, family, formulas) do
      Muro.Family.Graph.prepare(book, family)
    else
      :skip
    end
  end

  defp prep(_book, _family, _status, _formulas), do: :skip

  defp temporal_json(%{name: name} = decl, verdict) do
    depends =
      case Map.get(decl, :relies) do
        nil -> nil
        entry -> Muro.Contract.spell(entry)
      end

    fields =
      case verdict do
        :not_judged ->
          [
            {"result", "not judged"},
            {"detail", nil},
            {"states", nil},
            {"transitions", nil}
          ]

        {:ok, states, transitions} when is_integer(states) and is_integer(transitions) ->
          [
            {"result", "holds"},
            {"detail", nil},
            {"states", states},
            {"transitions", transitions}
          ]

        {:lemma, lemma} when is_binary(lemma) ->
          [
            {"result", "holds"},
            {"detail", nil},
            {"states", nil},
            {"transitions", nil},
            {"lemma", lemma}
          ]

        {:error, message} ->
          [
            {"result", "fails"},
            {"detail", to_string(message)},
            {"states", nil},
            {"transitions", nil}
          ]

        other ->
          [
            {"result", "fails"},
            {"detail", inspect(other)},
            {"states", nil},
            {"transitions", nil}
          ]
      end

    {:obj, [{"name", name} | fields] ++ [{"depends_on", depends}]}
  end

  defp diagram(book, %{key: nil, name: name, meeting: subject}, label?) do
    case choreography(book, subject) do
      {:ok, choreo} -> {:ok, label(name, label?, sequence(choreo))}
      {:error, _} = err -> err
    end
  end

  defp diagram(book, %{key: key, name: name} = family, label?) do
    case constructor_rows(book, key) do
      {:ok, rows} -> {:ok, label(name, label?, flowchart(family, rows))}
      {:error, _} = err -> err
    end
  end

  defp choreography(book, name) do
    case Enum.find(book, &match?(%{kind: :choreography, name: ^name}, &1)) do
      nil -> {:error, "family range #{name} is not a choreography"}
      choreo -> {:ok, choreo}
    end
  end

  defp label(_name, false, body), do: body
  defp label(name, true, body), do: "%% family #{name}\n" <> body

  defp flowchart(family, rows) do
    edges = edges(family)
    touched = MapSet.new(Enum.flat_map(edges, fn {from, _mode, to} -> [from, to] end))

    # No doc: an untouched constructor is a bare id, in constructor
    # order, and a touched one contributes no line. A doc replaces
    # that bare id, or adds the line when an edge already names it.
    nodes =
      Enum.flat_map(rows, fn row ->
        name = row.name
        doc = Map.get(row, :doc)

        cond do
          is_binary(doc) -> [doc_node(name, doc, :rect)]
          MapSet.member?(touched, name) -> []
          true -> ["  " <> quote_id(name)]
        end
      end)

    lines =
      Enum.map(edges, fn {from, mode, to} ->
        "  #{quote_id(from)} -- #{mode} --> #{quote_id(to)}"
      end)

    body = Enum.join(["flowchart LR" | nodes ++ once_nodes(family) ++ lines], "\n")

    case oneway_lines(family) do
      [] -> body
      extra -> Enum.join([body | extra], "\n")
    end
  end

  # No line when no constructor is marked, so the diagram of every other
  # family stays the text it already was.
  defp oneway_lines(%{rules: rules}) do
    marked = for %{ctor: ctor, one_way: true} <- rules, do: ctor

    case marked do
      [] ->
        []

      ctors ->
        ["  classDef oneway stroke-dasharray: 4 3"] ++
          Enum.map(ctors, fn ctor -> "  class #{quote_id(ctor)} oneway" end)
    end
  end

  # A family with no `for every key` step contributes no line, so the
  # diagram of every other family stays the text it already was.
  defp once_nodes(%{rules: rules}) do
    Enum.flat_map(rules, fn
      %{ctor: name, hold: {:once, _}} = rule ->
        [once_line(name, Map.get(rule, :doc))]

      _ ->
        []
    end)
  end

  defp once_line(name, doc) when is_binary(doc) do
    "  #{quote_id(name)}([#{doc_label(name, doc)}])"
  end

  defp once_line(name, _) do
    "  #{quote_id(name)}([#{json_string(name)}])"
  end

  defp doc_node(name, doc, :rect) do
    "  #{quote_id(name)}[#{doc_label(name, doc)}]"
  end

  # The break is written after each half is escaped, so `<br/>` stays.
  defp doc_label(name, doc) do
    "\"" <> escape_label(name) <> "<br/>" <> escape_label(doc) <> "\""
  end

  defp escape_label(text) when is_binary(text) do
    text
    |> String.to_charlist()
    |> Enum.map_join(fn
      ?" -> "#34;"
      ?# -> "#35;"
      ?: -> "#58;"
      ?; -> "#59;"
      ?& -> "#38;"
      ?< -> "#60;"
      ?> -> "#62;"
      ?[ -> "#91;"
      ?] -> "#93;"
      ?( -> "#40;"
      ?) -> "#41;"
      ?\\ -> "\\\\"
      ?\r -> "#13;"
      ?\n -> "#10;"
      c -> <<c::utf8>>
    end)
  end

  defp edges(%{rules: rules}) do
    Enum.flat_map(rules, fn
      %{ctor: ctor, hold: {:named, %{while: while, until: until}}} = rule ->
        spans =
          case Map.get(rule, :at) do
            at when is_list(at) -> at
            _ -> Enum.map(while, &{:while, &1, nil}) ++ Enum.map(until, &{:until, &1, nil})
          end

        spans
        |> Enum.reduce({[], MapSet.new()}, fn {mode, dep, _loc}, {acc, seen} ->
          key = {mode, dep}

          if MapSet.member?(seen, key) do
            {acc, seen}
          else
            {acc ++ [{dep, mode_label(mode), ctor}], MapSet.put(seen, key)}
          end
        end)
        |> elem(0)

      %{ctor: ctor, hold: {:once, %{until: until}}} when is_binary(until) ->
        [{until, "until", ctor}]

      _ ->
        []
    end)
  end

  defp mode_label(:while), do: "while"
  defp mode_label(:until), do: "until"

  defp sequence(%{roles: roles, body: body}) do
    participants = Enum.map(roles, &("  participant " <> quote_id(&1)))
    Enum.join(["sequenceDiagram" | participants ++ walk(body)], "\n")
  end

  defp walk(:end), do: []

  defp walk({:comm, from, to, label, _ty, cont}) do
    ["  #{quote_id(from)}->>#{quote_id(to)}: #{sequence_label(label)}" | walk(cont)]
  end

  defp walk({:choice, role, branches}) do
    Enum.flat_map(branches, fn {label, g} ->
      ["  Note over #{quote_id(role)}: chooses #{sequence_label(label)}" | walk(g)]
    end)
  end

  # One pass, so an entity written for `#` is not scanned again.
  defp sequence_label(label) when is_binary(label) do
    label
    |> String.to_charlist()
    |> Enum.map_join(fn
      ?# -> "#35;"
      ?: -> "#58;"
      ?; -> "#59;"
      ?\r -> "#13;"
      ?\n -> "#10;"
      c -> <<c::utf8>>
    end)
  end

  defp quote_id(name) do
    if Regex.match?(~r/\A[A-Za-z_][A-Za-z0-9_]*\z/, name), do: name, else: json_string(name)
  end

  defp finish(text) do
    if String.ends_with?(text, "\n"), do: text, else: text <> "\n"
  end

  defp encode({:obj, []}, _indent), do: "{}"

  defp encode({:obj, pairs}, indent) do
    inner = indent + 2
    pad = String.duplicate(" ", inner)

    body =
      Enum.map_join(pairs, ",\n", fn {key, value} ->
        pad <> json_string(key) <> ": " <> encode(value, inner)
      end)

    "{\n" <> body <> "\n" <> String.duplicate(" ", indent) <> "}"
  end

  defp encode([], _indent), do: "[]"

  defp encode(list, indent) when is_list(list) do
    inner = indent + 2
    pad = String.duplicate(" ", inner)
    body = Enum.map_join(list, ",\n", fn item -> pad <> encode(item, inner) end)
    "[\n" <> body <> "\n" <> String.duplicate(" ", indent) <> "]"
  end

  defp encode(nil, _indent), do: "null"
  defp encode(true, _indent), do: "true"
  defp encode(false, _indent), do: "false"
  defp encode(n, _indent) when is_integer(n), do: Integer.to_string(n)
  defp encode(text, _indent) when is_binary(text), do: json_string(text)

  defp encode(value), do: encode(value, 0)

  defp json_string(text) when is_binary(text) do
    body =
      text
      |> String.to_charlist()
      |> Enum.map_join(fn
        ?" ->
          "\\\""

        ?\\ ->
          "\\\\"

        ?\n ->
          "\\n"

        ?\r ->
          "\\r"

        ?\t ->
          "\\t"

        c when c < 0x20 ->
          "\\u" <> String.downcase(String.pad_leading(Integer.to_string(c, 16), 4, "0"))

        c ->
          <<c::utf8>>
      end)

    "\"" <> body <> "\""
  end
end
