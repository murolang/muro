defmodule Muro.Family do
  @moduledoc """
  Checks a keyed family.

  The declaration is spec. It names one buffered meeting and a closed
  kind, and one rule for each constructor. `always`, `eventually`, and
  `leads_to` are decided on the fixed script in `Muro.Family.Graph`.
  A formula over a family that does not check is
  `skipped because <family> does not check`, and the formula is not walked.
  That search checks the generated dispatcher. The hold rules
  `held while earlier unresolved` and `held while any unresolved`,
  `withdraw` of a held instance, and `earlier_resolved` are proved in
  `agda/Muro/Family.agda`. Named-kind rules are `NamedHold` in that
  file. `Muro.Family.Step` is that step. The generator, the meeting
  steps, one retry then give-up, `fail stop`, and `resolved k init`
  are not.

  A family with no kind, `family rollout : plan per key`, ranges over a
  choreography. `Muro.ChoreoFamily` checks it and decides its formulas.
  """

  @run_msg "temporal formulas do not mention run definitions"

  @doc """
  `:ok` when the meeting is buffered and checks, the kind is closed, and
  each constructor has one rule. `{:error, message}` when the refusal
  has no location. `{:error, loc, message}` when a named kind is not a
  constructor, or the named holds form a cycle: `loc` is that kind's
  token. Neither message carries the declaration name.

  `status` is the meeting's recorded outcome: `:absent`, `:unchecked`,
  or `:ok`.
  """
  def check(book, %{key: nil} = family, _status) when is_list(book) do
    Muro.ChoreoFamily.check(book, family)
  end

  def check(book, %{meeting: meeting, key: key, rules: rules} = family, status)
      when is_list(book) do
    with :ok <- Muro.ChoreoFamily.not_choreography(book, meeting),
         :ok <- meeting_ok(meeting, status),
         :ok <- buffered(book, meeting),
         {:ok, data} <- closed_kind(book, key),
         :ok <- rules_ok(data, rules) do
      one_way_mark(family, rules)
    end
  end

  @doc false
  def check_decl(book, %{meeting: meeting} = family, fuel) when is_list(book) do
    check(book, family, meeting_status(book, meeting, fuel))
  end

  @doc """
  The success line `family <name>: <meeting> per key of <kind>`.

  A family marked `may redeliver` appends that mark. A family marked
  `may revert` appends that mark after it. The printed order is fixed
  even when the source writes `may revert` first. `may redeliver`
  widens the graph. `may revert` keeps a resolved row and adds a
  revert edge. Neither mark is a contract a formula depends on.
  """
  def line(%{key: nil} = family), do: Muro.ChoreoFamily.line(family)

  def line(%{name: name, meeting: meeting, key: key} = family) do
    redeliver = if Map.get(family, :redeliver, false), do: " may redeliver", else: ""
    revert = if Map.get(family, :revert, false), do: " may revert", else: ""
    "family #{name}: #{meeting} per key of #{key}#{redeliver}#{revert}"
  end

  @doc """
  The atom `Muro.Family.Step` uses for a constructor written in the book.

  The spelling is `Muro.Emit.elixir_atom_name/1`. `trace_picture/3`
  looks that atom up among this family's rules. A kind the trace names
  that is not one of those rules stays the string the file wrote, and
  `Step` refuses it with `{:kind, name}`.
  """
  def ctor_atom(name) when is_binary(name) do
    String.to_atom(Muro.Emit.elixir_atom_name(name))
  end

  @doc """
  The rule map `Muro.Family.Step` replays.

  Each constructor is `ctor_atom/1`. A named `while` or `until` is that
  same atom. `may revert` is `{{:mark, :revert}, true}`. `may redeliver`
  is not an entry: it widens the reachable graph, and a single replay
  does not take that edge. A `for every key` step is not an entry. The
  picture is the per-key rows.
  """
  def step_rules(%{rules: rules} = family) when is_list(rules) do
    map =
      rules
      |> Enum.reject(&match?(%{hold: {:once, _}}, &1))
      |> Map.new(&{ctor_atom(&1.ctor), step_hold(&1.hold)})

    map =
      if Map.get(family, :revert) do
        Map.put(map, {:mark, :revert}, true)
      else
        map
      end

    one_way = for %{ctor: ctor, one_way: true} <- rules, do: ctor_atom(ctor)

    if one_way == [] do
      map
    else
      Map.put(map, {:mark, :one_way}, MapSet.new(one_way))
    end
  end

  @doc """
  The rule map `trace_run/3` replays.

  `step_rules/1`, plus one entry for each `for every key` step:
  `{ctor_atom(name), {:once, %{until: ctor_atom(kind)}}}`. A once step
  with no hold is `{ctor_atom(name), {:once, %{until: nil}}}`.
  """
  def run_rules(%{rules: rules} = family) when is_list(rules) do
    once =
      Map.new(
        for %{hold: {:once, %{until: kind}}, ctor: name} <- rules do
          {ctor_atom(name), {:once, %{until: kind && ctor_atom(kind)}}}
        end
      )

    Map.merge(step_rules(family), once)
  end

  @doc """
  The hold graph of one family.

  One node per constructor of the key kind, in the order the data
  declaration writes them, then one node per `for every key` step.
  An edge runs from the named kind to the constructor the rule holds,
  the same direction as `--backend mermaid`. `while` and `until` are
  different edge kinds. The step's `until` is an edge from the named
  kind to the step, and that edge carries `every: true`. An `until`
  that names the step is an edge from the step to the constructor it
  holds. `never held`, `held while earlier unresolved`, and
  `held while any unresolved` are marks on the node. The view does
  not build the reachable-state graph and does not check the book.

  `lines` are the success lines `Muro.Check.temporal_lines/0` recorded
  for this book. A temporal whose meeting is this family is included,
  with the holds line and, when the checker printed one, the
  `depends on contract` line. A line is matched by the declaration's
  own name, so `front` does not take `front-before-worker`.

  `{:error, :unknown}` when no family has that name.
  `{:error, :choreography}` when the family has no kind.
  `{:error, :kind}` when the named data type is not in the book.

  A constructor written with `doc "…"` has that string as `:doc`. A
  constructor without one has no `:doc` key. A `for every key` step
  is a node, and its doc is `:doc` when the step carries one.
  """
  def view(book, name, lines \\ []) when is_list(book) and is_binary(name) and is_list(lines) do
    with {:ok, family} <- take_family(book, name),
         {:ok, data} <- take_kind(book, family) do
      {:ok, assemble(book, family, data, lines)}
    end
  end

  @doc """
  `Muro.Family.Step.picture/3` for one family in a book.

  Kind names in `events` may be the atoms `check_trace` writes or the
  constructor names the book writes. The rows come back with those
  constructor names. `waiting_on` kinds are spelled the same way.
  `{:error, :unknown}`, `{:error, :choreography}`, and `{:error, :kind}`
  are the refusals `view/3` uses. A refusal from the replay is
  `%{step: i, reason: reason, rows: rows}` with the rows spelled.
  `close_keys` is refused as `{:step, event}`. `trace_run/3` applies it.
  """
  def trace_picture(book, name, events)
      when is_list(book) and is_binary(name) and is_list(events) do
    with {:ok, family} <- take_family(book, name),
         {:ok, data} <- take_kind(book, family) do
      rules = step_rules(family)
      cast = Enum.map(events, &cast_event(&1, rules))
      kinds = Enum.map(data.ctors, &ctor_atom(&1.name))
      spell = Map.new(data.ctors, &{ctor_atom(&1.name), &1.name})

      case Muro.Family.Step.picture(rules, kinds, cast) do
        {:ok, rows} -> {:ok, spell_rows(rows, spell)}
        {:error, %{rows: rows} = err} -> {:error, %{err | rows: spell_rows(rows, spell)}}
        other -> other
      end
    end
  end

  @doc """
  A recorded run, including `close_keys` and a `for every key` step.

  The per-key rows are the classification `trace_picture/3` returns.
  The step is the `snapshot/2` row whose key is `:once`: held, open, or
  resolved, and `waiting_on` when it is held. `live` is that snapshot.
  Kind names are the constructor names in the book. A `for every key`
  step is the name the book wrote, including one `elixir_atom_name/1`
  rewrites. A family with no such step starts from `empty/0`, and
  `once` is `[]`. `picture/3` still refuses `close_keys`. The refusals
  of `view/3` are the same.
  A refusal from the replay keeps `rows`, `once`, and `live` from the
  state before the event.
  """
  def trace_run(book, name, events)
      when is_list(book) and is_binary(name) and is_list(events) do
    with {:ok, family} <- take_family(book, name),
         {:ok, data} <- take_kind(book, family) do
      rules = run_rules(family)
      cast = Enum.map(events, &cast_event(&1, rules))
      kinds = Enum.map(data.ctors, &ctor_atom(&1.name))
      spell = spell_of(data, family)

      case Muro.Family.Step.draw(rules, kinds, cast, boot_state(family)) do
        {:ok, drawn} ->
          {:ok, spell_pack(drawn, spell)}

        {:error, %{rows: _} = err} ->
          {:error, Map.merge(err, spell_pack(err, spell))}

        other ->
          other
      end
    end
  end

  defp step_hold(:never), do: :never
  defp step_hold(:earlier), do: :earlier
  defp step_hold(:any), do: :any

  defp step_hold({:named, %{while: while, until: until}}) do
    {:named, %{while: Enum.map(while, &ctor_atom/1), until: Enum.map(until, &ctor_atom/1)}}
  end

  defp take_family(book, name) do
    case Enum.find(book, &match?(%{kind: :family, name: ^name}, &1)) do
      nil -> {:error, :unknown}
      %{key: nil} -> {:error, :choreography}
      family -> {:ok, family}
    end
  end

  defp take_kind(book, %{key: key}) do
    case Enum.find(book, &match?(%{kind: :data, name: ^key}, &1)) do
      nil -> {:error, :kind}
      data -> {:ok, data}
    end
  end

  defp assemble(book, family, data, lines) do
    by_ctor = Map.new(family.rules, &{&1.ctor, &1})

    nodes =
      Enum.map(data.ctors, fn ctor ->
        rule = Map.get(by_ctor, ctor.name)

        node = %{
          ctor: ctor.name,
          mark: mark_of(rule),
          one_way: is_map(rule) and Map.get(rule, :one_way) == true,
          loc: rule && Map.get(rule, :loc)
        }

        put_doc(node, Map.get(ctor, :doc))
      end) ++ once_nodes(family)

    %{
      name: family.name,
      meeting: family.meeting,
      key: family.key,
      redeliver: Map.get(family, :redeliver, false) == true,
      revert: Map.get(family, :revert, false) == true,
      line: line(family),
      loc: Map.get(family, :loc),
      file: Map.get(family, :file),
      nodes: nodes,
      edges: Enum.flat_map(family.rules, &rule_edges/1),
      contracts: contract_rows(book, family.name),
      temporals: temporal_rows(book, family.name, lines)
    }
  end

  defp mark_of(nil), do: nil
  defp mark_of(%{hold: hold}) when hold in [:never, :earlier, :any], do: hold
  defp mark_of(%{hold: {:named, _}}), do: "named"
  defp mark_of(_rule), do: nil

  defp rule_edges(%{hold: {:named, %{while: while, until: until}}} = rule) do
    case Map.get(rule, :at) do
      at when is_list(at) and at != [] -> edges_from_at(rule, at)
      _ -> named_edges(rule, while, :while) ++ named_edges(rule, until, :until)
    end
  end

  defp rule_edges(%{hold: {:once, %{until: nil}}}), do: []

  defp rule_edges(%{hold: {:once, %{until: kind}}} = rule) do
    loc =
      Enum.find_value(Map.get(rule, :at, []), fn
        {:until, ^kind, loc} -> loc
        _ -> nil
      end) || Map.get(rule, :loc)

    [%{from: kind, to: rule.ctor, kind: :until, loc: loc, every: true}]
  end

  defp rule_edges(_rule), do: []

  defp edges_from_at(rule, at) do
    {edges, _seen} =
      Enum.reduce(at, {[], MapSet.new()}, fn {mode, name, loc}, {edges, seen} ->
        key = {mode, name}

        if MapSet.member?(seen, key) do
          {edges, seen}
        else
          edge = %{from: name, to: rule.ctor, kind: mode, loc: loc}
          {[edge | edges], MapSet.put(seen, key)}
        end
      end)

    Enum.reverse(edges)
  end

  defp named_edges(rule, names, mode) do
    Enum.map(names, fn name ->
      %{from: name, to: rule.ctor, kind: mode, loc: Map.get(rule, :loc)}
    end)
  end

  defp once_nodes(%{rules: rules}) do
    for %{ctor: name, hold: {:once, _}} = rule <- rules do
      node = %{ctor: name, mark: :once, node: "once", loc: Map.get(rule, :loc)}
      put_doc(node, Map.get(rule, :doc))
    end
  end

  defp put_doc(node, text) when is_binary(text), do: Map.put(node, :doc, text)
  defp put_doc(node, _), do: node

  defp boot_state(family) do
    case once_boot(family) do
      [] -> Muro.Family.Step.empty()
      once -> Muro.Family.Step.boot(once)
    end
  end

  defp once_boot(%{rules: rules}) do
    for %{hold: {:once, %{until: kind}}, ctor: name} <- rules do
      %{name: ctor_atom(name), until: kind && ctor_atom(kind)}
    end
  end

  # `put_new` keeps a constructor when `elixir_atom_name/1` folds a
  # once name onto that constructor's atom.
  defp spell_of(%{ctors: ctors}, %{rules: rules}) do
    spell = Map.new(ctors, &{ctor_atom(&1.name), &1.name})

    Enum.reduce(rules, spell, fn
      %{hold: {:once, _}, ctor: name}, acc -> Map.put_new(acc, ctor_atom(name), name)
      _, acc -> acc
    end)
  end

  defp spell_pack(%{rows: rows} = pack, spell) do
    %{
      rows: spell_rows(rows, spell),
      live: Enum.map(Map.get(pack, :live, []), &spell_live(&1, spell)),
      once: Enum.map(Map.get(pack, :once, []), &spell_live(&1, spell))
    }
  end

  defp spell_live(%{kind: _} = row, spell) do
    row = Map.update!(row, :kind, &spell_name(&1, spell))

    if Map.has_key?(row, :waiting_on) do
      Map.update!(row, :waiting_on, &spell_why(&1, spell))
    else
      row
    end
  end

  defp spell_why(%{kinds: kinds} = why, spell) when is_list(kinds) do
    %{why | kinds: Enum.map(kinds, &spell_name(&1, spell))}
  end

  defp spell_why(why, _spell), do: why

  defp contract_rows(book, name) do
    for %{kind: :contract, family: ^name} = entry <- book do
      %{
        entry: entry.entry,
        spell: Muro.Contract.spell(entry.entry),
        skip: Map.get(entry, :skip, false) == true,
        loc: Map.get(entry, :loc)
      }
    end
  end

  defp temporal_rows(book, name, lines) do
    for %{kind: :temporal, meeting: ^name} = decl <- book do
      {holds, relies} = formula_lines(decl.name, lines)
      %{name: decl.name, loc: Map.get(decl, :loc), line: holds, relies: relies}
    end
  end

  defp formula_lines(name, lines) do
    holds = Enum.find(lines, &String.starts_with?(&1, "temporal #{name}:"))
    relies = Enum.find(lines, &String.starts_with?(&1, "#{name}: depends on contract"))
    {holds, relies}
  end

  defp cast_event({:arrive, key, kind, index}, rules) do
    {:arrive, key, cast_kind(rules, kind), index}
  end

  defp cast_event(other, _rules), do: other

  defp cast_kind(_rules, kind) when is_atom(kind), do: kind

  defp cast_kind(rules, kind) when is_binary(kind) do
    spelled = Muro.Emit.elixir_atom_name(kind)

    Enum.find_value(rules, kind, fn
      {atom, _hold} when is_atom(atom) ->
        if Atom.to_string(atom) == spelled, do: atom

      _ ->
        nil
    end)
  end

  defp cast_kind(_rules, kind), do: kind

  defp spell_rows(rows, spell) do
    Enum.map(rows, fn row ->
      %{row | kinds: Enum.map(row.kinds, &spell_kind(&1, spell))}
    end)
  end

  defp spell_kind(cell, spell) do
    cell
    |> Map.update!(:name, &spell_name(&1, spell))
    |> Map.update!(:waiting, &spell_waiting(&1, spell))
  end

  defp spell_waiting(nil, _spell), do: nil

  defp spell_waiting(list, spell) when is_list(list) do
    Enum.map(list, fn
      %{kinds: kinds} = item ->
        %{item | kinds: Enum.map(kinds, &spell_name(&1, spell))}

      other ->
        other
    end)
  end

  defp spell_waiting(other, _spell), do: other

  defp spell_name(kind, spell) when is_atom(kind), do: Map.get(spell, kind, Atom.to_string(kind))
  defp spell_name(kind, _spell), do: kind

  @doc """
  `{:ok, states, transitions}` when `always`, `eventually`, or
  `leads_to` holds on the family graph. `{:error, "skipped because
  <family> does not check"}` when `status` is the family's refusal: the
  formula is not walked. `{:error, message}` when a binder or an atom
  is not, or the formula fails. The message has no location and no
  declaration name. A liveness failure is the path to the cycle, then
  `then forever`, then the state that cycle returns to.

  `status` is `check/3` or `check_decl/3`. The three-argument form
  checks the declaration, including its meeting. `prep` is a
  `Muro.Family.Graph` search shared by the declarations of one family,
  or `:auto` to build it here.
  """
  def judge_formula(book, family, formula) when is_list(book) do
    judge_formula(book, family, formula, check_decl(book, family, nil))
  end

  def judge_formula(book, family, formula, status) when is_list(book) do
    judge_formula(book, family, formula, status, :auto)
  end

  def judge_formula(book, %{key: nil} = family, formula, :ok, _prep) when is_list(book) do
    Muro.ChoreoFamily.judge_formula(book, family, formula)
  end

  def judge_formula(book, %{key: key} = family, formula, :ok, prep) when is_list(book) do
    with {:ok, data} <- closed_kind(book, key),
         :ok <- walk_formula(book, data, once_names(family), %{}, formula) do
      case match_lemma(family, formula) do
        nil -> decide(book, family, formula, prep)
        lemma -> {:lemma, lemma}
      end
    end
  end

  def judge_formula(_book, %{name: name}, _formula, {:error, _}, _prep) do
    {:error, "skipped because #{name} does not check"}
  end

  def judge_formula(_book, %{name: name}, _formula, {:error, _, _}, _prep) do
    {:error, "skipped because #{name} does not check"}
  end

  @doc """
  The checks `judge_formula/5` runs before it searches, and no search.

  `:ok` when `status` is `:ok` and every binder and atom of `formula`
  is one a family formula takes, so `judge_formula/5` would go on to
  decide it. The refusals are the messages `judge_formula/5` returns
  for the same formula. `muro emit --backend family-json --no-judge`
  reads this: the formula is not decided, and no graph is built.
  """
  def formula_ok(book, %{key: nil} = family, formula, :ok) when is_list(book) do
    Muro.ChoreoFamily.formula_ok(book, family, formula)
  end

  def formula_ok(book, %{key: key} = family, formula, :ok) when is_list(book) do
    with {:ok, data} <- closed_kind(book, key),
         :ok <- walk_formula(book, data, once_names(family), %{}, formula) do
      Muro.Family.Graph.shape(formula)
    end
  end

  def formula_ok(_book, %{name: name}, _formula, {:error, _}) do
    {:error, "skipped because #{name} does not check"}
  end

  def formula_ok(_book, %{name: name}, _formula, {:error, _, _}) do
    {:error, "skipped because #{name} does not check"}
  end

  defp decide(book, family, formula, :auto) do
    case Muro.Family.Graph.prepare(book, family) do
      {:ok, search} -> Muro.Family.Graph.decide(search, formula)
      {:error, _} = err -> err
    end
  end

  defp decide(_book, _family, formula, {:cone, _} = cone) do
    Muro.Family.Graph.decide_cone(cone, formula)
  end

  defp decide(_book, _family, formula, {:ok, search}) do
    Muro.Family.Graph.decide(search, formula)
  end

  defp decide(book, family, formula, :skip), do: decide(book, family, formula, :auto)

  defp decide(_book, _family, _formula, {:error, msg}), do: {:error, msg}

  defp formula?(formula), do: always?(formula) or eventually?(formula) or leads_to?(formula)

  defp always?({:forall, _, _, body}), do: always?(body)
  defp always?({:always, _}), do: true
  defp always?(_), do: false

  defp eventually?({:forall, _, _, body}), do: eventually?(body)
  defp eventually?({:eventually, _}), do: true
  defp eventually?(_), do: false

  defp leads_to?({:forall, _, _, body}), do: leads_to?(body)
  defp leads_to?({:leads_to, _, _}), do: true
  defp leads_to?(_), do: false

  @doc false
  # Universal `resolved k B` reads every counting instance of `B`. On a
  # fixed script where key `a` has only one instance of `B`, a formula
  # that holds without a matching `while` rule can fail as soon as a
  # second instance of `B` arrives (such as `front-before-worker` in
  # `examples/keyed-rollback.muro`). Return a note naming those kinds,
  # or `nil` when no unguarded single-instance universal `resolved`
  # occurs.
  def instance_count_note(_book, %{key: nil}, _decl), do: nil

  def instance_count_note(book, %{key: key, rules: rules} = family, %{
        name: name,
        formula: formula
      })
      when is_list(book) do
    with {:ok, %{ctors: ctors}} <- closed_kind(book, key) do
      kinds = positive_resolved_kinds(formula)

      if MapSet.size(kinds) == 0 do
        nil
      else
        script = Muro.Family.Graph.instances(book, family)
        keys = script |> Enum.map(& &1.key) |> Enum.uniq()
        counts = Enum.frequencies_by(script, &{&1.key, &1.kind})

        ctors_order = Enum.map(ctors, & &1.name)
        guarded = guarded_resolved_kind(formula, rules, ctors_order)

        # A key with fewer than two instances of `B` cannot show a later
        # `B` of that key beside a resolved one. Key `b` has no instance
        # of a constructor other than the first, so it counts too.
        thin =
          for ctor <- ctors_order,
              MapSet.member?(kinds, ctor) and ctor != guarded,
              few = Enum.filter(keys, &(Map.get(counts, {&1, ctor}, 0) < 2)),
              few != [],
              do: {ctor, Enum.map(few, &{&1, Map.get(counts, {&1, ctor}, 0)})}

        case thin do
          [] ->
            nil

          list ->
            parts = Enum.map(list, fn {ctor, few} -> "resolved #{ctor} has #{few_text(few)}" end)
            "#{name}: depends on script instance count (#{Enum.join(parts, "; ")})"
        end
      end
    else
      _ -> nil
    end
  end

  def instance_count_note(_book, _family, _decl), do: nil

  defp few_text(few) do
    few
    |> Enum.map(fn
      {key, 0} -> "no instance on key #{key}"
      {key, 1} -> "1 instance on key #{key}"
    end)
    |> Enum.join(" and ")
  end

  defp positive_resolved_kinds({:forall, _, _, body}), do: positive_resolved_kinds(body)
  defp positive_resolved_kinds({:always, prop}), do: pos_resolved(prop, true, MapSet.new())
  defp positive_resolved_kinds({:eventually, prop}), do: pos_resolved(prop, true, MapSet.new())

  defp positive_resolved_kinds({:leads_to, p, q}) do
    acc = pos_resolved(p, false, MapSet.new())
    pos_resolved(q, true, acc)
  end

  defp positive_resolved_kinds(_), do: MapSet.new()

  defp pos_resolved({:always, p}, pol, acc), do: pos_resolved(p, pol, acc)
  defp pos_resolved({:not, p}, pol, acc), do: pos_resolved(p, not pol, acc)

  defp pos_resolved({op, p, q}, pol, acc) when op in [:and, :or] do
    pos_resolved(q, pol, pos_resolved(p, pol, acc))
  end

  defp pos_resolved({:imp, p, q}, pol, acc) do
    pos_resolved(q, pol, pos_resolved(p, not pol, acc))
  end

  defp pos_resolved({:resolved, _k, kind}, true, acc), do: MapSet.put(acc, kind)
  defp pos_resolved(_other, _pol, acc), do: acc

  defp guarded_resolved_kind(formula, rules, ctors_order) do
    case peel_key_foralls(formula, MapSet.new()) do
      {keys, {:always, {:imp, {:opened, k, a}, {:resolved, k, b}}}} ->
        if MapSet.member?(keys, k) do
          case Enum.find(rules, &(&1.ctor == a)) do
            %{hold: {:named, %{while: while}}} ->
              if b in while, do: b, else: nil

            %{hold: :earlier} ->
              if precedes?(ctors_order, b, a), do: b, else: nil

            _ ->
              nil
          end
        else
          nil
        end

      _ ->
        nil
    end
  end

  defp peel_key_foralls({:forall, var, {:dat, "key", []}, body}, keys) do
    peel_key_foralls(body, MapSet.put(keys, var))
  end

  defp peel_key_foralls(body, keys), do: {keys, body}

  defp precedes?(order, first, second) do
    i = Enum.find_index(order, &(&1 == first))
    j = Enum.find_index(order, &(&1 == second))
    is_integer(i) and is_integer(j) and i < j
  end

  @doc false
  # Exact syntactic matcher onto the proved safety lemmas in
  # `agda/Muro/Family/Unified.agda`. Returns the Agda theorem name when
  # the formula's shape and the family's rules match a proved lemma, or
  # `nil` when the formula must go to the search.
  def match_lemma(%{key: nil}, _formula), do: nil

  def match_lemma(%{rules: rules} = family, formula) when is_list(rules) do
    once = once_names(family)

    case peel_key_foralls(formula, MapSet.new()) do
      {keys, {:always, prop}} -> match_lemma_prop(prop, keys, rules, once)
      _ -> nil
    end
  end

  def match_lemma(_family, _formula), do: nil

  defp match_lemma_prop({:imp, {:opened, k, a}, {:some_resolved, k, b}}, keys, rules, once) do
    if MapSet.member?(keys, k) and not MapSet.member?(once, b) and waits_until?(rules, a, b),
      do: "Muro.Family.Unified.until-open",
      else: nil
  end

  defp match_lemma_prop({:imp, {:some_resolved, k, a}, {:some_resolved, k, b}}, keys, rules, once) do
    if MapSet.member?(keys, k) and not MapSet.member?(once, b) and waits_until?(rules, a, b),
      do: "Muro.Family.Unified.until-resolved",
      else: nil
  end

  defp match_lemma_prop({:imp, {:opened, k, a}, {:resolved_once, s}}, keys, rules, once) do
    if MapSet.member?(keys, k) and MapSet.member?(once, s) and waits_until?(rules, a, s),
      do: "Muro.Family.Unified.until-once-open",
      else: nil
  end

  defp match_lemma_prop({:imp, {:some_resolved, k, a}, {:resolved_once, s}}, keys, rules, once) do
    if MapSet.member?(keys, k) and MapSet.member?(once, s) and waits_until?(rules, a, s),
      do: "Muro.Family.Unified.until-once-resolved",
      else: nil
  end

  defp match_lemma_prop(
         {:imp, {:and, {:opened_once, s}, {:member, k}}, {:some_resolved, k, b}},
         keys,
         rules,
         _once
       ) do
    if MapSet.member?(keys, k) and once_until?(rules, s, b),
      do: "Muro.Family.Unified.once-every-open",
      else: nil
  end

  defp match_lemma_prop(
         {:imp, {:and, {:member, k}, {:opened_once, s}}, {:some_resolved, k, b}},
         keys,
         rules,
         _once
       ) do
    if MapSet.member?(keys, k) and once_until?(rules, s, b),
      do: "Muro.Family.Unified.once-every-open",
      else: nil
  end

  defp match_lemma_prop(
         {:imp, {:and, {:resolved_once, s}, {:member, k}}, {:some_resolved, k, b}},
         keys,
         rules,
         _once
       ) do
    if MapSet.member?(keys, k) and once_until?(rules, s, b),
      do: "Muro.Family.Unified.once-every-resolved",
      else: nil
  end

  defp match_lemma_prop(
         {:imp, {:and, {:member, k}, {:resolved_once, s}}, {:some_resolved, k, b}},
         keys,
         rules,
         _once
       ) do
    if MapSet.member?(keys, k) and once_until?(rules, s, b),
      do: "Muro.Family.Unified.once-every-resolved",
      else: nil
  end

  defp match_lemma_prop(_prop, _keys, _rules, _once), do: nil

  defp waits_until?(rules, ctor, target) do
    case Enum.find(rules, &(&1.ctor == ctor)) do
      %{hold: {:named, %{until: until}}} when is_list(until) -> target in until
      _ -> false
    end
  end

  defp once_until?(rules, step, target) do
    case Enum.find(rules, &(&1.ctor == step)) do
      %{hold: {:once, %{until: ^target}}} when is_binary(target) -> true
      _ -> false
    end
  end

  @doc false
  def needs_graph?(book, %{key: nil}, formulas) when is_list(book) and is_list(formulas),
    do: false

  def needs_graph?(book, %{key: key} = family, formulas)
      when is_list(book) and is_list(formulas) do
    case closed_kind(book, key) do
      {:ok, data} ->
        once = once_names(family)

        Enum.any?(formulas, fn formula ->
          formula?(formula) and walk_formula(book, data, once, %{}, formula) == :ok and
            match_lemma(family, formula) == nil
        end)

      _ ->
        false
    end
  end

  @doc false
  # The built-in obligation of each `for every key` step. A family
  # without one is `:ok` and prints only `line/1`. The extra lines are
  # the step and the vacuous empty set. They are printed even when the
  # script never closes an empty set. A once step with no hold has no
  # obligation and one line, `<name>: once, open from the start`.
  #
  # `prep` is the search `Muro.Check` already built for this family's
  # formulas, `{:ok, search}`, so the obligation reads that graph and
  # does not build it again. `:auto` builds it here. `:unjudged` is
  # `muro emit --backend family-json --no-judge`: the lines are kept and
  # the obligation is not searched.
  def discharge(book, family, prep \\ :auto)

  def discharge(_book, %{key: nil}, _prep), do: :ok

  def discharge(book, family, prep) do
    case once_lines(family) do
      [] ->
        :ok

      lines ->
        if held_once?(family),
          do: held_discharge(book, family, lines, prep),
          else: {:notes, lines}
    end
  end

  defp held_once?(%{rules: rules}) do
    Enum.any?(rules, &match?(%{hold: {:once, %{until: kind}}} when is_binary(kind), &1))
  end

  defp held_discharge(_book, _family, lines, :unjudged), do: {:notes, lines}

  # Every `for every key` step's obligation is proved for any number of
  # keys and instances by `Muro.Family.Unified.once-every-obligation`, so
  # no family search is needed to discharge it.
  defp held_discharge(_book, family, lines, _prep) do
    {:notes, lines ++ obligation_lemma_lines(family)}
  end

  defp obligation_lemma_lines(%{rules: rules}) when is_list(rules) do
    for %{ctor: name, hold: {:once, %{until: kind}}} <- rules, is_binary(kind) do
      "#{name}: for every key holds by the hold rule (Muro.Family.Unified.once-every-obligation)"
    end
  end

  defp obligation_lemma_lines(_family), do: []

  @doc false
  def once_lines(%{rules: rules}) when is_list(rules) do
    Enum.flat_map(rules, fn
      %{ctor: name, hold: {:once, %{until: nil}}} ->
        ["#{name}: once, open from the start"]

      %{ctor: name, hold: {:once, %{until: kind}}} ->
        [
          "#{name}: once, held until #{kind} resolved for every key",
          "#{name}: an empty closed set opens it"
        ]

      _ ->
        []
    end)
  end

  def once_lines(_family), do: []

  defp once_names(%{rules: rules}) when is_list(rules) do
    MapSet.new(for %{hold: {:once, _}, ctor: name} <- rules, do: name)
  end

  defp once_names(_family), do: MapSet.new()

  defp meeting_ok(name, :absent), do: {:error, "unknown meeting #{name}"}
  defp meeting_ok(name, :unchecked), do: {:error, "skipped because #{name} does not check"}
  defp meeting_ok(_name, :ok), do: :ok

  defp meeting_status(book, name, fuel) do
    case Enum.find(book, &match?(%{kind: :meet, name: ^name}, &1)) do
      nil ->
        :absent

      meet ->
        case Muro.Check.check_def(book, meet, fuel) do
          :ok -> :ok
          {:note, _} -> :ok
          {:notes, _} -> :ok
          {:graph, _, _, _} -> :ok
          {:choreo, _} -> :ok
          {:error, _} -> :unchecked
        end
    end
  end

  defp buffered(book, name) do
    case Enum.find(book, &match?(%{kind: :meet, name: ^name}, &1)) do
      %{buffer: n} when is_integer(n) -> :ok
      %{kind: :meet} -> {:error, "family needs a buffered meeting"}
      _ -> {:error, "unknown meeting #{name}"}
    end
  end

  defp closed_kind(book, name) do
    case Enum.find(book, &(&1[:kind] == :data and &1.name == name)) do
      nil ->
        {:error, "unknown data type #{name}"}

      %{params: params, ctors: ctors} = data ->
        if ctors != [] and Enum.all?(ctors, &nullary?(&1, data)) and params_closed?(params) do
          {:ok, data}
        else
          {:error, "family over #{name} is not a closed kind"}
        end
    end
  end

  # The same stub `forall` uses. Parameters are allowed.
  defp params_closed?(_params), do: true

  defp nullary?(%{type: ty}, %{params: params}) do
    nullary_after?(ty, length(params))
  end

  defp nullary_after?({:pi, _, _, _, body}, n) when n > 0, do: nullary_after?(body, n - 1)
  defp nullary_after?({:pi, _, _, _, _}, 0), do: false
  defp nullary_after?(_, 0), do: true
  defp nullary_after?(_, _), do: false

  @atom_msg "a family formula names opened, held, resolved, earlier_resolved, some_resolved, or member"

  defp rules_ok(%{name: type_name, ctors: ctors} = data, rules) do
    {once, per_key} = Enum.split_with(rules, &match?(%{hold: {:once, _}}, &1))

    with :ok <- once_ok(data, once) do
      names = MapSet.new(ctors, & &1.name)

      case rule_walk(per_key, type_name, names, MapSet.new()) do
        {:error, _} = err ->
          err

        {:ok, seen} ->
          case unknown_kind(data, rules) do
            {:error, _, _} = err ->
              err

            nil ->
              case Enum.find(ctors, fn ctor -> not MapSet.member?(seen, ctor.name) end) do
                nil -> hold_cycles(data, rules)
                %{name: missing} -> {:error, "no rule for #{missing}"}
              end
          end
      end
    end
  end

  defp once_ok(%{name: type_name, ctors: ctors}, once) do
    names = MapSet.new(ctors, & &1.name)

    Enum.reduce_while(once, MapSet.new(), fn %{ctor: ctor} = rule, seen ->
      cond do
        MapSet.member?(names, ctor) ->
          {:halt, {:error, Map.get(rule, :loc), "#{ctor} is a constructor of #{type_name}"}}

        MapSet.member?(seen, ctor) ->
          {:halt, {:error, "duplicate rule for #{ctor}"}}

        true ->
          {:cont, MapSet.put(seen, ctor)}
      end
    end)
    |> case do
      %MapSet{} -> :ok
      other -> other
    end
  end

  # A named kind points at its own token. The rule's constructor still
  # uses the declaration location, from `family_report`.
  defp unknown_kind(%{name: type_name, ctors: ctors}, rules) do
    names = MapSet.new(ctors, & &1.name)
    once_names = MapSet.new(for %{hold: {:once, _}, ctor: name} <- rules, do: name)

    Enum.find_value(rules, fn rule ->
      once_rule? = match?(%{hold: {:once, _}}, rule)

      Enum.find_value(Map.get(rule, :at, []), fn {mode, name, loc} ->
        cond do
          MapSet.member?(names, name) ->
            nil

          not once_rule? and mode == :until and MapSet.member?(once_names, name) ->
            nil

          MapSet.member?(once_names, name) and once_rule? ->
            {:error, loc, "#{name} is a once step"}

          MapSet.member?(once_names, name) ->
            {:error, loc, "#{name} is a once step; while names a constructor"}

          true ->
            {:error, loc, "#{name} is not a constructor of #{type_name}"}
        end
      end)
    end)
  end

  # Both `while` and `until` are edges. One cycle is enough. It is
  # rotated so the earliest constructor is first, then closed.
  defp hold_cycles(%{ctors: ctors}, rules) do
    once_names = for %{hold: {:once, _}, ctor: name} <- rules, do: name
    order = Enum.map(ctors, & &1.name) ++ once_names
    index = Map.new(Enum.with_index(order))
    edges = Map.new(rules, &{&1.ctor, dep_edges(&1)})

    case cycle_from(order, edges, %{}) do
      nil ->
        :ok

      {:cycle, nodes} ->
        {shown, loc} = canon_cycle(nodes, edges, index)
        {:error, loc, "hold cycle " <> Enum.join(shown, ", ")}
    end
  end

  defp dep_edges(%{hold: {:once, %{until: nil}}}), do: []

  defp dep_edges(%{hold: {:once, %{until: kind}}} = rule) do
    loc =
      Enum.find_value(Map.get(rule, :at, []), fn
        {:until, ^kind, loc} -> loc
        _ -> nil
      end)

    [{kind, loc}]
  end

  defp dep_edges(%{hold: {:named, %{while: while, until: until}}} = rule) do
    locs =
      Enum.reduce(Map.get(rule, :at, []), %{}, fn {_mode, name, loc}, acc ->
        Map.put_new(acc, name, loc)
      end)

    for name <- Enum.uniq(while ++ until), do: {name, Map.get(locs, name)}
  end

  defp dep_edges(_rule), do: []

  defp cycle_from(nodes, edges, color) do
    Enum.reduce_while(nodes, color, fn node, color ->
      if Map.get(color, node, :white) == :white do
        case paint(node, edges, color, []) do
          {:cycle, _nodes} = found -> {:halt, found}
          color -> {:cont, color}
        end
      else
        {:cont, color}
      end
    end)
    |> case do
      {:cycle, _nodes} = found -> found
      _color -> nil
    end
  end

  defp paint(node, edges, color, stack) do
    color = Map.put(color, node, :gray)
    stack = [node | stack]

    Enum.reduce_while(Map.get(edges, node, []), color, fn {dep, _loc}, color ->
      case Map.get(color, dep, :white) do
        :gray ->
          {:halt, {:cycle, unwind(stack, dep)}}

        :black ->
          {:cont, color}

        :white ->
          case paint(dep, edges, color, stack) do
            {:cycle, _} = found -> {:halt, found}
            color -> {:cont, color}
          end
      end
    end)
    |> case do
      {:cycle, _} = found -> found
      color -> Map.put(color, node, :black)
    end
  end

  # `stack` is newest-first. The result runs from `dep` along the edges
  # back to the node that pointed at `dep`, and does not repeat `dep`.
  defp unwind(stack, dep) do
    {newer, _} = Enum.split_while(stack, &(&1 != dep))
    [dep | Enum.reverse(newer)]
  end

  defp canon_cycle(nodes, edges, index) do
    start = Enum.min_by(nodes, &Map.fetch!(index, &1))
    {left, right} = Enum.split_while(nodes, &(&1 != start))
    rotated = right ++ left
    last = List.last(rotated)
    {rotated ++ [start], edge_loc(edges, last, start)}
  end

  defp edge_loc(edges, from, to) do
    Enum.find_value(Map.get(edges, from, []), fn
      {^to, loc} -> loc
      _ -> nil
    end)
  end

  # Every kind of an unmarked family is already one-way. The trailer is
  # an exception on a family marked `may revert`, so it is refused there.
  defp one_way_mark(family, rules) do
    case Enum.find(rules, &(&1[:one_way] == true)) do
      nil ->
        :ok

      rule ->
        if Map.get(family, :revert) == true do
          :ok
        else
          {:error, Map.get(rule, :one_way_loc) || Map.get(rule, :loc),
           "never reverted needs may revert: every kind is already one-way"}
        end
    end
  end

  defp rule_walk([], _type_name, _names, seen), do: {:ok, seen}

  defp rule_walk([%{ctor: ctor} | rest], type_name, names, seen) do
    cond do
      not MapSet.member?(names, ctor) ->
        {:error, "#{ctor} is not a constructor of #{type_name}"}

      MapSet.member?(seen, ctor) ->
        {:error, "duplicate rule for #{ctor}"}

      true ->
        rule_walk(rest, type_name, names, MapSet.put(seen, ctor))
    end
  end

  # `key` is the sort, including when a data type of that name exists.
  # Any other binder is refused here. Deciding used to peel it and
  # ignore it, so `forall (c : Bit). always true` held vacuously.
  defp bind(_book, {:dat, "key", []}), do: {:ok, :key}
  defp bind(_book, ty), do: {:error, "forall over #{forall_ty(ty)} is not a key"}

  defp forall_ty(:bit), do: "Bit"
  defp forall_ty(:nat), do: "Nat"
  defp forall_ty({:dat, name, _}), do: name
  defp forall_ty(ty), do: ty_open(ty)

  defp ty_open(:unit), do: "Unit"
  defp ty_open({:vec, _, _}), do: "Vec"
  defp ty_open({:pair, _, _}), do: "a pair"
  defp ty_open({:rec, _}), do: "a record"
  defp ty_open(other), do: inspect(other)

  defp walk_formula(book, data, once, env, {:forall, x, ty, formula}) do
    with {:ok, sort} <- bind(book, ty) do
      walk_formula(book, data, once, Map.put(env, x, sort), formula)
    end
  end

  defp walk_formula(book, data, once, env, {:always, prop}),
    do: walk_prop(book, data, once, env, prop)

  defp walk_formula(book, data, once, env, {:eventually, prop}),
    do: walk_prop(book, data, once, env, prop)

  defp walk_formula(book, data, once, env, {:leads_to, p, q}) do
    with :ok <- walk_prop(book, data, once, env, p), do: walk_prop(book, data, once, env, q)
  end

  defp walk_formula(_book, _data, _once, _env, _other) do
    {:error, @atom_msg}
  end

  defp walk_prop(_book, _data, _once, _env, true), do: :ok
  defp walk_prop(_book, _data, _once, _env, false), do: :ok

  defp walk_prop(book, data, once, env, {:not, p}), do: walk_prop(book, data, once, env, p)

  defp walk_prop(book, data, once, env, {:and, p, q}) do
    with :ok <- walk_prop(book, data, once, env, p), do: walk_prop(book, data, once, env, q)
  end

  defp walk_prop(book, data, once, env, {:or, p, q}) do
    with :ok <- walk_prop(book, data, once, env, p), do: walk_prop(book, data, once, env, q)
  end

  defp walk_prop(book, data, once, env, {:imp, p, q}) do
    with :ok <- walk_prop(book, data, once, env, p), do: walk_prop(book, data, once, env, q)
  end

  defp walk_prop(book, data, once, env, {:always, p}),
    do: walk_prop(book, data, once, env, p)

  defp walk_prop(book, data, _once, env, {atom, key, kind})
       when atom in [:opened, :held, :resolved, :earlier_resolved, :some_resolved] do
    with :ok <- expect_key(book, env, atom, key), do: expect_ctor(data, kind)
  end

  defp walk_prop(book, _data, _once, env, {:member, key}) do
    expect_key(book, env, :member, key)
  end

  defp walk_prop(_book, data, once, _env, {:opened_once, name}) do
    expect_once(data, once, "opened", name)
  end

  defp walk_prop(_book, data, once, _env, {:resolved_once, name}) do
    expect_once(data, once, "resolved", name)
  end

  defp walk_prop(_book, _data, _once, _env, _other) do
    {:error, @atom_msg}
  end

  defp expect_once(%{name: type_name, ctors: ctors}, once, word, name) do
    cond do
      MapSet.member?(once, name) ->
        :ok

      Enum.any?(ctors, &(&1.name == name)) ->
        {:error, "#{word} #{name} names a constructor of #{type_name}; it needs a key"}

      true ->
        {:error, "#{name} is not a once step"}
    end
  end

  defp expect_key(book, env, atom, key) do
    case Map.get(env, key) do
      :key ->
        :ok

      :value ->
        {:error, "#{atom} expects a key"}

      nil ->
        if run?(book, key) do
          {:error, @run_msg}
        else
          {:error, "unbound key #{key}"}
        end
    end
  end

  defp expect_ctor(%{name: type_name, ctors: ctors}, kind) do
    if Enum.any?(ctors, &(&1.name == kind)) do
      :ok
    else
      {:error, "#{kind} is not a constructor of #{type_name}"}
    end
  end

  defp run?(book, name) do
    Enum.any?(book, fn d ->
      Map.get(d, :name) == name and Map.get(d, :mode) == :run and term?(d)
    end)
  end

  defp term?(%{kind: kind})
       when kind in [
              :data,
              :session,
              :conform,
              :place,
              :scheme,
              :move,
              :endpoint,
              :read,
              :meet,
              :temporal,
              :family,
              :contract,
              :talk,
              :choreography,
              :repr,
              :seat,
              :link,
              :relay,
              :import,
              :param,
              :prefix
            ],
       do: false

  defp term?(_), do: true
end
