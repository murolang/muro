defmodule Muro.Family.Graph do
  @moduledoc """
  The composed graph of one keyed family, on a fixed script.

  Each instance runs the meeting graph `Muro.Temporal` already builds.
  A step arrives at one instance, opens one that the rule allows, takes
  one meeting step, retries that meeting, gives it up, or resolves it.
  Instances of one key may arrive in any order. An earlier creation
  index can arrive after a later one has opened.

  `withdraw/3` drops a held instance without opening it. The phase is
  `:withdrawn`, neither unresolved nor resolved, so it stops blocking
  `while`, `earlier`, and `any`, and it does not witness `until` or
  `some_resolved`. A second withdraw is `{:error, {:resolved, id}}`.
  That host step is not one of the counted runs: a held signal is still
  opened by the script, and `examples/keyed-slots.muro` keeps its count.

  `always`, `eventually`, and `leads_to` are decided here, on the
  same search. Nothing in this module is an Agda proof. The hold rule
  `held while earlier unresolved` is proved in `agda/Muro/Family.agda`.
  This search checks the generated dispatcher on the fixed script.

  A family marked `may redeliver` adds one self-loop on every reachable
  state. The tag is `:redeliver`. The state does not change: a message
  already reflected there can be seen again. It is not a second live
  row, and it is not a fairness assumption. The state count stays. The
  transition count grows by one per state. `always` sees the same
  states. `eventually` and `leads_to` hold only when they hold if that
  step can be taken forever. An unmarked family keeps today's edges.

  A family marked `may revert` keeps a resolved phase on the script and
  adds a step back to a fresh run of the meeting. The tag is `:revert`.
  That step is refused while a same-key instance that was held behind
  this one is open or resolved, including one that gave up. Behind is
  a later creation index when the rule is `earlier` or `any`, and a
  named rule whose `while` or `until` lists this kind. `any` names no
  kind, so the later index is the whole of that guard: the later row
  blocks the earlier one, and the earlier row does not block the later
  one. Giving up counts as resolved for that guard and for
  `some_resolved`. A held instance does not block the revert, and the
  revert does not change any other phase. A rule marked `never reverted`
  has no revert edge: the kind stays resolved. `prepare/3` takes
  `revert: :free` to drop the guard. That option is not a mark, and it
  does not add the edge a `never reverted` kind does not have. The
  default follows the mark. An unmarked family has no revert step.

  A family with a `once` step adds three more tags. `{:close_keys}`
  closes the key set and may open a once step whose members are done.
  `{:drop_key, key}` removes an idle member before a once step has
  opened. `{:resolve_once, name}` resolves an open once step. A
  counterexample names those tags in the same style as the instance
  steps.

  A once step with no hold starts open. It adds `{:resolve_once, name}`
  and nothing else: no closed flag is read for it, it does not freeze
  `{:drop_key, key}`, and a family whose only once steps have no hold
  has no `{:close_keys}` or `{:drop_key, key}` step. On a family marked
  `may revert` a resolved one has `{:revert_once, name}` back to open,
  unless it is marked `never reverted`. The mirror refuses that step
  while an instance of any key whose rule waits `until` it is open or
  resolved. `revert: :free` drops that guard.

  `in order` omits an arrival whose key already has a strictly later
  creation index present. `dense` omits an arrival while a strictly
  earlier creation index of that key is still absent. Either mark is
  the declaration, with or without `skip`. A mark that leaves no
  arrival is refused. A `leads_to` whose premise holds in the unmarked
  graph and in no state of the narrowed graph is refused.

  A count of reachable states is a model hypothesis, not
  data-independence. The model is one retry and the fixed script.
  """

  alias Muro.Temporal
  alias Muro.Temporal.Graph, as: Meet
  alias Muro.Temporal.Ints

  # One rerun after the first attempt. The next death gives up.
  # With the fixed script in `instances/2`, this bound is the model.
  # A "holds in N states" count is a model hypothesis, not
  # data-independence.
  @bound 1

  @doc false
  def bound, do: @bound

  # The search keeps every reachable state in memory. Past this many it
  # stops, and each declaration decided on it fails with a message, so a
  # large product of instances fails instead of taking the machine's
  # memory. A `for every key` obligation is not searched: it is
  # discharged by `Muro.Family.Unified.once-every-obligation`.
  @max_states 1_000_000

  @doc """
  The most reachable states one family search keeps: `--max-states`,
  stored as the `:family_max_states` application value, or 1,000,000.
  """
  def max_states, do: Application.get_env(:muro, :family_max_states, @max_states)

  @doc "The bound used when no `--max-states` and no application value is given."
  def default_max_states, do: @max_states

  defp too_many_msg(limit) do
    "more than #{limit} reachable states; the search stopped before it ran out of memory. " <>
      "That is not acceptance. Split the family or raise --max-states"
  end

  @doc """
  `{:ok, search}` with the reachable states, the breadth-first parents,
  and the successor-table size. `{:error, message}` when the meeting
  has no compiled graph, or when that meeting is stuck.

  The meeting is the one `Muro.Temporal.prepare/3` returns, so `NoStuck`
  runs once on the meeting before any family state is built. A may-fail
  death or drop is a step, and a bad view that still has one is not
  stuck. A meeting the checker has accepted stays accepted. The family
  counts are the script, and this pass does not change them.

  The counts are a model hypothesis, not data-independence.
  """
  def prepare(book, family, opts \\ []) when is_list(book) do
    # Noted before the cache, so a caller can see that prepare ran
    # even when the suite reuses a search it already built.
    Muro.Explore.note(:family, family.name)

    with {:ok, meet} <- fetch_meet(book, family.meeting),
         {:ok, %{g: mg, cs: confs}} <- Muro.Temporal.prepare(book, meet.name, :ok) do
      instances = Keyword.get(opts, :instances) || instances(book, family)
      rules = Map.new(family.rules, &{&1.ctor, &1.hold})
      one_way = one_way_set(family)
      narrow = Muro.Contract.narrowing(book, family.name)
      mode = revert_mode(family, opts)

      with :ok <- script_gate(instances, narrow) do
        remember(
          {mg, instances, rules, one_way, family.name, Map.get(family, :redeliver, false), mode,
           narrow.in_order, narrow.dense, max_states()},
          fn -> compose(family, mg, confs, instances, rules, one_way, narrow, mode) end
        )
      end
    end
  end

  defp script_gate(instances, %{in_order: in_order, dense: dense}) do
    with :ok <- gate(instances, in_order, :in_order),
         :ok <- gate(instances, dense, :dense) do
      :ok
    end
  end

  defp gate(_instances, false, _entry), do: :ok
  defp gate(instances, true, entry), do: Muro.Contract.creation(instances, entry)

  # `:mark` follows the family. `:mirror` is the guard even when the
  # book has no mark. `:free` is the same step with the guard off, so a
  # test can show the counterexample. Anything else, including `false`,
  # is today's graph.
  defp revert_mode(family, opts) do
    case Keyword.get(opts, :revert, :mark) do
      :mark -> if Map.get(family, :revert, false), do: :mirror, else: false
      :mirror -> :mirror
      :free -> :free
      false -> false
      _ -> false
    end
  end

  defp one_way_set(%{rules: rules}) when is_list(rules) do
    MapSet.new(for %{ctor: ctor, one_way: true} <- rules, do: ctor)
  end

  defp one_way_set(_family), do: MapSet.new()

  # `extra` is merged into the graph before the once steps are attached.
  # A smaller model (`prepare_smaller/3`) passes the full script's keys
  # and the keys whose dropped instances stand in as ghost arrivals.
  defp compose(family, mg, confs, instances, rules, one_way, narrow, mode, extra \\ %{}) do
    {server, task} = roles(mg)

    g = %{
      family: family.name,
      meet: mg,
      confs: nil,
      instances: instances,
      by_id: Map.new(instances, &{&1.id, &1}),
      by_key: Enum.group_by(instances, & &1.key),
      by_key_kind: Enum.group_by(instances, &{&1.key, &1.kind}),
      rules: rules,
      keys: instances |> Enum.map(& &1.key) |> Enum.uniq(),
      server: server,
      task: task,
      init: Meet.init(mg),
      redeliver: Map.get(family, :redeliver, false),
      revert: mode,
      one_way: one_way,
      in_order: narrow.in_order,
      dense: narrow.dense,
      start: Tuple.duplicate(:absent, length(instances))
    }

    g = g |> Map.merge(extra) |> attach_once(family)
    g = %{g | confs: Map.new(confs, &{&1, conf_facts(g, &1)})}
    found = bounded_reachable(g)

    cond do
      match?({:error, _}, found) ->
        found

      narrowing?(g) and g.instances != [] and not found.moved ->
        {:error, empty_msg(g)}

      true ->
        ix = Ints.build(found.adj)
        g = Map.merge(g, %{index: found.index, ix: ix})

        {:ok,
         %{
           g: g,
           states: found.states,
           parents: found.parents,
           transitions: found.transitions,
           index: found.index,
           ix: ix
         }}
    end
  end

  # A narrowing that leaves only the stutter, and the redelivery loop,
  # has no arrival. The fixed script does not do this: its least index
  # can still arrive. The guard is the refusal if a contract set does.
  @doc false
  def emptied?(%{instances: instances} = g, edges) when is_list(instances) and is_map(edges) do
    narrowing?(g) and instances != [] and
      Enum.all?(edges, fn {_state, steps} ->
        Enum.all?(steps, fn
          {:stay, _} -> true
          {:redeliver, _} -> true
          _ -> false
        end)
      end)
  end

  def emptied?(_g, _edges), do: false

  defp empty_msg(%{in_order: true, dense: true}), do: "in order and dense leave no run"
  defp empty_msg(%{in_order: true}), do: "in order leaves no run"
  defp empty_msg(%{dense: true}), do: "dense leaves no run"

  defp narrowing?(g), do: Map.get(g, :in_order, false) or Map.get(g, :dense, false)

  # The worked script is about 171649 states. The suite sets
  # `:family_graph_cache` and reuses one search. A check outside the
  # suite builds that graph once per family and does not keep it.
  defp remember(key, fun) do
    if Application.get_env(:muro, :family_graph_cache, false) do
      case :persistent_term.get({__MODULE__, key}, :miss) do
        :miss ->
          result = fun.()
          if match?({:ok, _}, result), do: :persistent_term.put({__MODULE__, key}, result)
          result

        result ->
          result
      end
    else
      fun.()
    end
  end

  @doc false
  def instances(book, %{name: family_name, key: key, rules: rules}) do
    data = Enum.find(book, &(&1[:kind] == :data and &1.name == key))
    ctors = Enum.map(data.ctors, & &1.name)
    hold = Map.new(rules, &{&1.ctor, &1.hold})

    # Two instances when one can sit behind another, and when a formula
    # names `earlier_resolved` of that constructor. One instance would
    # make that atom vacuous. `never` with no such atom stays one.
    named = earlier_kinds(book, family_name)

    script_a =
      Enum.flat_map(ctors, fn ctor ->
        if hold[ctor] in [:earlier, :any] or MapSet.member?(named, ctor),
          do: [ctor, ctor],
          else: [ctor]
      end)

    script_b = [hd(ctors)]

    [tagged("a", script_a), tagged("b", script_b)]
    |> List.flatten()
    |> Enum.with_index()
    |> Enum.map(fn {{key, kind, index}, id} ->
      %{id: id, key: key, kind: kind, index: index}
    end)
  end

  defp tagged(key, script) do
    Enum.with_index(script, fn kind, index -> {key, kind, index} end)
  end

  # Constructors an `earlier_resolved` atom of this family names. The
  # script then has an earlier sibling, so the atom is not vacuous.
  defp earlier_kinds(book, family) do
    book
    |> Enum.filter(&match?(%{kind: :temporal, meeting: ^family}, &1))
    |> Enum.flat_map(&formula_atoms(&1.formula))
    |> Enum.reduce(MapSet.new(), fn
      {:earlier_resolved, kind}, acc -> MapSet.put(acc, kind)
      _, acc -> acc
    end)
  end

  defp formula_atoms({:forall, _, _, formula}), do: formula_atoms(formula)
  defp formula_atoms({:always, prop}), do: formula_atoms(prop)
  defp formula_atoms({:eventually, prop}), do: formula_atoms(prop)
  defp formula_atoms({:leads_to, p, q}), do: formula_atoms(p) ++ formula_atoms(q)
  defp formula_atoms({:not, prop}), do: formula_atoms(prop)
  defp formula_atoms({:and, p, q}), do: formula_atoms(p) ++ formula_atoms(q)
  defp formula_atoms({:or, p, q}), do: formula_atoms(p) ++ formula_atoms(q)
  defp formula_atoms({:imp, p, q}), do: formula_atoms(p) ++ formula_atoms(q)

  defp formula_atoms({atom, _key, kind})
       when atom in [:opened, :held, :resolved, :earlier_resolved, :some_resolved],
       do: [{atom, kind}]

  defp formula_atoms({:member, _key}), do: []
  defp formula_atoms({:opened_once, _name}), do: []
  defp formula_atoms({:resolved_once, _name}), do: []
  defp formula_atoms(_other), do: []

  @doc """
  `{:ok, states, transitions}` when every instance of the formula holds.
  `{:error, message}` is the breadth-first trace of the first `always`
  that does not, or the lasso of the first `eventually` or `leads_to`
  that does not. A `forall` whose type is not `key` is
  `forall over <name> is not a key`.

  `states` is a model hypothesis, not data-independence. The successor
  table this count sums is the one liveness prunes. Keeping it does
  not add a state or a transition.
  """
  def decide(%{g: g, states: states, transitions: m} = search, formula) do
    with_always_memo(fn ->
      case formulas(g, formula) do
        {:error, msg} ->
          {:error, msg}

        props ->
          case Enum.find_value(props, &verdict(search, &1)) do
            nil -> {:ok, length(states), m}
            {:no, msg} -> {:error, msg}
          end
      end
    end)
  catch
    # The unmarked graph `wide_premise?/2` searches can be larger than
    # the narrowed one this search holds.
    {:too_many_states, limit} -> {:error, too_many_msg(limit)}
  end

  @doc false
  def holds?(g, prop, state) do
    with_always_memo(fn -> holds(g, state, prop) end)
  end

  @doc false
  def phase(state, id), do: elem(state, id)

  @doc false
  def known_at_open?(state, id, other) do
    case elem(state, id) do
      {:run, _, _, mask} -> Bitwise.band(mask, bit(other)) != 0
      _ -> false
    end
  end

  # A kind held on earlier instances is running only when every earlier
  # instance of its key that was already known at that opening is resolved.
  # A kind held while any other instance of its key is open is running
  # only when no other instance known at that opening is still running.
  # A kind that is never held has no such obligation.
  @doc false
  def respects?(g, state) do
    Enum.all?(g.instances, fn inst ->
      case phase(state, inst.id) do
        {:run, _, _, mask} ->
          case g.rules[inst.kind] do
            :never -> true
            :earlier -> earlier_clear?(g, state, inst, mask)
            :any -> any_clear?(g, state, inst)
            {:named, spec} -> named_clear?(g, state, inst, spec)
          end

        _ ->
          true
      end
    end)
  end

  # Another instance of the key that was known at this opening and is
  # still running means this instance opened beside it. One that arrives
  # later was not known, and a kind that is never held may open then.
  defp any_clear?(g, state, inst) do
    Enum.all?(of_key(g, inst.key), fn other ->
      other.id == inst.id or
        not (running?(phase(state, other.id)) and known_at_open?(state, inst.id, other.id))
    end)
  end

  defp earlier_clear?(g, state, inst, mask) do
    Enum.all?(of_key(g, inst.key), fn other ->
      other.index >= inst.index or
        not unresolved?(phase(state, other.id)) or
        Bitwise.band(mask, bit(other.id)) == 0
    end)
  end

  defp verdict(search, {:always, prop}) do
    %{g: g, states: states, parents: parents} = search

    case Enum.find(states, fn state -> not holds(g, state, prop) end) do
      nil -> nil
      state -> {:no, safety_msg(g, prop, trace(g, parents, state), state)}
    end
  end

  # Same prune and lasso as a meeting. A family edge is `{tag, dest}` and
  # the tag is not always an atom. A two-instance state can be a pair
  # whose first cell is an atom, so the search keeps its own integer
  # table of destinations and `Temporal.prune/2` is not asked to read an
  # edge. State `i` is the `i`-th state of `states`, and the start is 0.
  defp verdict(%{g: g, states: states} = search, {:eventually, prop}) do
    {index, ix} = indexed(search)
    region = ids_where(states, fn state -> not holds(g, state, prop) end)
    alive = Ints.prune(ix, region)

    if Ints.alive?(alive, id_of(index, g.start)) do
      {stem, loop} = lasso(search, index, alive, g.start)
      {:no, live_msg(g, {:eventually, prop}, [], stem, loop)}
    else
      nil
    end
  end

  defp verdict(%{g: g, states: states, parents: parents} = search, {:leads_to, p, q}) do
    cond do
      Enum.any?(states, &holds(g, &1, p)) ->
        {index, ix} = indexed(search)
        region = ids_where(states, fn state -> not holds(g, state, q) end)
        alive = Ints.prune(ix, region)

        found =
          first_state(states, 0, fn id, state -> Ints.alive?(alive, id) and holds(g, state, p) end)

        case found do
          nil ->
            nil

          state ->
            {stem, loop} = lasso(search, index, alive, state)
            {:no, live_msg(g, {:leads_to, p, q}, trace(g, parents, state), stem, loop)}
        end

      premise_removed?(search, p) ->
        {:no, premise_msg(g)}

      true ->
        nil
    end
  end

  # An unmarked `leads_to` whose premise is nowhere still holds. The
  # refusal is a premise the unmarked graph can reach and the narrowed
  # graph cannot. Key `b` has no signal, so that key stays vacuous.
  defp premise_removed?(%{g: g} = search, p) do
    narrowing?(g) and wide_premise?(search, p)
  end

  defp wide_premise?(%{g: g}, p) do
    # The narrowed graph's `ix`/`index` describe its own edges. A
    # nested `always` would otherwise take that table and miss a
    # wide-only path. Drop them so `always_from?` walks the unmarked
    # successor relation.
    wide = g |> Map.drop([:ix, :index]) |> Map.merge(%{in_order: false, dense: false})
    %{states: states} = reachable(wide)
    Enum.any?(states, &holds(wide, &1, p))
  end

  defp premise_msg(%{in_order: true, dense: true}),
    do: "in order and dense remove every run the premise needs"

  defp premise_msg(%{in_order: true}), do: "in order removes every run the premise needs"
  defp premise_msg(%{dense: true}), do: "dense removes every run the premise needs"

  # The numbers of the states for which `keep?` holds, in state order.
  defp ids_where(states, keep?), do: ids_where(states, 0, keep?, [])
  defp ids_where([], _id, _keep?, acc), do: :lists.reverse(acc)

  defp ids_where([state | rest], id, keep?, acc) do
    ids_where(rest, id + 1, keep?, if(keep?.(state), do: [id | acc], else: acc))
  end

  # The first state, in state order, for which `found?` holds.
  defp first_state([], _id, _found?), do: nil

  defp first_state([state | rest], id, found?) do
    if found?.(id, state), do: state, else: first_state(rest, id + 1, found?)
  end

  defp id_of(index, state) do
    {id, _canon} = Map.fetch!(index, state)
    id
  end

  # The state-to-number map and the integer table `compose/7` builds. A
  # search assembled by hand has neither, so they are made from `states`
  # and the successor table here.
  defp indexed(%{index: index, ix: ix}), do: {index, ix}

  defp indexed(%{states: states} = search) do
    index =
      states
      |> Enum.with_index()
      |> Map.new(fn {state, id} -> {state, {id, state}} end)

    table = edge_table(search)

    adj =
      states
      |> Enum.map(fn state ->
        for {_tag, dest} <- Map.fetch!(table, state),
            match?(%{^dest => _}, index),
            do: id_of(index, dest)
      end)
      |> :erlang.list_to_tuple()

    {index, Ints.build(adj)}
  end

  @doc """
  The successor table of a search: each reachable state to its
  `edges/2`, in edge order. `prepare/3` does not keep this table, since
  `edges/2` rebuilds any row of it from the state. A search assembled by
  hand with its own `:edges` map returns that map.
  """
  def edge_table(%{edges: edges}) when is_map(edges), do: edges

  def edge_table(%{g: g, states: states}) do
    Map.new(states, fn state -> {state, edges(g, state)} end)
  end

  # The rows a lasso can read: it starts on a state in the region and
  # follows only edges into it, so the table is built for those states.
  defp region_table(%{edges: edges}, _index, _alive) when is_map(edges), do: edges

  defp region_table(%{g: g, states: states}, index, alive) do
    for state <- states,
        Ints.alive?(alive, id_of(index, state)),
        into: %{},
        do: {state, edges(g, state)}
  end

  # `{stem, loop}` are steps `{tag, src, dest}`. The first edge that
  # stays in the region is the one the meeting checker would take.
  # `leads_to` puts the breadth-first parent trace in front of that pair.
  defp lasso(search, index, alive, state) do
    in_z? = fn dest ->
      case index do
        %{^dest => {id, _canon}} -> Ints.alive?(alive, id)
        _ -> false
      end
    end

    Temporal.lasso_in(region_table(search, index, alive), in_z?, state)
  end

  @shape_msg "a family formula names opened, held, resolved, earlier_resolved, some_resolved, or member"

  @doc false
  # The refusals `decide/2` makes before it reads a state: a `forall`
  # whose type is not `key`, and a body that is not `always`,
  # `eventually`, or `leads_to`. `:ok` otherwise. No graph is read.
  def shape(formula) do
    case peel(formula, []) do
      {:error, _} = err -> err
      {:ok, {_binders, {:always, _}}} -> :ok
      {:ok, {_binders, {:eventually, _}}} -> :ok
      {:ok, {_binders, {:leads_to, _, _}}} -> :ok
      {:ok, _} -> {:error, @shape_msg}
    end
  end

  defp formulas(g, formula) do
    case peel(formula, []) do
      {:error, _} = err ->
        err

      {:ok, {binders, {:always, prop}}} ->
        tag_all(:always, instantiate(prop, binders, g.keys))

      {:ok, {binders, {:eventually, prop}}} ->
        tag_all(:eventually, instantiate(prop, binders, g.keys))

      {:ok, {binders, {:leads_to, p, q}}} ->
        instantiate_to(p, q, binders, g.keys)

      {:ok, _} ->
        {:error, @shape_msg}
    end
  end

  defp tag_all(kind, props) when is_list(props), do: Enum.map(props, &{kind, &1})

  defp instantiate_to(p, q, [], _keys), do: [{:leads_to, p, q}]

  defp instantiate_to(p, q, [{:key, var} | rest], keys) do
    Enum.flat_map(keys, fn key ->
      instantiate_to(subst(p, var, key), subst(q, var, key), rest, keys)
    end)
  end

  defp peel({:forall, x, {:dat, "key", []}, body}, acc), do: peel(body, [{:key, x} | acc])

  defp peel({:forall, _x, ty, _body}, _acc) do
    {:error, "forall over #{forall_ty(ty)} is not a key"}
  end

  defp peel(body, acc), do: {:ok, {Enum.reverse(acc), body}}

  defp forall_ty(:bit), do: "Bit"
  defp forall_ty(:nat), do: "Nat"
  defp forall_ty(:unit), do: "Unit"
  defp forall_ty({:dat, name, _}), do: name
  defp forall_ty({:vec, _, _}), do: "Vec"
  defp forall_ty({:pair, _, _}), do: "a pair"
  defp forall_ty({:rec, _}), do: "a record"
  defp forall_ty(other), do: inspect(other)

  defp instantiate(prop, [], _keys), do: [prop]

  defp instantiate(prop, [{:key, var} | rest], keys) do
    Enum.flat_map(keys, fn key ->
      instantiate(subst(prop, var, key), rest, keys)
    end)
  end

  defp subst({:always, p}, var, key), do: {:always, subst(p, var, key)}
  defp subst({:not, p}, var, key), do: {:not, subst(p, var, key)}
  defp subst({:and, p, q}, var, key), do: {:and, subst(p, var, key), subst(q, var, key)}
  defp subst({:or, p, q}, var, key), do: {:or, subst(p, var, key), subst(q, var, key)}
  defp subst({:imp, p, q}, var, key), do: {:imp, subst(p, var, key), subst(q, var, key)}

  defp subst({atom, name, kind}, var, key)
       when atom in [:opened, :held, :resolved, :earlier_resolved, :some_resolved] do
    {atom, if(name == var, do: key, else: name), kind}
  end

  defp subst({:member, name}, var, key), do: {:member, if(name == var, do: key, else: name)}
  defp subst({:opened_once, name}, _var, _key), do: {:opened_once, name}
  defp subst({:resolved_once, name}, _var, _key), do: {:resolved_once, name}
  defp subst(other, _var, _key), do: other

  defp holds(g, state, {:always, prop}), do: always_from?(g, state, prop)
  defp holds(_g, _state, true), do: true
  defp holds(_g, _state, false), do: false

  defp holds(g, state, {:not, p}), do: not holds(g, state, p)
  defp holds(g, state, {:and, p, q}), do: holds(g, state, p) and holds(g, state, q)
  defp holds(g, state, {:or, p, q}), do: holds(g, state, p) or holds(g, state, q)
  defp holds(g, state, {:imp, p, q}), do: not holds(g, state, p) or holds(g, state, q)

  defp holds(g, state, {:member, key}) do
    if key_set?(g) do
      member?(g, state, key)
    else
      Enum.any?(of_key(g, key), fn inst -> phase(state, inst.id) != :absent end)
    end
  end

  defp holds(g, state, {:opened_once, name}) do
    case once_named(g, name) do
      nil -> false
      step -> once_phase(g, state, step) == :open
    end
  end

  defp holds(g, state, {:resolved_once, name}) do
    case once_named(g, name) do
      nil -> false
      step -> once_phase(g, state, step) == :resolved
    end
  end

  defp holds(g, state, {:opened, key, kind}) do
    Enum.any?(of_kind(g, key, kind), fn inst -> running?(phase(state, inst.id)) end)
  end

  defp holds(g, state, {:held, key, kind}) do
    Enum.any?(of_kind(g, key, kind), fn inst -> phase(state, inst.id) == :held end)
  end

  # Every earlier instance of this key and constructor, relative to each
  # one that is opening. The opening instance is not earlier than itself.
  # An earlier instance counts when it was known at that opening. One
  # that arrives later does not refute the atom while this opening runs.
  # When nothing of that key and constructor is running, the atom holds.
  # Giving up counts. A withdrawn instance does not.
  defp holds(g, state, {:earlier_resolved, key, kind}) do
    Enum.all?(of_kind(g, key, kind), fn inst ->
      not running?(phase(state, inst.id)) or earlier_of?(g, state, inst)
    end)
  end

  # At least one instance of this key and kind has resolved. False when
  # none have, including when none have arrived. Giving up counts. A
  # withdrawn instance does not. This atom is not a reason to double
  # the script.
  defp holds(g, state, {:some_resolved, key, kind}) do
    Enum.any?(of_kind(g, key, kind), fn inst -> resolved?(phase(state, inst.id)) end)
  end

  # A known instance counts, unless some other running instance of the
  # same key opened before this one was known. That late arrival does
  # not falsify `resolved` while the earlier opening is still running.
  # When nothing of the key is running, every known instance counts.
  # The reading is universal and holds when nothing of that kind counts.
  # Giving up counts. A withdrawn instance is known and is not resolved.
  defp holds(g, state, {:resolved, key, kind}) do
    runners = runners(g, state, key)

    Enum.all?(of_kind(g, key, kind), fn inst ->
      not counts?(state, inst, runners) or resolved?(phase(state, inst.id))
    end)
  end

  # `always P` at a state is P on every state reachable from here,
  # including this one. That is exact: P fails from `s` just when a
  # failing state is reachable from `s`, including `s` itself. The
  # failing states and the states that reach them are computed once
  # for each proposition, on the integer table `compose` already
  # built. `:stay` and `:redeliver` name the same state and do not
  # change the reach. A graph assembled by hand, with no table, walks
  # from `s` with a global seen set, so a state is expanded once.
  defp always_from?(%{ix: ix, index: index} = g, state, prop) do
    case index do
      %{^state => {id, _canon}} -> not Ints.alive?(always_bad(g, ix, prop), id)
      _ -> always_walk(g, [state], prop, MapSet.new())
    end
  end

  defp always_from?(g, state, prop), do: always_walk(g, [state], prop, MapSet.new())

  defp always_bad(g, ix, prop) do
    key = {__MODULE__, :always_bad, ix, prop}

    case Process.get(key) do
      nil ->
        fails =
          Enum.reduce(g.index, [], fn {state, {id, _canon}}, acc ->
            if holds(g, state, prop), do: acc, else: [id | acc]
          end)

        mark = Ints.reaches(ix, fails)
        Process.put(key, mark)

        bag = {__MODULE__, :always_bad_keys}
        Process.put(bag, [key | Process.get(bag, [])])
        mark

      mark ->
        mark
    end
  end

  # `always_bad/3` memoises one atomics mark per proposition. Clear it
  # when the check that owns `g` returns, so a long-lived ExUnit or
  # BEAM process does not keep those refs.
  defp with_always_memo(fun) do
    depth = Process.get({__MODULE__, :always_bad_depth}, 0)
    Process.put({__MODULE__, :always_bad_depth}, depth + 1)

    try do
      fun.()
    after
      if depth == 0 do
        clear_always_memo()
        Process.delete({__MODULE__, :always_bad_depth})
      else
        Process.put({__MODULE__, :always_bad_depth}, depth)
      end
    end
  end

  defp clear_always_memo do
    bag = {__MODULE__, :always_bad_keys}
    Enum.each(Process.get(bag, []), &Process.delete/1)
    Process.delete(bag)
  end

  defp always_walk(_g, [], _prop, _seen), do: true

  defp always_walk(g, [state | rest], prop, seen) do
    if MapSet.member?(seen, state) do
      always_walk(g, rest, prop, seen)
    else
      holds(g, state, prop) and
        always_walk(g, dests(edges(g, state), rest), prop, MapSet.put(seen, state))
    end
  end

  defp dests([], acc), do: acc
  defp dests([{_tag, dest} | rest], acc), do: dests(rest, [dest | acc])

  defp of_key(%{by_key: tab}, key), do: Map.get(tab, key, [])
  defp of_key(g, key), do: Enum.filter(g.instances, &(&1.key == key))

  defp of_kind(%{by_key_kind: tab}, key, kind), do: Map.get(tab, {key, kind}, [])
  defp of_kind(g, key, kind), do: Enum.filter(g.instances, &(&1.key == key and &1.kind == kind))

  defp runners(g, state, key) do
    Enum.filter(of_key(g, key), fn inst -> running?(phase(state, inst.id)) end)
  end

  defp counts?(state, inst, runners) do
    phase = phase(state, inst.id)

    known?(phase) and
      not Enum.any?(runners, fn other ->
        other.id != inst.id and not known_at_open?(state, other.id, inst.id)
      end)
  end

  # Earlier means a smaller creation index of the same key and constructor.
  # The opening instance is not earlier than itself. An earlier instance
  # counts when it was known at that opening.
  defp earlier_of?(g, state, inst) do
    Enum.all?(of_kind(g, inst.key, inst.kind), fn other ->
      other.id == inst.id or other.index >= inst.index or
        not known_at_open?(state, inst.id, other.id) or
        resolved?(phase(state, other.id))
    end)
  end

  # `@bound` is one retry. `instances/2` is the fixed script. The
  # length of this search is a model hypothesis, not data-independence.
  #
  # Breadth first. A state is numbered when it is first reached, and
  # the queue is first in, first out, so a state is expanded in the order
  # of its number. `seen` maps a state to `{number, state}`, and the
  # state in `states` is that same term. `adj` lists the numbers of each
  # state's destinations in edge order, the table the liveness passes
  # read. Neither the labelled edges nor a parent's step is kept: both
  # are `edges/2` of a state, rebuilt only for a counterexample.
  defp reachable(g) do
    start = g.start
    g = Map.put(g, :max_states, max_states())
    drain(g, [start], [], %{start => {0, start}}, 1, 0, [-1], [], [], 0, false)
  end

  defp bounded_reachable(g) do
    reachable(g)
  catch
    {:too_many_states, limit} -> {:error, too_many_msg(limit)}
  end

  # `cur` is the number of the state being expanded. `parent` lists the
  # number of each state's parent, newest first. `moved` is whether any
  # step is not `:stay` or `:redeliver`, which `emptied?/2` reads from
  # the whole table: the table itself is not kept.
  defp drain(_g, [], [], seen, _next, _cur, parent, acc, adj_acc, trans, moved) do
    states = :lists.reverse(acc)

    %{
      states: states,
      parents:
        {:ids, :erlang.list_to_tuple(:lists.reverse(parent)), :erlang.list_to_tuple(states)},
      transitions: trans,
      moved: moved,
      index: seen,
      adj: :erlang.list_to_tuple(:lists.reverse(adj_acc))
    }
  end

  defp drain(%{max_states: limit}, _front, _back, _seen, next, _cur, _parent, _acc, _adj, _t, _m)
       when next > limit do
    throw({:too_many_states, limit})
  end

  defp drain(g, [], back, seen, next, cur, parent, acc, adj_acc, trans, moved) do
    drain(g, :lists.reverse(back), [], seen, next, cur, parent, acc, adj_acc, trans, moved)
  end

  defp drain(g, [state | front], back, seen, next, cur, parent, acc, adj_acc, trans, moved) do
    steps = edges(g, state)

    {ids, back, seen, next, parent} = settle(steps, cur, [], back, seen, next, parent)

    drain(
      g,
      front,
      back,
      seen,
      next,
      cur + 1,
      parent,
      [state | acc],
      [ids | adj_acc],
      trans + length(steps),
      moved or moves?(steps)
    )
  end

  defp moves?([]), do: false
  defp moves?([{:stay, _} | rest]), do: moves?(rest)
  defp moves?([{:redeliver, _} | rest]), do: moves?(rest)
  defp moves?(_steps), do: true

  defp settle([], _cur, ids, back, seen, next, parent) do
    {:lists.reverse(ids), back, seen, next, parent}
  end

  defp settle([{_tag, dest} | rest], cur, ids, back, seen, next, parent) do
    case seen do
      %{^dest => {id, _canon}} ->
        settle(rest, cur, [id | ids], back, seen, next, parent)

      _ ->
        settle(
          rest,
          cur,
          [next | ids],
          [dest | back],
          Map.put(seen, dest, {next, dest}),
          next + 1,
          [cur | parent]
        )
    end
  end

  @doc false
  def edges(g, state) do
    case real_steps(g, state) do
      [] -> finish_edges(g, state)
      steps -> redeliver_edges(g, state, steps)
    end
  end

  # A missing or false flag returns today's list. `steps ++ []` would
  # be a new list, and a pinned edge comparison would fail.
  defp finish_edges(%{redeliver: true}, state), do: [{:stay, state}, {:redeliver, state}]
  defp finish_edges(_g, state), do: [{:stay, state}]

  defp redeliver_edges(%{redeliver: true}, state, steps), do: steps ++ [{:redeliver, state}]
  defp redeliver_edges(_g, _state, steps), do: steps

  # A missing mode, or `false`, is today's list. The revert step is a
  # second clause so an unmarked search does not build it.
  defp real_steps(%{revert: mode} = g, state) when mode in [:mirror, :free] do
    steps =
      Enum.flat_map(g.instances, fn inst ->
        instance_steps(g, state, inst) ++ revert_edge(g, state, inst, mode)
      end)

    with_once_steps(g, state, steps)
  end

  defp real_steps(g, state) do
    steps = Enum.flat_map(g.instances, &instance_steps(g, state, &1))
    with_once_steps(g, state, steps)
  end

  # A family with no once step returns the same list. Appending here
  # would be a new list, and a pinned edge comparison would fail.
  defp with_once_steps(g, state, steps) do
    case Map.get(g, :once) do
      list when is_list(list) and list != [] ->
        steps ++
          held_once_edges(g, state) ++
          resolve_once_edges(g, state) ++ revert_once_edges(g, state)

      _ ->
        steps
    end
  end

  # Resolved, including a give-up, returns to a fresh run. The mirror
  # refuses that while a same-key instance held behind this one is open
  # or resolved. `:free` does not ask.
  defp revert_edge(g, state, inst, mode) do
    phase = phase(state, inst.id)

    if resolved?(phase) and not one_way_kind?(g, inst.kind) and revert_ok?(g, state, inst, mode) do
      [
        {{:revert, inst.id},
         put_phase(state, inst.id, {:run, g.init, 0, mask(g, state, inst.id)})}
      ]
    else
      []
    end
  end

  defp one_way_kind?(g, kind) do
    case Map.get(g, :one_way) do
      %MapSet{} = set -> MapSet.member?(set, kind)
      _ -> false
    end
  end

  defp revert_ok?(_g, _state, _inst, :free), do: true

  defp revert_ok?(g, state, inst, :mirror) do
    not Enum.any?(of_key(g, inst.key), &mirror_blocks?(g, state, inst, &1)) and
      not once_locks?(g, state, inst.kind)
  end

  defp mirror_blocks?(g, state, target, other) do
    other.id != target.id and other.key == target.key and
      blocking_phase?(phase(state, other.id)) and
      case g.rules[other.kind] do
        :never ->
          false

        :earlier ->
          other.index > target.index

        :any ->
          other.index > target.index

        {:named, %{while: while, until: until}} ->
          target.kind in while or target.kind in until

        _ ->
          false
      end
  end

  defp blocking_phase?(phase), do: resolved?(phase) or running?(phase)

  defp instance_steps(g, state, inst) do
    case phase(state, inst.id) do
      :absent ->
        if arrival_ok?(g, state, inst), do: arrivals(g, state, inst), else: []

      :held ->
        if opens?(g, state, inst) do
          [
            {{:open, inst.id},
             put_phase(state, inst.id, {:run, g.init, 0, mask(g, state, inst.id)})}
          ]
        else
          []
        end

      {:run, conf, attempt, known} ->
        meet_steps(g, state, inst, conf, attempt, known) ++
          retry_step(g, state, inst, conf, attempt, known) ++
          resolve_step(g, state, inst, conf)

      _ ->
        []
    end
  end

  # A missing flag is today's arrival. `in order` refuses a creation
  # index that shows up after a later one of the same key. `dense`
  # refuses an arrival that would skip a smaller index still absent.
  defp arrival_ok?(g, state, inst) do
    (not Map.get(g, :in_order, false) or not late?(g, state, inst)) and
      (not Map.get(g, :dense, false) or not gap?(g, state, inst)) and
      not closed_out?(g, state, inst)
  end

  defp late?(g, state, inst) do
    Enum.any?(of_key(g, inst.key), fn other ->
      other.index > inst.index and phase(state, other.id) != :absent
    end)
  end

  defp gap?(g, state, inst) do
    Enum.any?(of_key(g, inst.key), fn other ->
      other.index < inst.index and phase(state, other.id) == :absent
    end)
  end

  # A smaller model's instance whose guard lost a dropped blocker may
  # also arrive held, as the full search may hold it. `loose` is empty
  # on the full search, so that list is today's one arrival.
  defp arrivals(g, state, inst) do
    step = arrival(g, state, inst)

    if MapSet.member?(Map.get(g, :loose, MapSet.new()), inst.id) and match?({{:open, _}, _}, step) do
      [step, {{:hold, inst.id}, put_phase(note_member(g, state, inst.key), inst.id, :held)}]
    else
      [step]
    end
  end

  defp arrival(g, state, inst) do
    state = note_member(g, state, inst.key)

    if opens?(g, state, inst) do
      {{:open, inst.id}, put_phase(state, inst.id, {:run, g.init, 0, mask(g, state, inst.id)})}
    else
      {{:hold, inst.id}, put_phase(state, inst.id, :held)}
    end
  end

  # `never` opens on arrival, including a second init of a key whose
  # first init is still running. `earlier` opens when every earlier
  # known instance of the key is resolved. `any` opens when no other
  # instance of the key is open. This instance does not hold itself,
  # and a held instance is not open, so it does not hold another.
  # An instance that has not arrived is not unresolved.
  defp opens?(g, state, inst) do
    case g.rules[inst.kind] do
      :never ->
        true

      :earlier ->
        Enum.all?(of_key(g, inst.key), fn other ->
          other.index >= inst.index or not unresolved?(phase(state, other.id))
        end)

      :any ->
        Enum.all?(of_key(g, inst.key), fn other ->
          other.id == inst.id or not running?(phase(state, other.id))
        end)

      # `while` is the arrived rows of those kinds. A kind that has not
      # arrived is not unresolved, so it does not hold this one. A
      # withdrawn row is not unresolved either.
      # `until` needs one resolved row of each kind. Giving up counts.
      # A withdrawn row does not. One resolved row is enough while
      # another of that kind is open.
      {:named, %{while: while, until: until}} ->
        Enum.all?(while, fn kind ->
          not Enum.any?(of_kind(g, inst.key, kind), fn other ->
            unresolved?(phase(state, other.id))
          end)
        end) and
          Enum.all?(until, fn kind -> until_kind_met?(g, state, inst.key, kind) end)
    end
  end

  # Known at the opening: a later row of a `while` kind is not a
  # violation. `until` is a fact that stays on the graph, because a
  # resolved phase is not removed.
  defp named_clear?(g, state, inst, %{while: while, until: until}) do
    Enum.all?(while, fn kind ->
      Enum.all?(of_kind(g, inst.key, kind), fn other ->
        not unresolved?(phase(state, other.id)) or
          not known_at_open?(state, inst.id, other.id)
      end)
    end) and
      Enum.all?(until, fn kind -> until_kind_met?(g, state, inst.key, kind) end)
  end

  @doc false
  def openable(g, state) do
    for inst <- g.instances,
        phase(state, inst.id) == :held and opens?(g, state, inst),
        do: inst.id
  end

  # A held instance becomes withdrawn and the meeting does not run.
  # The phase is neither unresolved nor resolved: it stops blocking
  # `while`, `earlier`, and `any`, and it does not witness `until` or
  # `some_resolved`. Absent is not an instance the host has been given.
  # Resolved, gave up, and a row already withdrawn are
  # `{:error, {:resolved, id}}`. This step is not taken by `reachable/1`.
  @doc false
  def withdraw(g, state, id) when is_integer(id) and is_map(g) do
    n =
      case g do
        %{instances: instances} when is_list(instances) -> length(instances)
        _ -> tuple_size(state)
      end

    cond do
      id < 0 or id >= n ->
        {:error, {:unknown, id}}

      true ->
        case phase(state, id) do
          :held -> {:ok, put_phase(state, id, :withdrawn)}
          :absent -> {:error, {:unknown, id}}
          :resolved -> {:error, {:resolved, id}}
          :gave_up -> {:error, {:resolved, id}}
          :withdrawn -> {:error, {:resolved, id}}
          {:run, _, _, _} -> {:error, {:opened, id}}
        end
    end
  end

  def withdraw(_g, _state, id), do: {:error, {:unknown, id}}

  defp meet_steps(g, state, inst, conf, attempt, known) do
    Enum.map(facts(g, conf).steps, fn {who, dest} ->
      {{:meet, inst.id, who}, put_phase(state, inst.id, {:run, dest, attempt, known})}
    end)
  end

  # A retry restarts the meeting while the task has stopped and the
  # server has not reached `done` or `stop`. One rerun, then give-up.
  # Give-up is resolved for the atom and is not delivered. It seals
  # the same way resolve does. A server already at `stop` stays in this
  # meeting: the instance is unresolved, and a later signal of its key
  # stays held.
  defp retry_step(g, state, inst, conf, attempt, known) do
    facts = facts(g, conf)

    cond do
      not facts.task_dead? ->
        []

      facts.server_terminal? ->
        []

      attempt < @bound ->
        [{{:retry, inst.id}, put_phase(state, inst.id, {:run, g.init, attempt + 1, known})}]

      true ->
        dest = put_phase(state, inst.id, :gave_up)
        [{{:give_up, inst.id}, seal(g, dest)}]
    end
  end

  defp resolve_step(g, state, inst, conf) do
    if facts(g, conf).server_done? do
      dest = put_phase(state, inst.id, :resolved)
      [{{:resolve, inst.id}, seal(g, dest)}]
    else
      []
    end
  end

  # What the steps read of a meeting configuration. It depends on the
  # configuration alone, and a meeting has few of them, so `compose/8`
  # works it out once for each configuration the meeting reaches. A
  # configuration outside that table is worked out on the spot.
  defp facts(%{confs: %{} = confs} = g, conf) do
    case confs do
      %{^conf => facts} -> facts
      _ -> conf_facts(g, conf)
    end
  end

  defp facts(g, conf), do: conf_facts(g, conf)

  defp conf_facts(g, conf) do
    %{
      steps: Meet.steps_of(g.meet, conf),
      task_dead?: task_dead?(g, conf),
      server_terminal?: server_terminal?(g, conf),
      server_done?: server_done?(g, conf)
    }
  end

  defp unresolved?({:run, _, _, _}), do: true
  defp unresolved?(:held), do: true
  defp unresolved?(_), do: false

  defp running?({:run, _, _, _}), do: true
  defp running?(_), do: false

  defp resolved?(:resolved), do: true
  defp resolved?(:gave_up), do: true
  defp resolved?(_), do: false

  defp known?(:absent), do: false
  defp known?(_), do: true

  defp mask(g, state, self) do
    Enum.reduce(g.instances, bit(self), fn inst, acc ->
      if known?(phase(state, inst.id)), do: Bitwise.bor(acc, bit(inst.id)), else: acc
    end)
  end

  defp bit(id), do: Bitwise.bsl(1, id)

  defp put_phase(state, id, phase), do: put_elem(state, id, phase)

  # The server is the party that is not marked. The left party is the
  # server when the mark does not choose. Resolved is that party at
  # `done` with both queues empty. Giving up is resolved without that.
  defp server_done?(g, conf) do
    queues_empty?(conf) and block_kind(g, g.server, conf) == :done
  end

  defp server_terminal?(g, conf) do
    block_kind(g, g.server, conf) in [:done, :stop]
  end

  defp task_dead?(%{task: nil}, _conf), do: false
  defp task_dead?(g, conf), do: ptr(conf, g.task) == :dead

  defp queues_empty?({_, _, [], [], _, _}), do: true
  defp queues_empty?(_), do: false

  defp block_kind(g, side, conf) do
    code = if side == :l, do: g.meet.code_l, else: g.meet.code_r

    case ptr(conf, side) do
      :dead -> :dead
      i -> block_k(Enum.at(code, i))
    end
  end

  defp block_k(%{k: k}), do: k
  defp block_k(_), do: nil

  defp ptr(conf, :l), do: elem(conf, 0)
  defp ptr(conf, :r), do: elem(conf, 1)

  defp roles(mg) do
    may_l = Map.get(mg, :may_l, false)
    may_r = Map.get(mg, :may_r, false)

    cond do
      may_r and not may_l -> {:l, :r}
      may_l and not may_r -> {:r, :l}
      may_l and may_r -> {:l, :r}
      true -> {:l, nil}
    end
  end

  defp fetch_meet(book, name) do
    case Enum.find(book, &match?(%{kind: :meet, name: ^name}, &1)) do
      nil -> {:error, "unknown meeting #{name}"}
      meet -> {:ok, meet}
    end
  end

  @doc """
  The breadth-first path from the start to `state` in a search, as
  `{tag, from, to}` steps. It is the path a safety counterexample
  prints. The start is `[]`.
  """
  def path(%{g: g, parents: parents}, state), do: trace(g, parents, state)

  # A search `prepare/3` builds keeps `{:ids, parent, by_id}`: the
  # number of each state's breadth-first parent (`-1` at the start) and
  # the states by number. The step label is not stored. It is the tag of
  # the parent's first edge into the state, which is the edge that found
  # it, since the parent's edges were settled in that order and the
  # state was unseen before it. A map of state to `{tag, parent}` is
  # the shape a hand-built search uses.
  defp trace(g, {:ids, parent, by_id}, state) do
    id_trace(g, parent, by_id, id_of(g.index, state), state, [])
  end

  defp trace(_g, parents, state) when is_map(parents), do: map_trace(parents, state, [])

  defp id_trace(g, parent, by_id, id, state, acc) do
    case elem(parent, id) do
      -1 ->
        acc

      pid ->
        from = elem(by_id, pid)
        tag = first_tag(edges(g, from), state)
        id_trace(g, parent, by_id, pid, from, [{tag, from, state} | acc])
    end
  end

  defp first_tag([{tag, dest} | _rest], state) when dest == state, do: tag
  defp first_tag([_ | rest], state), do: first_tag(rest, state)

  defp map_trace(parents, state, acc) do
    case Map.get(parents, state) do
      nil -> acc
      {tag, parent} -> map_trace(parents, parent, [{tag, parent, state} | acc])
    end
  end

  defp safety_msg(g, prop, steps, state) do
    case break_path(g, state, prop) do
      nil ->
        live_or_safe(g, {:always, prop}, steps, state)

      more ->
        live_or_safe(g, {:always, prop}, steps ++ more, walk_steps(state, more))
    end
  end

  defp walk_steps(state, []), do: state

  defp walk_steps(state, [{_tag, src, dest} | rest]) when src == state do
    walk_steps(dest, rest)
  end

  # The nested `always` fails along a later path. The message names
  # those steps, so a revert of a kind that is not one-way is visible.
  defp break_path(g, state, {:imp, p, {:always, q}}) do
    if holds(g, state, p) and not holds(g, state, {:always, q}) do
      witness(g, state, q)
    else
      nil
    end
  end

  defp break_path(g, state, {:and, p, q}) do
    break_path(g, state, p) || break_path(g, state, q)
  end

  defp break_path(g, state, {:or, p, q}) do
    cond do
      path = break_path(g, state, p) -> path
      path = break_path(g, state, q) -> path
      true -> nil
    end
  end

  defp break_path(g, state, {:not, p}) do
    if holds(g, state, p), do: nil, else: break_path(g, state, p)
  end

  defp break_path(_g, _state, _prop), do: nil

  defp witness(g, start, prop) do
    walk_witness(g, prop, [{[], start}], MapSet.new())
  end

  defp walk_witness(_g, _prop, [], _seen), do: nil

  defp walk_witness(g, prop, [{path, state} | rest], seen) do
    cond do
      MapSet.member?(seen, state) ->
        walk_witness(g, prop, rest, seen)

      path != [] and not holds(g, state, prop) ->
        path

      true ->
        next =
          for {tag, dest} <- edges(g, state),
              dest != state,
              do: {path ++ [{tag, state, dest}], dest}

        walk_witness(g, prop, rest ++ next, MapSet.put(seen, state))
    end
  end

  # The prefix is the path to the cycle. An empty stem is not copied
  # onto that path. The cycle steps follow `then forever`, then the
  # state those steps return to. A signal held on that state is in the
  # message. The step name alone is the stutter.
  defp live_msg(g, formula, to_c, stem, loop) do
    prefix = to_c ++ stem
    body = pp_form(formula)
    forever = cycle_text(g, loop)

    if prefix == [] do
      "#{body} fails in #{g.family}; then forever: #{forever}"
    else
      "#{body} fails in #{g.family} after #{labels(g, prefix)}; then forever: #{forever}"
    end
  end

  defp cycle_text(_g, []), do: ""

  defp cycle_text(g, [{_tag, src, _dest} | _] = loop) do
    "#{labels(g, loop)}: #{dump(g, src)}"
  end

  defp live_or_safe(g, {:always, prop}, steps, state) do
    body = pp_form({:always, prop})

    if steps == [] do
      "#{body} fails in #{g.family}: #{dump(g, state)}"
    else
      "#{body} fails in #{g.family} after #{labels(g, steps)}: #{dump(g, state)}"
    end
  end

  defp pp_form({:always, prop}), do: "always (#{pp(prop)})"
  defp pp_form({:eventually, prop}), do: "eventually (#{pp(prop)})"
  defp pp_form({:leads_to, p, q}), do: "(#{pp(p)}) leads_to (#{pp(q)})"

  defp labels(g, steps), do: Enum.map_join(steps, ", ", &step_label(g, &1))

  defp step_label(g, {tag, src, dest}), do: step_name(g, src, dest, tag)

  @doc false
  def step_name(g, _src, _dest, {:open, id}), do: "#{who(g, id)} opens"
  def step_name(g, _src, _dest, {:hold, id}), do: "#{who(g, id)} held"
  def step_name(g, _src, _dest, {:resolve, id}), do: "#{who(g, id)} resolves"
  def step_name(g, _src, _dest, {:retry, id}), do: "#{who(g, id)} retries"
  def step_name(g, _src, _dest, {:give_up, id}), do: "#{who(g, id)} gives up"
  def step_name(g, _src, _dest, {:revert, id}), do: "#{who(g, id)} reverts"
  def step_name(_g, _src, _dest, {:close_keys}), do: "the key set closes"
  def step_name(_g, _src, _dest, {:drop_key, key}), do: "#{key} leaves the key set"
  def step_name(_g, _src, _dest, {:ghost, key}), do: "a dropped instance of #{key} arrives"
  def step_name(_g, _src, _dest, {:seal}), do: "a dropped instance resolves"
  def step_name(_g, _src, _dest, {:resolve_once, name}), do: "#{name} resolves"
  def step_name(_g, _src, _dest, {:revert_once, name}), do: "#{name} reverts"
  def step_name(_g, _src, _dest, :stay), do: "the family has finished"
  def step_name(_g, _src, _dest, :redeliver), do: "a message is redelivered"

  def step_name(g, src, dest, {:meet, id, who}) do
    "#{who(g, id)} #{meet_name(g, who, run_conf(phase(src, id)), run_conf(phase(dest, id)))}"
  end

  def step_name(_g, _src, _dest, tag), do: "the family steps (#{inspect(tag)})"

  defp meet_name(g, who, _src, _dest) when who in [:ldie, :rdie] do
    "#{side_name(g, side(who))} died"
  end

  defp meet_name(g, who, _src, _dest) when who in [:ldrop, :rdrop] do
    "#{side_name(g, side(who))} dropped"
  end

  defp meet_name(g, who, src, dest) do
    side = side(who)

    if fail_fire?(block_at(g, side, src), dest, side) do
      "#{side_name(g, side)} #{fail_word(g, side, dest)}"
    else
      "#{side_name(g, side)} #{block_show(g, side, src)}"
    end
  end

  defp fail_fire?(%{fail: fail}, dest, side) when is_integer(fail), do: ptr(dest, side) == fail
  defp fail_fire?(_, _, _), do: false

  defp fail_word(g, side, dest) do
    case block_kind(g, side, dest) do
      :stop -> "fail stop"
      :done -> "fail done"
      _ -> "fail"
    end
  end

  defp block_at(g, side, conf) do
    code = if side == :l, do: g.meet.code_l, else: g.meet.code_r

    case ptr(conf, side) do
      :dead -> nil
      i -> Enum.at(code, i)
    end
  end

  defp side(:lside), do: :l
  defp side(:rside), do: :r
  defp side(:ldie), do: :l
  defp side(:rdie), do: :r
  defp side(:ldrop), do: :l
  defp side(:rdrop), do: :r

  defp side_name(g, :l), do: g.meet.name_l
  defp side_name(g, :r), do: g.meet.name_r

  defp block_show(g, side, conf) do
    code = if side == :l, do: g.meet.code_l, else: g.meet.code_r

    case ptr(conf, side) do
      :dead -> "dead"
      i -> show(Enum.at(code, i))
    end
  end

  defp show(%{show: show}), do: show
  defp show(_), do: "?"

  defp run_conf({:run, conf, _, _}), do: conf

  @doc false
  def dump(g, state) do
    Enum.map_join(g.instances, "; ", fn inst ->
      "#{who(g, inst.id)}: #{phase_name(phase(state, inst.id))}"
    end)
  end

  defp who(g, id) do
    inst = Map.fetch!(g.by_id, id)
    "#{inst.key} #{inst.kind} #{inst.index}"
  end

  defp phase_name(:absent), do: "absent"
  defp phase_name(:held), do: "held"
  defp phase_name(:resolved), do: "resolved"
  defp phase_name(:gave_up), do: "gave up"
  defp phase_name(:withdrawn), do: "withdrawn"
  defp phase_name({:run, _, 0, _}), do: "running"
  defp phase_name({:run, _, _, _}), do: "retrying"

  defp pp({:always, p}), do: "always (#{pp(p)})"
  defp pp({:not, p}), do: "not #{pp(p)}"
  defp pp({:and, p, q}), do: "#{pp(p)} and #{pp(q)}"
  defp pp({:or, p, q}), do: "#{pp(p)} or #{pp(q)}"
  defp pp({:imp, p, q}), do: "(#{pp(p)}) implies (#{pp(q)})"
  defp pp({atom, key, kind}), do: "#{atom} #{key} #{kind}"
  defp pp({:member, key}), do: "member #{key}"
  defp pp({:opened_once, name}), do: "opened #{name}"
  defp pp({:resolved_once, name}), do: "resolved #{name}"
  defp pp(true), do: "true"
  defp pp(false), do: "false"

  @doc false
  # Held, or closed with every member key `some_resolved` on the named
  # kind. An empty member set makes the second side true. A family with
  # no once step has nothing to discharge.
  def obligation_ok?(%{g: g, states: states}) do
    if key_set?(g) do
      Enum.all?(states, fn state ->
        Enum.all?(Enum.filter(g.once, &held_step?/1), fn step ->
          phase = once_phase(g, state, step)

          phase == :held or
            (phase in [:open, :resolved] and closed?(g, state) and members_done?(g, state, step))
        end)
      end)
    else
      true
    end
  end

  defp attach_once(g, %{rules: rules}) do
    steps =
      for %{ctor: name, hold: {:once, %{until: until}}} <- rules do
        %{name: name, until: until}
      end

    case steps do
      [] ->
        g

      _ ->
        base = length(g.instances)
        # The closed flag and the member word belong to a `for every
        # key` step. A family whose once steps all have no hold keeps
        # only the phase slots, so `member k` is the no-once reading.
        prefix = if Enum.any?(steps, &held_step?/1), do: 2, else: 0

        indexed =
          Enum.with_index(steps, fn step, i ->
            Map.put(step, :slot, base + prefix + i)
          end)

        acc0 =
          if prefix == 2 do
            append_slot(append_slot(g.start, false), 0)
          else
            g.start
          end

        start =
          Enum.reduce(indexed, acc0, fn step, acc ->
            append_slot(acc, if(held_step?(step), do: :held, else: :open))
          end)

        g |> Map.put(:start, start) |> Map.put(:once, indexed)
    end
  end

  defp attach_once(g, _family), do: g

  defp once_named(g, name) do
    Enum.find(Map.get(g, :once, []), &(&1.name == name))
  end

  # True when the state carries a closed flag and a member word: at
  # least one once step is `held until … for every key`. An unheld-only
  # family, or a family with no once step, has neither slot.
  defp key_set?(g), do: Enum.any?(Map.get(g, :once, []), &held_step?/1)

  # Index of the closed flag. Only read when `key_set?/1` is true.
  defp once_base(g), do: length(g.instances)

  defp closed?(g, state), do: elem(state, once_base(g)) == true

  defp members_word(g, state), do: elem(state, once_base(g) + 1)

  defp once_phase(_g, state, step), do: elem(state, step.slot)

  defp append_slot(tuple, elem), do: Tuple.insert_at(tuple, tuple_size(tuple), elem)

  defp put_once(_g, state, step, phase), do: put_elem(state, step.slot, phase)

  defp put_closed(g, state, flag), do: put_elem(state, once_base(g), flag)

  defp key_bit(g, key) do
    case Enum.find_index(g.keys, &(&1 == key)) do
      nil -> nil
      i -> Bitwise.bsl(1, i)
    end
  end

  defp member?(g, state, key) do
    case key_bit(g, key) do
      nil -> false
      bit -> Bitwise.band(members_word(g, state), bit) != 0
    end
  end

  defp set_member(g, state, key) do
    case key_bit(g, key) do
      nil -> state
      bit -> put_elem(state, once_base(g) + 1, Bitwise.bor(members_word(g, state), bit))
    end
  end

  defp clear_member(g, state, key) do
    case key_bit(g, key) do
      nil ->
        state

      bit ->
        put_elem(
          state,
          once_base(g) + 1,
          Bitwise.band(members_word(g, state), Bitwise.bnot(bit))
        )
    end
  end

  defp note_member(g, state, key) do
    if key_set?(g), do: set_member(g, state, key), else: state
  end

  defp closed_out?(g, state, inst) do
    key_set?(g) and closed?(g, state) and not member?(g, state, inst.key)
  end

  defp once_locks?(g, state, kind) do
    Enum.any?(Map.get(g, :once, []), fn step ->
      step.until == kind and once_phase(g, state, step) in [:open, :resolved]
    end)
  end

  defp until_kind_met?(g, state, key, kind) do
    case once_named(g, kind) do
      nil ->
        Enum.any?(of_kind(g, key, kind), fn other -> resolved?(phase(state, other.id)) end)

      step ->
        once_phase(g, state, step) == :resolved
    end
  end

  defp members_done?(g, state, step) do
    Enum.all?(g.keys, fn key ->
      not member?(g, state, key) or key_resolved?(g, state, key, step.until)
    end)
  end

  defp key_resolved?(g, state, key, kind) do
    Enum.any?(of_kind(g, key, kind), fn inst -> resolved?(phase(state, inst.id)) end)
  end

  # Each held step opens on its own `until` once the set is closed.
  # Member bits and instance phases stay put, so `members_done?` reads
  # `state`. An empty member set is done. A classic family has no list.
  defp seal(g, state) do
    if key_set?(g) and closed?(g, state) do
      Enum.reduce(g.once, state, fn step, st ->
        if once_phase(g, st, step) == :held and members_done?(g, state, step) do
          put_once(g, st, step, :open)
        else
          st
        end
      end)
    else
      state
    end
  end

  defp close_edges(g, state) do
    if closed?(g, state) do
      []
    else
      [{{:close_keys}, seal(g, put_closed(g, state, true))}]
    end
  end

  defp drop_edges(g, state) do
    if once_frozen?(g, state) do
      []
    else
      g.keys
      |> Enum.filter(&member?(g, state, &1))
      |> Enum.filter(&idle_key?(g, state, &1))
      |> Enum.map(fn key ->
        dest = clear_member(g, state, key)
        dest = if closed?(g, dest), do: seal(g, dest), else: dest
        {{:drop_key, key}, dest}
      end)
    end
  end

  defp once_frozen?(g, state) do
    Enum.any?(Map.get(g, :once, []), fn step ->
      held_step?(step) and once_phase(g, state, step) in [:open, :resolved]
    end)
  end

  defp idle_key?(g, state, key) do
    Enum.all?(of_key(g, key), fn inst -> not unresolved?(phase(state, inst.id)) end)
  end

  defp held_step?(%{until: until}), do: not is_nil(until)

  # Closing and dropping keys exist only for a `for every key` step.
  defp held_once_edges(g, state) do
    if key_set?(g) do
      close_edges(g, state) ++ drop_edges(g, state) ++ ghost_edges(g, state)
    else
      []
    end
  end

  # A resolved step with no hold goes back to open on a `may revert`
  # family. The mirror refuses it while an instance that waits `until`
  # it is open or resolved.
  defp revert_once_edges(%{revert: mode} = g, state) when mode in [:mirror, :free] do
    Enum.flat_map(g.once, fn step ->
      if not held_step?(step) and once_phase(g, state, step) == :resolved and
           not one_way_kind?(g, step.name) and
           (mode == :free or not once_waiter_live?(g, state, step.name)) do
        [{{:revert_once, step.name}, put_once(g, state, step, :open)}]
      else
        []
      end
    end)
  end

  defp revert_once_edges(_g, _state), do: []

  defp once_waiter_live?(g, state, name) do
    Enum.any?(g.instances, fn inst ->
      blocking_phase?(phase(state, inst.id)) and
        case g.rules[inst.kind] do
          {:named, %{until: until}} -> name in until
          _ -> false
        end
    end)
  end

  defp resolve_once_edges(g, state) do
    Enum.flat_map(Map.get(g, :once, []), fn step ->
      if once_phase(g, state, step) == :open do
        [{{:resolve_once, step.name}, put_once(g, state, step, :resolved)}]
      else
        []
      end
    end)
  end

  # ---------------------------------------------------------------------
  # Smaller models: `muro check --family-search cone`.
  #
  # Under `:cone` each `always` instance over a family that no hold-rule
  # lemma discharges is decided on a smaller model built for it. A `for
  # every key` obligation is not searched.
  # The model keeps the per-key kinds and once steps the property reads
  # and drops the rest of the script. A property that holds there holds
  # on the full search. A property that does not hold there, or that
  # this section cannot reduce, is decided on the full search, and that
  # verdict is the one printed. A counterexample of a smaller model is
  # never printed.
  #
  # Soundness. Write `proj(s)` for a full state with the dropped
  # instances and dropped once steps removed: the kept phases, with each
  # opening mask restricted to kept instances, the closed flag and the
  # member word when the smaller model has a `for every key` step, and
  # the kept once phases. `proj(start)` is the smaller model's start.
  # Every full step `s -> t` is either a stutter (`proj(s) == proj(t)`)
  # or a step of the smaller model from `proj(s)` to `proj(t)`:
  #
  # - A step of a dropped instance or a dropped once step changes only
  #   dropped slots, except that an arrival sets its key's member bit.
  #   That bit is the ghost step below. A resolve or give-up of a dropped
  #   instance also runs `seal/2`, and so does the smaller model's seal
  #   step below, at any time. On today's steps that full seal opens no
  #   kept step anyway: a kept held step keeps its `until` kind (the
  #   closure below), every event that can make "closed and every member
  #   key resolved" true (a close, a drop, a resolve or give-up of that
  #   kind) already ran `seal/2` on its own state, and a held once step
  #   has no revert. The seal step keeps the argument from resting on
  #   that invariant, so a later step kind that changes member bits or
  #   phases of an `until` kind without running `seal/2` does not break
  #   it.
  # - A step of a kept instance reads its own phase and the meeting,
  #   which are the same, and the guards below. Every guard of the
  #   smaller model is implied by the full one, so the step is enabled
  #   there, and it writes the same kept slots. `opens?/3`: `earlier` and
  #   `any` read fewer instances; a named rule's `while` and `until` keep
  #   only kept names (`smaller_rules/3`). Dropping a `while` name drops
  #   a blocker. Dropping an `until` name drops a wait. Both add
  #   behaviour. The revert mirror and `once_locks?/3` read fewer
  #   blockers. `closed_out?/3` reads the same member bit when the
  #   smaller model has a `for every key` step. When it has none, the
  #   smaller model has no key set, and the full model's refusal of a
  #   closed-out arrival is a guard it lacks, which only adds behaviour.
  # - An arrival is the one step whose result, not only whether it is
  #   enabled, reads a guard: it opens when `opens?/3` holds and is held
  #   otherwise. Where a dropped name or a dropped instance loosens that
  #   guard, the full search may hold an instance the smaller model would
  #   open. Such an instance may arrive held in the smaller model as well
  #   (`loose/4`, `arrivals/3`), and its held phase opens under the
  #   looser guard.
  # - `close_keys` is the same step. `drop_key` reads idleness of the
  #   kept instances only, and `once_frozen?/2` of the kept held steps
  #   only, so it is enabled whenever the full one is.
  # - A kept once step's resolve is the same step. Its revert reads the
  #   waiters among the kept instances only.
  #
  # Membership. A dropped instance's arrival sets its key's member bit,
  # and the full model refuses it when the key set is closed and the key
  # is not a member. Each key with a dropped instance gets one ghost
  # step that sets that bit under the same condition, at any time, any
  # number of times. Its idleness is unknown, so `drop_key` does not
  # wait for it. The member word of the smaller model is therefore every
  # member word the full model reaches, and more.
  #
  # Seal. A dropped instance's resolve or give-up runs `seal/2` on the
  # full search. The smaller model has a seal step that runs `seal/2` on
  # the kept slots whenever that changes them, so it matches that step
  # whatever the kept state is.
  #
  # So every full reachable state projects onto a reachable state of the
  # smaller model. An instance of the formula reads only kept slots: the
  # atoms `opened`, `held`, `some_resolved`, `earlier_resolved` of a kept
  # kind, `opened` and `resolved` of a kept once step, and `member` when
  # every `for every key` step is kept. It has the same value on `s` and
  # `proj(s)`, so `always` on the smaller model is `always` on the full
  # one. The obligation reads the step, its `until` kind, the closed
  # flag and the member word, the same way.
  #
  # Not reduced, decided on the full search instead:
  # - `resolved k kind`: it reads the running instances of every kind of
  #   that key.
  # - a nested `always`: it is reachability from a state, which the
  #   smaller model over-approximates, and a negation would flip it.
  # - `member k` on a family with no `for every key` step: membership is
  #   then any arrival of the key.
  # - a family marked `in order` or `dense`: those guards read arrivals
  #   of every instance of a key.
  # - `eventually` and `leads_to`: a stutter of a dropped instance is not
  #   a step the smaller model has to take, so a lasso there says nothing.
  # - a property whose cone is the whole script.
  #
  # Closure. A kept held once step keeps its `until` kind: dropping it
  # would leave the step held forever and remove behaviour.
  #
  # Formal soundness proof. The simulation and soundness theorems are
  # proved in `agda/Muro/Family/Cone.agda` (under `--safe --without-K`),
  # over the unified keyed-family step relation in
  # `agda/Muro/Family/Unified.agda`:
  # - `Muro.Family.Cone.sim-init`, `sim-step`, `sim-reach`: every full
  #   step maps to 0 or 1 step of the cone-reduced model (`cStep`,
  #   `cArriveHeld`, `cGhost`, `cSeal`), preserving `Sim`.
  # - `Muro.Family.Cone.sim-row-count`, `sim-shrink`: the cone state
  #   keeps only rows of kept kinds (`length (rows c) ≤ length (rows s)`).
  # - `Muro.Family.Cone.sim-sat`: every `ConeProp` (boolean connectives
  #   and `opened`, `held`, `some_resolved`, `earlier_resolved`,
  #   `opened_once`, `resolved_once`, `member`) agrees on related states.
  # - `Muro.Family.Cone.cone-always-sound` (and `-unbounded`) and
  #   `Muro.Family.Cone.cone-obligation-sound` (and `-unbounded`):
  #   any `always` property over `ConeProp`, and any `for every key`
  #   obligation, that holds on every reachable state of the cone model
  #   holds on every reachable state of the full family.
  #
  # What remains trusted: that this Elixir search (`compose/9`,
  # `prepare_smaller/3`, `holds/3`) mirrors `Muro.Family.Unified` and
  # `Muro.Family.Cone` (plus the fixed instance script and meeting
  # internals). A new step kind, or a guard whose result (not only
  # whether its step is enabled) reads a dropped slot, must be added to
  # `Muro.Family.Unified`/`Muro.Family.Cone` and checked there, or
  # decided on the full search.

  @doc """
  How `always` formulas over a keyed family are decided:
  `--family-search`, stored as the `:family_search` application value.
  `:cone` (the default) decides each reducible `always` formula that no
  hold-rule lemma discharges on a smaller model first and uses the full
  search only when that model does not show it holds. `:full` decides
  every non-lemma formula on the one full search. A `for every key`
  obligation is discharged by
  `Muro.Family.Unified.once-every-obligation` without a search. `eventually` and `leads_to`
  always use the full search.
  """
  def search_mode, do: Application.get_env(:muro, :family_search, :cone)

  @doc false
  # A lazy family search for `:cone`. The full search is built at most
  # once, when a property needs it, and dropped by `cone_release/1`.
  def cone_prep(book, family), do: {:cone, %{book: book, family: family, ref: make_ref()}}

  # Memory. `--max-states` bounds each search, not their sum, so the
  # family holds one search at a time: the last smaller model built, or
  # the full search. Building the full search drops the smaller model,
  # and once the full search fits, every later property of the family is
  # decided on it instead of on a new smaller model. A cut whose smaller
  # model did not show its property, or passed `--max-states`, is
  # recorded and goes straight to the full search, so it is not built
  # again. Formulas that share a cut usually sit next to each other, and
  # a model built twice costs time, not memory.
  @doc false
  def cone_full({:cone, %{book: book, family: family, ref: ref}}) do
    key = cone_key(ref, :full)

    case Process.get(key) do
      nil ->
        drop_smaller(ref)
        result = prepare(book, family)
        Process.put(key, result)
        result

      result ->
        result
    end
  end

  # `{:ok, search}` for the cut, or `:full` when the property goes to
  # the full search.
  defp smaller_search({:cone, %{book: book, family: family, ref: ref}}, cut) do
    key = cone_key(ref, :smaller)

    cond do
      match?({:ok, _}, Process.get(cone_key(ref, :full))) ->
        :full

      MapSet.member?(Process.get(cone_key(ref, :failed), MapSet.new()), cut) ->
        :full

      true ->
        case Process.get(key) do
          {^cut, search} ->
            {:ok, search}

          _ ->
            drop_smaller(ref)

            case prepare_smaller(book, family, cut) do
              {:ok, search} ->
                Process.put(key, {cut, search})
                {:ok, search}

              {:error, _} ->
                fail_cut(ref, cut)
            end
        end
    end
  end

  defp fail_cut(ref, cut) do
    key = cone_key(ref, :failed)
    Process.put(key, MapSet.put(Process.get(key, MapSet.new()), cut))
    :full
  end

  defp drop_smaller(ref) do
    if Process.delete(cone_key(ref, :smaller)), do: :erlang.garbage_collect()
  end

  defp cone_key(ref, what), do: {__MODULE__, :cone, ref, what}

  @doc false
  def cone_release({:cone, %{ref: ref}}) do
    for what <- [:full, :smaller, :failed], do: Process.delete(cone_key(ref, what))
    :ok
  end

  @doc false
  # `{:smaller, states, transitions}` when every instance of an `always`
  # formula holds on the smaller model of its cut. `prop_cone/3` reads
  # kinds and once steps, not keys, so every instance has the same cut.
  # Otherwise the full search's verdict, the same `decide/2` returns.
  def decide_cone({:cone, %{book: book, family: family}} = cone, formula) do
    case peel(formula, []) do
      {:error, _} = err ->
        err

      {:ok, {binders, {:always, prop}}} ->
        props = instantiate(prop, binders, script_keys(book, family))

        case smaller_verdict(cone, prop_cone(book, family, prop), props) do
          {:ok, n, m} -> {:smaller, n, m}
          :full -> full_decide(cone, formula)
        end

      {:ok, {_binders, body}} when elem(body, 0) in [:eventually, :leads_to] ->
        full_decide(cone, formula)

      {:ok, _} ->
        {:error, @shape_msg}
    end
  end

  defp full_decide(cone, formula) do
    case cone_full(cone) do
      {:ok, search} -> decide(search, formula)
      {:error, _} = err -> err
    end
  end

  @doc false
  # `{:ok, lines}` when the obligation of every `for every key` step
  # holds on that step's smaller model, one line per step. `:full` when
  # one does not, or cannot be reduced: the caller reads the full search.
  def obligation_cone({:cone, %{family: family}} = cone) do
    Enum.reduce_while(held_steps(family), {:ok, []}, fn name, {:ok, lines} ->
      case obligation_line(cone, name) do
        {:ok, line} -> {:cont, {:ok, lines ++ [line]}}
        :full -> {:halt, :full}
      end
    end)
  end

  defp obligation_line({:cone, %{book: book, family: family, ref: ref}} = cone, name) do
    with {:ok, cut} <- cone_of(book, family, MapSet.new(), MapSet.new([name])),
         {:ok, search} <- smaller_search(cone, cut) do
      if obligation_ok?(search) do
        {:ok,
         "#{name}: for every key holds in #{length(search.states)} reachable states " <>
           "of its smaller model, " <> transitions_text(search.transitions)}
      else
        fail_cut(ref, cut)
      end
    end
  end

  defp transitions_text(1), do: "1 transition"
  defp transitions_text(m), do: "#{m} transitions"

  defp script_keys(book, family) do
    book |> instances(family) |> Enum.map(& &1.key) |> Enum.uniq()
  end

  # Every instance on the smaller model of the cut. A cut that does not
  # show them is recorded, so the next property on it goes to the full
  # search.
  defp smaller_verdict(_cone, :full, _props), do: :full

  defp smaller_verdict({:cone, %{ref: ref}} = cone, {:ok, cut}, props) do
    with {:ok, %{g: g, states: states, transitions: m}} <- smaller_search(cone, cut) do
      if every_state_holds?(g, states, props) do
        {:ok, length(states), m}
      else
        fail_cut(ref, cut)
      end
    end
  end

  defp every_state_holds?(g, states, props) do
    with_always_memo(fn ->
      Enum.all?(props, fn prop -> Enum.all?(states, &holds(g, &1, prop)) end)
    end)
  end

  defp prop_cone(book, family, prop) do
    case prop_reads(prop) do
      :full ->
        :full

      reads ->
        kinds = for {:kind, kind} <- reads, into: MapSet.new(), do: kind
        onces = for {:once, name} <- reads, into: MapSet.new(), do: name

        onces =
          if :member in reads do
            if held_steps(family) == [],
              do: :none,
              else: MapSet.union(onces, MapSet.new(held_steps(family)))
          else
            onces
          end

        if onces == :none, do: :full, else: cone_of(book, family, kinds, onces)
    end
  end

  defp held_steps(family) do
    for %{ctor: name, hold: {:once, %{until: kind}}} <- family.rules, kind != nil, do: name
  end

  # What one prop reads: `{:kind, kind}`, `{:once, name}`, `:member`, or
  # `:full` when the prop is not reduced.
  defp prop_reads(prop) do
    reads = collect_reads(prop, [])
    if :full in reads, do: :full, else: reads
  end

  defp collect_reads(b, acc) when is_boolean(b), do: acc
  defp collect_reads({:not, p}, acc), do: collect_reads(p, acc)

  defp collect_reads({op, p, q}, acc) when op in [:and, :or, :imp],
    do: collect_reads(q, collect_reads(p, acc))

  defp collect_reads({atom, _key, kind}, acc)
       when atom in [:opened, :held, :some_resolved, :earlier_resolved],
       do: [{:kind, kind} | acc]

  defp collect_reads({:member, _key}, acc), do: [:member | acc]
  defp collect_reads({:opened_once, name}, acc), do: [{:once, name} | acc]
  defp collect_reads({:resolved_once, name}, acc), do: [{:once, name} | acc]
  defp collect_reads(_other, acc), do: [:full | acc]

  # The kept kinds and once steps, closed over `until` of each kept held
  # once step. `:full` when the family is narrowed, or when nothing is
  # dropped.
  defp cone_of(book, family, kinds, onces) do
    once_rules =
      for %{ctor: name, hold: {:once, %{until: until}}} <- family.rules,
          into: %{},
          do: {name, until}

    onces = MapSet.filter(onces, &Map.has_key?(once_rules, &1))

    kinds =
      Enum.reduce(onces, kinds, fn name, acc ->
        case once_rules[name] do
          nil -> acc
          kind -> MapSet.put(acc, kind)
        end
      end)

    narrow = Muro.Contract.narrowing(book, family.name)
    all_kinds = book |> instances(family) |> MapSet.new(& &1.kind)

    cond do
      narrow.in_order or narrow.dense -> :full
      MapSet.subset?(all_kinds, kinds) and map_size(once_rules) == MapSet.size(onces) -> :full
      true -> {:ok, %{kinds: kinds, onces: onces}}
    end
  end

  # The kept instances keep their key, kind and creation index, and are
  # numbered again from 0. The kept rules keep only kept names.
  defp prepare_smaller(book, family, %{kinds: kinds, onces: onces}) do
    with {:ok, meet} <- fetch_meet(book, family.meeting),
         {:ok, %{g: mg, cs: confs}} <- Muro.Temporal.prepare(book, meet.name, :ok) do
      all = instances(book, family)
      {kept, dropped} = Enum.split_with(all, &MapSet.member?(kinds, &1.kind))
      kept = Enum.with_index(kept, fn inst, id -> %{inst | id: id} end)
      small = %{family | rules: smaller_rules(family.rules, kinds, onces)}
      rules = Map.new(small.rules, &{&1.ctor, &1.hold})
      one_way = one_way_set(small)
      mode = revert_mode(family, [])
      narrow = %{in_order: false, dense: false}

      ghosts = dropped |> Enum.map(& &1.key) |> Enum.uniq()

      extra = %{
        keys: all |> Enum.map(& &1.key) |> Enum.uniq(),
        ghosts: ghosts,
        loose: loose(kept, family.rules, MapSet.union(kinds, onces), ghosts)
      }

      remember(
        {:smaller, mg, kept, rules, one_way, family.name, Map.get(family, :redeliver, false),
         mode, extra, max_states()},
        fn -> compose(small, mg, confs, kept, rules, one_way, narrow, mode, extra) end
      )
    end
  end

  # The kept instances whose `opens?/3` reads something dropped: a named
  # rule that names a dropped kind or step, and `earlier` or `any` on a
  # key with a dropped instance. On the full search such an instance may
  # arrive held where the smaller model would open it, so the smaller
  # model may hold it too (`arrivals/3`).
  defp loose(kept, rules, names, ghosts) do
    holds = Map.new(rules, &{&1.ctor, &1.hold})

    for inst <- kept,
        loose_rule?(holds[inst.kind], inst.key, names, ghosts),
        into: MapSet.new(),
        do: inst.id
  end

  defp loose_rule?({:named, %{while: while, until: until}}, _key, names, _ghosts) do
    Enum.any?(while ++ until, &(not MapSet.member?(names, &1)))
  end

  defp loose_rule?(hold, key, _names, ghosts) when hold in [:earlier, :any], do: key in ghosts
  defp loose_rule?(_hold, _key, _names, _ghosts), do: false

  defp smaller_rules(rules, kinds, onces) do
    kept = MapSet.union(kinds, onces)

    for rule <- rules, MapSet.member?(kept, rule.ctor) do
      case rule.hold do
        {:named, %{while: while, until: until} = spec} ->
          %{
            rule
            | hold:
                {:named,
                 %{
                   spec
                   | while: Enum.filter(while, &MapSet.member?(kept, &1)),
                     until: Enum.filter(until, &MapSet.member?(kept, &1))
                 }}
          }

        _ ->
          rule
      end
    end
  end

  # A dropped instance arrives: its key becomes a member, unless the key
  # set is closed and the key is not one already (`closed_out?/3`). A
  # dropped instance resolves or gives up: `seal/2` runs, as it does on
  # the full search.
  defp ghost_edges(g, state) do
    ghosts = Map.get(g, :ghosts, [])
    sealed = if ghosts == [], do: state, else: seal(g, state)
    seals = if sealed == state, do: [], else: [{{:seal}, sealed}]

    if closed?(g, state) do
      seals
    else
      arrivals =
        for key <- ghosts,
            not member?(g, state, key),
            do: {{:ghost, key}, set_member(g, state, key)}

      arrivals ++ seals
    end
  end
end
