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

  def check(book, %{meeting: meeting, key: key, rules: rules}, status) when is_list(book) do
    with :ok <- Muro.ChoreoFamily.not_choreography(book, meeting),
         :ok <- meeting_ok(meeting, status),
         :ok <- buffered(book, meeting),
         {:ok, data} <- closed_kind(book, key) do
      rules_ok(data, rules)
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
      decide(book, family, formula, prep)
    end
  end

  def judge_formula(_book, %{name: name}, _formula, {:error, _}, _prep) do
    {:error, "skipped because #{name} does not check"}
  end

  def judge_formula(_book, %{name: name}, _formula, {:error, _, _}, _prep) do
    {:error, "skipped because #{name} does not check"}
  end

  defp decide(book, family, formula, :auto) do
    case Muro.Family.Graph.prepare(book, family) do
      {:ok, search} -> Muro.Family.Graph.decide(search, formula)
      {:error, _} = err -> err
    end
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
  def needs_graph?(book, %{key: nil}, formulas) when is_list(book) and is_list(formulas),
    do: false

  def needs_graph?(book, %{key: key} = family, formulas)
      when is_list(book) and is_list(formulas) do
    case closed_kind(book, key) do
      {:ok, data} ->
        once = once_names(family)

        Enum.any?(formulas, fn formula ->
          formula?(formula) and walk_formula(book, data, once, %{}, formula) == :ok
        end)

      _ ->
        false
    end
  end

  @doc false
  # The built-in obligation of each `for every key` step. A family
  # without one is `:ok` and prints only `line/1`. The extra lines are
  # the step and the vacuous empty set. They are printed even when the
  # script never closes an empty set.
  def discharge(_book, %{key: nil}), do: :ok

  def discharge(book, family) do
    case once_lines(family) do
      [] ->
        :ok

      lines ->
        case Muro.Family.Graph.prepare(book, family) do
          {:ok, search} ->
            if Muro.Family.Graph.obligation_ok?(search) do
              {:notes, lines}
            else
              {:error, "a once step opens before every member key has resolved"}
            end

          {:error, msg} ->
            {:error, msg}
        end
    end
  end

  @doc false
  def once_lines(%{rules: rules}) when is_list(rules) do
    Enum.flat_map(rules, fn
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
