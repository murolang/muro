defmodule Muro.GoOnceBooks do
  @moduledoc false
  # Books and traces for the `for every key` steps of a Go family dispatcher.
  # A trace is a list of host operations. `Muro.Family.Step` and the generated
  # Elixir order-check dispatcher run the same list, and the Go tests replay it.

  @meet """
  data Report : Type where
    ok : Report

  session task-work := send Report end
  session server-wait := recv Report end

  conform task : task-work := put ok done

  conform server : server-wait :=
    get (r : Report) done

  meet deploy : server with task buffer 1
  """

  @step """
  data Step : Type where
    front : Step
    worker : Step
  """

  @drain """
  data Step : Type where
    drained : Step
    cleanup : Step
  """

  @doc "A once step with no hold, free to revert, and a worker held on it."
  def unheld do
    @step <>
      "\n" <>
      @meet <>
      """

      family rollout : deploy per key of Step may revert
        front never held
        released once doc "the library change is merged and published"
        worker held until front resolved, released resolved
      """
  end

  @doc "The same step marked never reverted."
  def unheld_one_way do
    @step <>
      "\n" <>
      @meet <>
      """

      family rollout : deploy per key of Step may revert
        front never held
        released once doc "the library change is merged and published", never reverted
        worker held until front resolved, released resolved
      """
  end

  @doc "A once step with no hold on a family that may not revert."
  def unheld_plain do
    @step <>
      "\n" <>
      @meet <>
      """

      family rollout : deploy per key of Step
        front never held
        released once
        worker held until front resolved, released resolved
      """
  end

  @doc "A family with no once step."
  def plain do
    @step <>
      "\n" <>
      @meet <>
      """

      family rollout : deploy per key of Step
        front never held
        worker held until front resolved
      """
  end

  @doc "One held once step, no revert."
  def held do
    @drain <>
      "\n" <>
      @meet <>
      """

      family rollout : deploy per key of Step
        drained never held
        cleanup held until publish resolved
        publish once doc "announce the release once every key has drained", held until drained resolved for every key
      """
  end

  @doc "A held once step on a family that may revert."
  def held_revert do
    @drain <>
      "\n" <>
      @meet <>
      """

      family rollout : deploy per key of Step may revert
        drained never held
        cleanup held until publish resolved
        publish once, held until drained resolved for every key
      """
  end

  @doc "Two held once steps on different kinds, and a row that waits on both."
  def two_held do
    """
    data Step : Type where
      drained : Step
      cleanup : Step
      done : Step

    """ <>
      @meet <>
      """

      family rollout : deploy per key of Step
        drained never held
        cleanup never held
        done held until announce resolved, wrap resolved
        announce once, held until drained resolved for every key
        wrap once, held until cleanup resolved for every key
      """
  end

  @doc "The unheld step and the held step together, the shape of a rollout."
  def mixed do
    @step <>
      "\n" <>
      @meet <>
      """

      family rollout : deploy per key of Step may revert
        front never held
        released once doc "the library change is merged and published"
        worker held until front resolved, released resolved
        publish once doc "the release without the old call", held until worker resolved for every key
      """
  end

  @doc "The mixed family with the unheld step marked never reverted."
  def mixed_one_way do
    @step <>
      "\n" <>
      @meet <>
      """

      family rollout : deploy per key of Step may revert
        front never held
        released once, never reverted
        worker held until front resolved, released resolved
        publish once, held until worker resolved for every key
      """
  end

  @doc "Every book, by name."
  def books do
    [
      {"unheld.muro", unheld()},
      {"unheld_one_way.muro", unheld_one_way()},
      {"unheld_plain.muro", unheld_plain()},
      {"held.muro", held()},
      {"held_revert.muro", held_revert()},
      {"two_held.muro", two_held()},
      {"mixed.muro", mixed()},
      {"mixed_one_way.muro", mixed_one_way()}
    ]
  end

  @doc """
  `{name, ctors, rules, once}` of the first keyed family of a parsed book.

  `rules` is the map `Muro.Family.Step` reads, with one `{:once, _}` entry
  per `for every key` step. `once` is what `Step.boot/1` takes.
  """
  def rules_of(book) do
    fam = Enum.find(book, &(&1.kind == :family and &1.key != nil))
    data = Enum.find(book, &(&1.kind == :data and &1.name == fam.key))
    ctors = Enum.map(data.ctors, & &1.name)
    rules = fam.rules || []
    by = Map.new(rules, &{&1.ctor, &1.hold})

    map =
      Map.new(ctors, fn ctor -> {String.to_atom(ctor), hold_atom(Map.get(by, ctor))} end)

    once =
      for %{ctor: name, hold: {:once, %{until: until}}} <- rules do
        %{name: String.to_atom(name), until: until && String.to_atom(until)}
      end

    map =
      Enum.reduce(once, map, fn step, acc ->
        Map.put(acc, step.name, {:once, %{until: step.until}})
      end)

    map = if fam.revert, do: Map.put(map, {:mark, :revert}, true), else: map

    one_way = for %{ctor: ctor, one_way: true} <- rules, do: String.to_atom(ctor)

    map =
      if one_way == [], do: map, else: Map.put(map, {:mark, :one_way}, MapSet.new(one_way))

    {fam.name, ctors, map, once}
  end

  defp hold_atom(nil), do: :never
  defp hold_atom(hold) when hold in [:never, :earlier, :any], do: hold

  defp hold_atom({:named, %{while: w, until: u}}) do
    {:named, %{while: Enum.map(w, &String.to_atom/1), until: Enum.map(u, &String.to_atom/1)}}
  end

  @doc "True when the family has a once step that is held until a kind."
  def held?(once), do: Enum.any?(once, &(&1.until != nil))

  @doc """
  A seeded trace. Ids run past the once steps and the rows, so a call
  names an id that is a step, a row, or nothing.
  """
  def fuzz(ctors, once, n, seed) do
    :rand.seed(:exsss, seed)
    once_n = length(once)
    held = held?(once)

    Enum.map(1..n, fn i ->
      key = Enum.random(~w(a b c))
      ctor = Enum.random(ctors)
      id = :rand.uniform(i + once_n + 1) - 1
      # A step id, or an id no row has: the Go method for a step refuses the rest.
      step_id = Enum.random(Enum.to_list(0..(once_n - 1)//1) ++ [999])

      weighted =
        List.duplicate({:arrive, key, ctor, :rand.uniform(8) - 1}, 5) ++
          List.duplicate({:resolve, id}, 4) ++
          List.duplicate({:resolve_once, step_id}, 2) ++
          [{:withdraw, id}, {:waiting, id}, {:rerun, id}, {:skip, key, :rand.uniform(6)}] ++
          List.duplicate({:revert, id}, 2) ++
          [{:drop, key}, {:below, :rand.uniform(3)}] ++
          if(held,
            do: [{:close}, {:wait_once, step_id}, {:drop, key}],
            else: []
          )

      Enum.random(weighted)
    end)
  end

  @doc "A fixed trace that walks the unheld step: hold, release, and revert."
  def unheld_script do
    [
      {:arrive, "k", "worker", 0},
      {:waiting, 1},
      {:waiting, 0},
      {:arrive, "k", "front", 1},
      {:resolve, 2},
      {:waiting, 1},
      {:revert, 0},
      {:resolve, 0},
      {:waiting, 0},
      {:resolve, 0},
      {:resolve_once, 0},
      {:revert, 0},
      {:resolve, 1},
      {:revert, 0},
      {:revert, 1},
      {:revert, 0},
      {:arrive, "j", "worker", 0},
      {:revert, 0},
      {:resolve_once, 7}
    ]
  end

  @doc "A fixed trace for the unheld step marked never reverted."
  def one_way_script do
    [
      {:revert, 0},
      {:resolve_once, 0},
      {:revert, 0},
      {:arrive, "k", "front", 0},
      {:resolve, 1},
      {:arrive, "k", "worker", 1},
      {:resolve, 2},
      {:revert, 2},
      {:revert, 0}
    ]
  end

  @doc "A fixed trace for one held step: members, close, drop, and resolve."
  def held_script do
    [
      {:wait_once, 0},
      {:waiting, 0},
      {:arrive, "a", "drained", 0},
      {:arrive, "b", "drained", 0},
      {:arrive, "b", "cleanup", 1},
      {:wait_once, 0},
      {:waiting, 0},
      {:waiting, 3},
      {:resolve, 1},
      {:wait_once, 0},
      {:close},
      {:wait_once, 0},
      {:arrive, "c", "drained", 0},
      {:arrive, "a", "drained", 1},
      {:resolve, 2},
      {:wait_once, 0},
      {:drop, "b"},
      {:withdraw, 3},
      {:drop, "b"},
      {:waiting, 0},
      {:resolve_once, 0},
      {:close},
      {:arrive, "d", "cleanup", 0},
      {:drop, "a"},
      {:revert, 0},
      {:resolve_once, 0}
    ]
  end

  @doc "A fixed trace where dropping the last pending key opens the step."
  def drop_opens_script do
    [
      {:arrive, "a", "drained", 0},
      {:resolve, 1},
      {:arrive, "b", "cleanup", 0},
      {:close},
      {:wait_once, 0},
      {:drop, "b"},
      {:withdraw, 2},
      {:drop, "b"},
      {:wait_once, 0},
      {:arrive, "b", "drained", 1},
      {:drop, "a"},
      {:resolve_once, 0}
    ]
  end

  @doc "A fixed trace for the mixed rollout, the shape the book names."
  def mixed_script do
    [
      {:arrive, "a", "worker", 0},
      {:waiting, 2},
      {:arrive, "a", "front", 1},
      {:resolve, 3},
      {:waiting, 2},
      {:close},
      {:wait_once, 1},
      {:resolve_once, 0},
      {:wait_once, 1},
      {:waiting, 1},
      {:resolve, 2},
      {:wait_once, 1},
      {:revert, 0},
      {:revert, 2},
      {:arrive, "b", "front", 0},
      {:close},
      {:resolve_once, 1},
      {:revert, 0},
      {:drop, "a"},
      {:waiting, 1}
    ]
  end
end
