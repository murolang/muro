defmodule Muro.FamilyViewTest do
  use ExUnit.Case, async: true

  alias Muro.{Family, Parser}
  alias Muro.Family.Step

  @release "examples/keyed-release.muro"

  @dag %{
    front: :never,
    schema: :never,
    worker: {:named, %{while: [], until: [:front, :schema]}},
    cleanup: {:named, %{while: [], until: [:worker]}}
  }

  @kinds [:front, :schema, :worker, :cleanup]

  @book """
  data Step : Type where
    front : Step
    schema : Step
    worker : Step
    cleanup : Step

  family rollout : slot per key of Step may revert may redeliver
    front never held
    schema held while earlier unresolved
    worker held while any unresolved
    cleanup held until front resolved, held while schema unresolved

  contract rollout : in order
  contract other : dense

  temporal front : rollout :=
    forall (k : key). always true

  temporal front-before-worker : rollout :=
    forall (k : key). always true

  temporal elsewhere : slot :=
    forall (k : key). always true
  """

  test "the hold graph is the rules, with marks, edge kinds, and source lines" do
    book = parse!(@book)

    lines = [
      "temporal front-before-worker: holds in 2 reachable states, 3 transitions",
      "front-before-worker: depends on contract in order",
      "temporal elsewhere: holds in 1 reachable state, 1 transition"
    ]

    assert {:ok, view} = Family.view(book, "rollout", lines)
    assert view.line == "family rollout: slot per key of Step may redeliver may revert"
    assert view.redeliver
    assert view.revert
    assert view.key == "Step"
    assert Enum.map(view.nodes, & &1.ctor) == ~w(front schema worker cleanup)
    assert Enum.map(view.nodes, & &1.mark) == [:never, :earlier, :any, "named"]

    assert Enum.map(view.edges, &{&1.from, &1.kind, &1.to}) == [
             {"front", :until, "cleanup"},
             {"schema", :while, "cleanup"}
           ]

    for node <- view.nodes do
      assert source_at(@book, node.loc) =~ node.ctor
    end

    until = Enum.find(view.edges, &(&1.kind == :until))
    while = Enum.find(view.edges, &(&1.kind == :while))
    assert source_at(@book, until.loc) =~ "front"
    assert source_at(@book, while.loc) =~ "schema"
    assert until.loc != while.loc

    assert [%{spell: "in order", skip: false}] = view.contracts

    by_name = Map.new(view.temporals, &{&1.name, &1})
    assert by_name["front"].line == nil
    assert by_name["front"].relies == nil

    assert by_name["front-before-worker"].line ==
             "temporal front-before-worker: holds in 2 reachable states, 3 transitions"

    assert by_name["front-before-worker"].relies ==
             "front-before-worker: depends on contract in order"

    refute Map.has_key?(by_name, "elsewhere")
  end

  test "keyed-release is four nodes, and worker waits on front and schema" do
    src = File.read!(@release)
    book = parse!(src)
    assert {:ok, view} = Family.view(book, "rollout", [])
    assert view.line == "family rollout: slot per key of Step"
    refute view.redeliver
    refute view.revert

    assert Enum.map(view.nodes, &{&1.ctor, &1.mark}) == [
             {"front", :never},
             {"schema", :never},
             {"worker", "named"},
             {"cleanup", "named"}
           ]

    assert Enum.map(view.edges, &{&1.from, &1.kind, &1.to}) == [
             {"front", :until, "worker"},
             {"schema", :until, "worker"},
             {"worker", :until, "cleanup"}
           ]

    worker = Enum.find(view.nodes, &(&1.ctor == "worker"))
    front = Enum.find(view.edges, &(&1.from == "front"))
    assert source_at(src, worker.loc) =~ "worker held"
    assert source_at(src, front.loc) =~ "front"

    family = Enum.find(book, &(&1.kind == :family))
    assert Family.step_rules(family) == @dag
  end

  test "a missing family, a choreography family, and a missing kind are named" do
    book = parse!(@book)
    assert Family.view(book, "nope") == {:error, :unknown}
    assert Family.trace_picture(book, "nope", []) == {:error, :unknown}

    choreo = parse!("family rollout : plan per key\n")
    assert Family.view(choreo, "rollout") == {:error, :choreography}
    assert Family.trace_picture(choreo, "rollout", []) == {:error, :choreography}

    missing = parse!("family rollout : slot per key of Missing\n  front never held\n")
    assert Family.view(missing, "rollout") == {:error, :kind}
  end

  test "may revert is a step rule, and may redeliver is not" do
    family = Enum.find(parse!(@book), &(&1.kind == :family))
    rules = Family.step_rules(family)
    assert rules[{:mark, :revert}] == true
    refute Map.has_key?(rules, {:mark, :redeliver})
    assert rules.schema == :earlier
    assert rules.worker == :any
    assert rules.cleanup == {:named, %{while: [:schema], until: [:front]}}
  end

  test "a recorded run classifies absent, held, open, resolved, and withdrawn" do
    trace = [
      {:arrive, "site", :front, 0},
      {:arrive, "site", :schema, 1},
      {:arrive, "site", :worker, 2},
      {:resolved, 0},
      {:arrive, "gone", :worker, 0},
      {:withdraw, 3},
      {:skip, "idle", 0},
      {:arrive, "old", :front, 0},
      {:resolved, 4},
      {:drop, "old"}
    ]

    assert {:ok, rows} = Step.picture(@dag, @kinds, trace)
    assert Enum.map(rows, & &1.key) == ["site", "gone", "idle", "old"]
    by_key = Map.new(rows, &{&1.key, &1})

    site = Map.new(by_key["site"].kinds, &{&1.name, &1})
    assert site[:front].status == :resolved
    assert site[:front].waiting == nil
    assert site[:schema].status == :open
    assert site[:worker].status == :held
    assert site[:worker].waiting == [%{id: 2, kinds: [:schema], ids: [1]}]
    assert site[:cleanup].status == :absent

    gone = Map.new(by_key["gone"].kinds, &{&1.name, &1})
    assert gone[:worker].status == :withdrawn
    assert gone[:front].status == :absent

    assert Enum.all?(by_key["idle"].kinds, &(&1.status == :absent))
    assert Enum.all?(by_key["old"].kinds, &(&1.status == :absent))
  end

  test "a held row wins over an open sibling, and a kind fact wins over a withdrawal" do
    rules = %{signal: :earlier, front: :never, worker: {:named, %{while: [], until: [:front]}}}

    assert {:ok, [row]} =
             Step.picture(rules, [:signal], [
               {:arrive, "k", :signal, 0},
               {:arrive, "k", :signal, 1}
             ])

    assert hd(row.kinds).status == :held

    rules = %{
      front: :never,
      worker: {:named, %{while: [:front], until: []}},
      cleanup: {:named, %{while: [], until: [:worker]}}
    }

    assert {:ok, [row]} =
             Step.picture(rules, [:front, :worker, :cleanup], [
               {:arrive, "k", :worker, 0},
               {:resolved, 0},
               {:arrive, "k", :front, 1},
               {:arrive, "k", :worker, 2},
               {:withdraw, 2}
             ])

    by_name = Map.new(row.kinds, &{&1.name, &1.status})
    assert by_name[:worker] == :resolved
    assert by_name[:front] == :open
    assert by_name[:cleanup] == :absent
  end

  test "resolving a held id stops at that step and keeps the rows from before it" do
    trace = [{:arrive, "site", :worker, 0}, {:resolved, 0}]

    assert {:error, %{step: 1, reason: {:held, 0}, rows: [row]}} =
             Step.picture(@dag, @kinds, trace)

    worker = Enum.find(row.kinds, &(&1.name == :worker))
    assert worker.status == :held
    assert worker.waiting == [%{id: 0, kinds: [:front, :schema], ids: []}]
  end

  test "a session step is refused before the dispatcher would be called" do
    assert {:error, %{step: 0, reason: {:step, {:party, 0, :go}}, rows: []}} =
             Step.picture(@dag, @kinds, [{:party, 0, :go}])
  end

  test "a negative index is a step refusal" do
    assert {:error, %{step: 0, reason: {:index, -1}}} =
             Step.picture(@dag, @kinds, [{:arrive, "site", :front, -1}])
  end

  test "trace_picture spells constructor names and the same refusal" do
    book = parse!(File.read!(@release))

    events = [
      {:arrive, "site", "front", 0},
      {:arrive, "site", "schema", 1},
      {:arrive, "site", "worker", 2},
      {:resolved, 0}
    ]

    assert {:ok, [row]} = Family.trace_picture(book, "rollout", events)
    site = Map.new(row.kinds, &{&1.name, &1.status})

    assert site == %{
             "front" => :resolved,
             "schema" => :open,
             "worker" => :held,
             "cleanup" => :absent
           }

    worker = Enum.find(row.kinds, &(&1.name == "worker"))
    assert worker.waiting == [%{id: 2, kinds: ["schema"], ids: [1]}]

    assert {:error, %{step: 1, reason: {:held, 0}, rows: [refused]}} =
             Family.trace_picture(book, "rollout", [
               {:arrive, "site", "worker", 0},
               {:resolved, 0}
             ])

    assert Enum.find(refused.kinds, &(&1.name == "worker")).status == :held

    assert {:error, %{step: 0, reason: {:kind, "nope"}}} =
             Family.trace_picture(book, "rollout", [{:arrive, "site", "nope", 0}])
  end

  test "trace_run matches the per-key rows, and picture refuses close_keys" do
    book = parse!(File.read!(@release))

    events = [
      {:arrive, "site", "front", 0},
      {:arrive, "site", "schema", 1},
      {:arrive, "site", "worker", 2},
      {:resolved, 0}
    ]

    assert {:ok, rows} = Family.trace_picture(book, "rollout", events)
    assert {:ok, %{rows: ^rows, once: [], live: live}} = Family.trace_run(book, "rollout", events)
    assert Enum.any?(live, &(&1.kind == "worker" and &1.phase == :held))

    assert {:error, %{step: 0, reason: {:step, {:close_keys}}, rows: []}} =
             Family.trace_picture(book, "rollout", [{:close_keys}])

    assert {:error, %{reason: {:step, {:close_keys}}}} =
             Step.picture(@dag, @kinds, [{:close_keys}])
  end

  test "may revert keeps a resolved row, and withdraw is still withdrawn" do
    rules = Map.put(@dag, {:mark, :revert}, true)

    assert {:ok, [row]} =
             Step.picture(rules, @kinds, [
               {:arrive, "site", :front, 0},
               {:resolved, 0},
               {:arrive, "site", :worker, 1},
               {:withdraw, 1}
             ])

    by_name = Map.new(row.kinds, &{&1.name, &1.status})
    assert by_name[:front] == :resolved
    assert by_name[:worker] == :withdrawn
  end

  defp parse!(src) do
    assert {:ok, book} = Parser.parse(src)
    book
  end

  defp source_at(src, {line, col}) do
    src
    |> String.split("\n")
    |> Enum.at(line - 1)
    |> String.slice((col - 1)..-1//1)
  end
end
