defmodule Muro.FamilyUnheldOnceTest do
  use ExUnit.Case, async: false

  alias Muro.{Check, Parser}
  alias Muro.Emit.FamilyOutline
  alias Muro.Family.Graph
  alias Muro.Family.Step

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

  @rollout """
  data Step : Type where
    front : Step
    worker : Step

  #{@meet}
  family rollout : deploy per key of Step may revert
    front never held
    released once doc "the library change is merged and published"
    worker held until front resolved, released resolved
    publish once doc "the release without the old call", held until worker resolved for every key

  temporal worker-after-release : rollout :=
    forall (k : key). always ((opened k worker) implies (resolved released))
  """

  @rules %{
    :front => :never,
    :worker => {:named, %{while: [], until: [:front, :released]}},
    :released => {:once, %{until: nil}},
    {:mark, :revert} => true
  }

  @once [%{name: :released, until: nil}]

  setup_all do
    dir = Path.join(System.tmp_dir!(), "muro-unheld-once-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)

    path = Path.join(dir, "release.muro")

    File.write!(path, """
    data Step : Type where
      front : Step
      worker : Step

    #{@meet}
    family rollout : deploy per key of Step may revert
      front never held
      released once
      worker held until front resolved, released resolved
    """)

    parent = Module.concat(["UnheldOnce#{System.unique_integer([:positive])}"])
    assert {:ok, src} = Muro.emit_file(path, parent)
    refute src =~ "def close_keys(state)"
    assert src =~ "0 => {:released, nil, :open}"
    assert src =~ "once_met?(st"

    {mods, diags} = Code.with_diagnostics(fn -> Code.compile_string(src) end)
    assert unexpected_warnings(diags) == []
    disp = Module.concat(parent, Rollout)
    assert disp in Enum.map(mods, &elem(&1, 0))
    %{disp: disp, dir: dir}
  end

  test "the book checks and the worker waits for released" do
    path = write_tmp("rollout.muro", @rollout)
    assert Muro.check_file(path) == :ok

    assert [
             "family rollout: deploy per key of Step may revert",
             "released: once, open from the start",
             "publish: once, held until worker resolved for every key",
             "publish: an empty closed set opens it",
             "publish: for every key holds by the hold rule (Muro.Family.Unified.once-every-obligation)",
             "temporal worker-after-release: holds by the hold rule (Muro.Family.Unified.until-once-open)"
           ] = Check.temporal_lines()
  end

  test "the guard is what keeps the formula: a free revert of released breaks it" do
    assert {:ok, book} = Parser.parse(@rollout)
    family = Enum.find(book, &match?(%{kind: :family}, &1))
    [%{formula: formula}] = for %{kind: :temporal} = t <- book, do: t

    assert {:ok, mirror} = Graph.prepare(book, family)
    assert {:ok, _states, _transitions} = Graph.decide(mirror, formula)

    assert {:ok, free} = Graph.prepare(book, family, revert: :free)
    assert {:error, msg} = Graph.decide(free, formula)
    assert msg =~ "released reverts"
  end

  test "released adds one slot to the search, not one per key" do
    assert {:ok, book} = Parser.parse(@rollout)
    family = Enum.find(book, &match?(%{kind: :family}, &1))
    assert {:ok, %{g: g, states: states}} = Graph.prepare(book, family)

    assert [%{name: "released", until: nil}, %{name: "publish", until: "worker"}] =
             Enum.map(g.once, &Map.take(&1, [:name, :until]))

    refute Enum.any?(g.instances, &(&1.kind == "released"))
    n = length(g.instances)
    released = Enum.find(g.once, &(&1.name == "released"))
    publish = Enum.find(g.once, &(&1.name == "publish"))
    assert released.slot == n + 2
    assert publish.slot == n + 3
    assert elem(g.start, n) == false
    assert elem(g.start, n + 1) == 0
    assert elem(g.start, released.slot) == :open
    assert elem(g.start, publish.slot) == :held
    assert Graph.obligation_ok?(%{g: g, states: states})
  end

  test "a family whose only once step has no hold has no key-set steps" do
    src = """
    data Step : Type where
      worker : Step

    #{@meet}
    family rollout : deploy per key of Step
      released once
      worker held until released resolved
    """

    assert {:ok, book} = Parser.parse(src)
    family = Enum.find(book, &match?(%{kind: :family}, &1))
    assert {:ok, search} = Graph.prepare(book, family)
    edges = Graph.edge_table(search)

    tags =
      edges
      |> Map.values()
      |> List.flatten()
      |> Enum.map(&elem(&1, 0))

    refute {:close_keys} in tags
    refute Enum.any?(tags, &match?({:drop_key, _}, &1))
    assert {:resolve_once, "released"} in tags
    refute Enum.any?(tags, &match?({:revert_once, _}, &1))

    path = write_tmp("only.muro", src)
    assert Muro.check_file(path) == :ok
    assert "released: once, open from the start" in Check.temporal_lines()
  end

  test "an unheld-only family has no closed or members slots" do
    src = """
    data Step : Type where
      worker : Step

    #{@meet}
    family rollout : deploy per key of Step
      released once
      worker held until released resolved
    """

    assert {:ok, book} = Parser.parse(src)
    family = Enum.find(book, &match?(%{kind: :family}, &1))
    assert {:ok, %{g: g, states: states}} = Graph.prepare(book, family)

    n = length(g.instances)
    released = Enum.find(g.once, &(&1.name == "released"))
    assert released.until == nil
    assert released.slot == n
    assert tuple_size(g.start) == n + 1
    assert elem(g.start, n) == :open
    refute false in Tuple.to_list(g.start)
    assert Enum.all?(states, &(tuple_size(&1) == n + 1))
  end

  test "member k on an unheld-only family is the no-once reading" do
    src = """
    data Step : Type where
      worker : Step

    #{@meet}
    family rollout : deploy per key of Step may revert
      released once
      worker held until released resolved
    """

    assert {:ok, book} = Parser.parse(src)
    family = Enum.find(book, &match?(%{kind: :family}, &1))
    assert {:ok, %{g: g, states: states}} = Graph.prepare(book, family)

    # Withdrawn, resolved, and reverted rows are still not absent, so
    # `member k` stays true after those steps, just as it does on a
    # family with no once step. The sticky-true bug was a key-set bit
    # that survived after every instance of k went back to absent —
    # which this graph never does — or, more plainly, a bit that was
    # not the phase reading. Every reachable state uses that reading.
    for state <- states, key <- g.keys do
      present =
        Enum.any?(g.instances, fn inst ->
          inst.key == key and Graph.phase(state, inst.id) != :absent
        end)

      assert Graph.holds?(g, {:member, key}, state) == present
    end

    start = g.start
    assert Enum.all?(g.keys, &(not Graph.holds?(g, {:member, &1}, start)))

    arrived =
      Enum.find(states, fn state ->
        Enum.any?(g.instances, &(Graph.phase(state, &1.id) != :absent))
      end)

    assert arrived
    key = Enum.find(g.instances, &(Graph.phase(arrived, &1.id) != :absent)).key
    assert Graph.holds?(g, {:member, key}, arrived)
  end

  test "the JSON outline and the Mermaid diagram" do
    assert {:ok, book} = Parser.parse(@rollout)
    assert {:ok, json} = FamilyOutline.json(book)
    [family] = Jason.decode!(json)["families"]
    rule = Enum.find(family["rules"], &(&1["constructor"] == "released"))

    assert rule == %{
             "constructor" => "released",
             "hold" => "once",
             "while" => [],
             "until" => [],
             "node" => "once",
             "doc" => "the library change is merged and published"
           }

    assert {:ok, text} = FamilyOutline.mermaid(book)
    assert text =~ ~s|released(["released<br/>the library change is merged and published"])|
    assert text =~ "released -- until --> worker"
    refute text =~ ~r/-- until --> released/

    assert {:ok, view} = Muro.Family.view(book, "rollout")
    assert %{node: "once", mark: :once} = Enum.find(view.nodes, &(&1.ctor == "released"))
    assert {"released", :until, "worker"} in Enum.map(view.edges, &{&1.from, &1.kind, &1.to})
    refute Enum.any?(view.edges, &(&1.to == "released"))
  end

  test "trace_run: released is open from the start and the worker waits for it" do
    assert {:ok, book} = Parser.parse(@rollout)

    assert {:ok, start} = Muro.Family.trace_run(book, "rollout", [])

    assert [
             %{kind: "released", phase: :open},
             %{kind: "publish", phase: :held}
           ] = start.once

    events = [
      {:arrive, "a", "front", 0},
      {:arrive, "a", "worker", 1},
      {:resolved, 2}
    ]

    assert {:ok, run} = Muro.Family.trace_run(book, "rollout", events)
    worker = Enum.find(run.live, &(&1.kind == "worker"))
    assert worker.phase == :held
    assert worker.waiting_on == %{kinds: ["released"], ids: []}

    assert {:ok, run} = Muro.Family.trace_run(book, "rollout", events ++ [{:resolved, 0}])
    assert %{phase: :resolved} = Enum.find(run.once, &(&1.kind == "released"))
    assert %{phase: :open} = Enum.find(run.live, &(&1.kind == "worker"))
  end

  test "the dispatcher agrees with Step: hold, waiting_on, resolve, and revert", %{disp: disp} do
    refute function_exported?(disp, :close_keys, 1)
    assert Step.close_keys(Step.boot(@once), @rules) == {:error, {:unmarked, :once}}

    {st, dst} = boot(disp)
    assert phases(st, dst) == %{0 => :open}
    assert waiting(disp, st, dst, 0) == {:error, {:opened, 0}}
    revert_error(disp, st, dst, 0, {:opened, 0})

    {st, dst} = arrive(disp, st, dst, "a", :front, 0, :open, 1)
    {st, dst} = arrive(disp, st, dst, "a", :worker, 1, :held, 2)
    assert waiting(disp, st, dst, 2) == {:ok, %{kinds: [:front, :released], ids: [1]}}
    {st, dst} = resolve(disp, st, dst, 1, [])
    assert waiting(disp, st, dst, 2) == {:ok, %{kinds: [:released], ids: []}}

    {st, dst} = resolve(disp, st, dst, 0, [{2, "a", :worker}])
    assert phases(st, dst) == %{0 => :resolved}
    assert waiting(disp, st, dst, 0) == {:error, {:resolved, 0}}

    revert_error(disp, st, dst, 0, {:held_by, [2]})
    {st, dst} = resolve(disp, st, dst, 2, [])
    revert_error(disp, st, dst, 0, {:held_by, [2]})

    {st, dst} = drop_ok(disp, st, dst)
    {st, dst} = revert_ok(disp, st, dst, 0)
    assert phases(st, dst) == %{0 => :open}

    {st, dst} = arrive(disp, st, dst, "b", :front, 0, :open, 3)
    {st, dst} = resolve(disp, st, dst, 3, [])
    {st, dst} = arrive(disp, st, dst, "b", :worker, 1, :held, 4)
    assert waiting(disp, st, dst, 4) == {:ok, %{kinds: [:released], ids: []}}
    {st, dst} = resolve(disp, st, dst, 0, [{4, "b", :worker}])
    {_st, _dst} = arrive(disp, st, dst, "c", :front, 0, :open, 5)
  end

  test "a worker that arrives after released resolved opens on its own until" do
    st = Step.boot(@once)
    assert {:ok, [], st} = Step.resolve(st, 0, @rules)
    assert {:ok, :open, 1, st} = Step.arrive(st, "a", :front, 0, @rules)
    assert {:ok, [], st} = Step.resolve(st, 1, @rules)
    assert {:ok, :open, 2, _st} = Step.arrive(st, "a", :worker, 1, @rules)
  end

  test "never reverted on a once step with no hold" do
    rules = Map.put(@rules, {:mark, :one_way}, MapSet.new([:released]))
    st = Step.boot(@once)
    assert {:ok, [], st} = Step.resolve(st, 0, rules)
    assert Step.revert(st, 0, rules) == {:error, {:one_way, 0}}

    src = """
    data Step : Type where
      worker : Step

    #{@meet}
    family rollout : deploy per key of Step may revert
      released once doc "published", never reverted
      worker held until released resolved
    """

    assert {:ok, book} = Parser.parse(src)
    family = Enum.find(book, &match?(%{kind: :family}, &1))
    assert %{one_way: true, doc: "published"} = Enum.find(family.rules, &(&1.ctor == "released"))
    assert {:ok, search} = Graph.prepare(book, family)
    edges = Graph.edge_table(search)
    tags = edges |> Map.values() |> List.flatten() |> Enum.map(&elem(&1, 0))
    refute Enum.any?(tags, &match?({:revert_once, _}, &1))

    path = write_tmp("one-way.muro", src)
    parent = Module.concat(["UnheldOneWay#{System.unique_integer([:positive])}"])
    assert {:ok, code} = Muro.emit_file(path, parent)
    {_mods, diags} = Code.with_diagnostics(fn -> Code.compile_string(code) end)
    assert unexpected_warnings(diags) == []
    disp = Module.concat(parent, Rollout)
    dst = disp.new()
    assert {:ok, [], dst} = disp.resolved(dst, 0)
    assert disp.revert(dst, 0) == {:error, {:one_way, 0}}
  end

  test "a dispatcher with no may revert and no until still compiles" do
    path =
      write_tmp("plain.muro", """
      data Step : Type where
        worker : Step

      #{@meet}
      family rollout : deploy per key of Step
        worker never held
        released once
      """)

    parent = Module.concat(["UnheldPlain#{System.unique_integer([:positive])}"])
    assert {:ok, code} = Muro.emit_file(path, parent)
    refute code =~ "def close_keys(state)"
    {_mods, diags} = Code.with_diagnostics(fn -> Code.compile_string(code) end)
    assert unexpected_warnings(diags) == []
    disp = Module.concat(parent, Rollout)
    dst = disp.new()
    assert {:open, 1, dst} = disp.arrive(dst, "a", :worker, 0)
    assert {:ok, [], dst} = disp.resolved(dst, 1)
    assert {:ok, _dst} = disp.drop_key(dst, "a")
    assert {:ok, [], dst} = disp.resolved(dst, 0)
    assert [%{id: 0, key: :once, kind: :released, phase: :resolved}] = disp.snapshot(dst)
  end

  test "the parser and the checker refuse what the step cannot be" do
    cases = [
      {"""
       family rollout : deploy per key of Step
         worker never held
         released once, never reverted
       """, "never reverted needs may revert"},
      {"""
       family rollout : deploy per key of Step
         worker held while released unresolved
         released once
       """, "released is a once step; while names a constructor"},
      {"""
       family rollout : deploy per key of Step
         worker never held
         released once
         publish once, held until released resolved for every key
       """, "released is a once step"},
      {"""
       family rollout : deploy per key of Step
         worker never held
         released once
         released once
       """, "duplicate rule for released"},
      {"""
       family rollout : deploy per key of Step
         worker never held
         worker once
       """, "worker is a constructor of Step"},
      {"""
       family rollout : deploy per key of Step
         worker held until nope resolved
         released once
       """, "nope is not a constructor of Step"}
    ]

    for {family, msg} <- cases do
      src = "data Step : Type where\n  worker : Step\n\n#{@meet}\n#{family}"
      path = write_tmp("bad-#{System.unique_integer([:positive])}.muro", src)
      assert {:error, got} = Muro.check_file(path)
      assert got =~ msg
    end

    for {src, msg} <- [
          {"released once held until drained resolved for every key", "expected never held"},
          {"released once doc", "expected a string"},
          {"released once doc \"a\" doc \"b\"", "a once step has one doc"},
          {"publish once, held until drained resolved for every key, never reverted",
           "never reverted marks a constructor or a once step with no hold"},
          {"released once, never reverted, never reverted", "duplicate rule mark never reverted"}
        ] do
      assert {:error, got} =
               Parser.parse("family rollout : deploy per key of Step may revert\n  " <> src)

      assert got =~ msg
    end
  end

  defp write_tmp(name, src) do
    dir = Path.join(System.tmp_dir!(), "muro-unheld-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, name)
    File.write!(path, src)
    path
  end

  defp boot(disp) do
    st = Step.boot(@once)
    dst = disp.new()
    agree(disp, st, dst)
    {st, dst}
  end

  defp agree(disp, st, dst) do
    snap = Step.snapshot(st, @rules)
    assert snap == disp.snapshot(dst)
    assert st.closed == dst.closed
    assert Map.get(st, :kinds, %{}) == Map.get(dst, :kinds, %{})

    for row <- snap do
      assert Step.waiting_on(st, row.id, @rules) == disp.waiting_on(dst, row.id)
    end
  end

  defp phases(st, dst) do
    got =
      Map.new(st.once, fn {id, %{name: name, until: until, phase: phase}} ->
        {id, {name, until, phase}}
      end)

    assert got == dst.once
    Map.new(got, fn {id, {_name, _until, phase}} -> {id, phase} end)
  end

  defp waiting(disp, st, dst, id) do
    answer = Step.waiting_on(st, id, @rules)
    assert answer == disp.waiting_on(dst, id)
    answer
  end

  defp arrive(disp, st, dst, key, kind, index, phase, id) do
    assert {:ok, ^phase, ^id, st} = Step.arrive(st, key, kind, index, @rules)
    assert {^phase, ^id, dst} = disp.arrive(dst, key, kind, index)
    agree(disp, st, dst)
    {st, dst}
  end

  defp resolve(disp, st, dst, id, released) do
    assert {:ok, ^released, st} = Step.resolve(st, id, @rules)
    assert {:ok, ^released, dst} = disp.resolved(dst, id)
    agree(disp, st, dst)
    {st, dst}
  end

  defp drop_ok(disp, st, dst) do
    assert {:ok, st} = Step.drop_key(st, "a")
    assert {:ok, dst} = disp.drop_key(dst, "a")
    agree(disp, st, dst)
    {st, dst}
  end

  defp revert_ok(disp, st, dst, id) do
    assert {:ok, st} = Step.revert(st, id, @rules)
    assert {:ok, dst} = disp.revert(dst, id)
    agree(disp, st, dst)
    {st, dst}
  end

  defp revert_error(disp, st, dst, id, reason) do
    assert {:error, ^reason} = Step.revert(st, id, @rules)
    assert {:error, ^reason} = disp.revert(dst, id)
    agree(disp, st, dst)
  end

  defp unexpected_warnings(diags) do
    Enum.filter(diags, &(match?(%{severity: :warning}, &1) or match?({:warning, _}, &1)))
  end
end
