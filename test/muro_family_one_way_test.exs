defmodule Muro.FamilyOneWayTest do
  use ExUnit.Case, async: false

  alias Muro.{Check, Parser}
  alias Muro.Emit.FamilyOutline
  alias Muro.Family.{Graph, Step}

  @moduletag timeout: 180_000

  @example "examples/keyed-rollback.muro"
  @unmarked "test/fixtures/keyed-rollback-unmarked.muro"
  @publish "test/fixtures/fsm-unmarked/keyed-publish.fsm.ex.golden"

  @meet """
  data Report : Type where
    ok : Report
  session task-work := send Report end
  session server-wait := recv Report end
  conform task : task-work := put ok done
  conform server : server-wait :=
    get (r : Report) done
  meet slot : server with task buffer 1
  """

  @stay """
  temporal worker-stays : rollout :=
    forall (k : key). always ((some_resolved k worker) implies (always (some_resolved k worker)))
  """

  test "worker stays resolved, and the same formula fails when the kind can revert" do
    assert Muro.check_file(@example) == :ok

    assert Check.temporal_lines() == [
             "family rollout: slot per key of Step may revert",
             "temporal front-before-worker: holds in 247 reachable states, 543 transitions",
             "front-before-worker: depends on script instance count (resolved front has 1 instance on key a and 1 instance on key b)",
             "temporal some-front-before-worker: holds by the hold rule (Muro.Family.Unified.until-resolved)",
             "temporal worker-stays: holds in 247 reachable states, 543 transitions"
           ]

    {:ok, book} = Parser.parse(File.read!(@example))
    family = Enum.find(book, &(&1.kind == :family))
    assert {:ok, mirror} = Graph.prepare(book, family)
    assert length(mirror.states) == 247
    assert mirror.transitions == 543
    refute worker_revert?(mirror)

    assert {:ok, free} = Graph.prepare(book, family, revert: :free)
    assert length(free.states) == 499
    assert free.transitions == 1313
    refute worker_revert?(free)
    assert front_revert?(free)

    unmarked = File.read!(@unmarked) <> @stay
    assert {:error, msg} = check(unmarked)
    assert msg =~ "worker-stays:"
    assert msg =~ "a worker 1 reverts"
    assert msg =~ "always ((some_resolved a worker) implies (always (some_resolved a worker)))"
  end

  test "front-before-worker fails on a two-front script and is reported as depending on script instance count" do
    {:ok, book} = Parser.parse(File.read!(@example))
    family = Enum.find(book, &(&1.kind == :family))

    front_formula =
      Enum.find(book, &(&1.kind == :temporal and &1.name == "front-before-worker")).formula

    some_formula =
      Enum.find(book, &(&1.kind == :temporal and &1.name == "some-front-before-worker")).formula

    four = [
      %{id: 0, key: "a", kind: "front", index: 0},
      %{id: 1, key: "a", kind: "worker", index: 1},
      %{id: 2, key: "a", kind: "front", index: 2},
      %{id: 3, key: "b", kind: "front", index: 0}
    ]

    assert {:ok, wide} = Graph.prepare(book, family, instances: four)
    assert {:error, msg} = Graph.decide(wide, front_formula)
    assert msg =~ "a front 2 opens"
    assert msg =~ "a worker 1: resolved"
    assert msg =~ "a front 2: running"
    assert {:ok, _, _} = Graph.decide(wide, some_formula)

    # `opened k worker implies resolved k front` under `until` only (no `while`)
    # also misses a second `front` on the default script and reports the caveat.
    until_only =
      book("may revert", "worker held until front resolved") <>
        """
        temporal open-needs-all-fronts : rollout :=
          forall (k : key). always ((opened k worker) implies (resolved k front))
        """

    assert check(until_only) == :ok

    assert "open-needs-all-fronts: depends on script instance count (resolved front has 1 instance on key a and 1 instance on key b)" in Check.temporal_lines()

    {:ok, ubook} = Parser.parse(until_only)
    ufam = Enum.find(ubook, &(&1.kind == :family))
    uform = Enum.find(ubook, &(&1.kind == :temporal)).formula
    assert {:ok, uwide} = Graph.prepare(ubook, ufam, instances: four)
    assert {:error, _} = Graph.decide(uwide, uform)

    # With `while front unresolved` (and no revert of worker), `opened k worker
    # implies resolved k front` holds even on the four-instance script and
    # carries no instance-count caveat.
    while_guarded =
      book("may revert", "worker held while front unresolved, never reverted") <>
        """
        temporal open-sees-all-fronts : rollout :=
          forall (k : key). always ((opened k worker) implies (resolved k front))
        """

    assert check(while_guarded) == :ok

    refute Enum.any?(Check.temporal_lines(), &(&1 =~ "depends on script instance count"))

    {:ok, wbook} = Parser.parse(while_guarded)
    wfam = Enum.find(wbook, &(&1.kind == :family))
    wform = Enum.find(wbook, &(&1.kind == :temporal)).formula
    assert {:ok, wwide} = Graph.prepare(wbook, wfam, instances: four)
    assert {:ok, _, _} = Graph.decide(wwide, wform)
  end

  test "opened signal implies resolved init under held while earlier unresolved reports the instance-count caveat" do
    earlier =
      kinds(~w(init signal)) <>
        @meet <>
        """
        family rollout : slot per key of Step
          init never held
          signal held while earlier unresolved

        temporal init-before-signal : rollout :=
          forall (k : key). always ((opened k signal) implies (resolved k init))
        """

    assert check(earlier) == :ok

    assert Enum.any?(
             Check.temporal_lines(),
             &(&1 =~ "init-before-signal: depends on script instance count (resolved init")
           )

    {:ok, ebook} = Parser.parse(earlier)
    efam = Enum.find(ebook, &(&1.kind == :family))
    eform = Enum.find(ebook, &(&1.kind == :temporal)).formula

    three = [
      %{id: 0, key: "a", kind: "init", index: 0},
      %{id: 1, key: "a", kind: "signal", index: 1},
      %{id: 2, key: "a", kind: "init", index: 2}
    ]

    assert {:ok, ewide} = Graph.prepare(ebook, efam, instances: three)
    assert {:error, _} = Graph.decide(ewide, eform)
  end

  test "revert of a one-way kind is refused before held_by, and front still reverts" do
    src = book("may revert", "worker held until front resolved, never reverted")
    {disp, rules} = compile!(src)
    assert rules[{:mark, :one_way}] == MapSet.new([:worker])

    st = Step.empty()
    dst = disp.new()
    {st, dst} = arrive(disp, st, dst, "a", :front, 0, :open, 0, rules)
    assert {:error, {:opened, 0}} = Step.revert(st, 0, rules)
    assert {:error, {:opened, 0}} = disp.revert(dst, 0)
    {st, dst} = resolve(disp, st, dst, 0, rules)
    {st, dst} = revert_ok(disp, st, dst, 0, rules)
    assert Enum.any?(Step.snapshot(st, rules), &(&1.id == 0 and &1.phase == :open))
    {st, dst} = resolve(disp, st, dst, 0, rules)

    {st, dst} = arrive(disp, st, dst, "a", :worker, 1, :open, 1, rules)
    assert {:error, {:opened, 1}} = Step.revert(st, 1, rules)
    assert {:error, {:opened, 1}} = disp.revert(dst, 1)
    {st, dst} = resolve(disp, st, dst, 1, rules)
    assert {:error, {:one_way, 1}} = Step.revert(st, 1, rules)
    assert {:error, {:one_way, 1}} = disp.revert(dst, 1)
    assert Enum.any?(Step.snapshot(st, rules), &(&1.id == 1 and &1.phase == :resolved))
    assert {:error, {:held_by, [1]}} = Step.revert(st, 0, rules)
    assert {:error, {:held_by, [1]}} = disp.revert(dst, 0)
  end

  test "one_way is reported while a later row would have held the kind" do
    src =
      kinds(~w(front worker cleanup)) <>
        @meet <>
        """
        family rollout : slot per key of Step may revert
          front never held
          worker held until front resolved, never reverted
          cleanup held until worker resolved
        """

    {disp, rules} = compile!(src)
    st = Step.empty()
    dst = disp.new()
    {st, dst} = arrive(disp, st, dst, "a", :front, 0, :open, 0, rules)
    {st, dst} = resolve(disp, st, dst, 0, rules)
    {st, dst} = arrive(disp, st, dst, "a", :worker, 1, :open, 1, rules)
    {st, dst} = resolve(disp, st, dst, 1, rules)
    {st, dst} = arrive(disp, st, dst, "a", :cleanup, 2, :open, 2, rules)
    assert {:error, {:one_way, 1}} = Step.revert(st, 1, rules)
    assert {:error, {:one_way, 1}} = disp.revert(dst, 1)

    plain = Map.delete(rules, {:mark, :one_way})
    assert {:error, {:held_by, [2]}} = Step.revert(st, 1, plain)
  end

  test "a one-way kind used by a for every key step is refused before the once lock" do
    src = """
    data Step : Type where
      drained : Step
      cleanup : Step
    #{@meet}
    family rollout : deploy per key of Step may revert
      drained never held, never reverted
      cleanup held until publish resolved
      publish once, held until drained resolved for every key
    """

    src = String.replace(src, "meet slot :", "meet deploy :")
    {disp, rules} = compile!(src)
    assert rules[{:mark, :one_way}] == MapSet.new([:drained])
    # step_rules drops an once rule. Step.close_keys reads it from this map.
    rules = Map.put(rules, :publish, {:once, %{until: :drained}})
    st = Step.boot([%{name: :publish, until: :drained}])
    dst = disp.new()
    {st, dst} = arrive(disp, st, dst, "a", :drained, 0, :open, 1, rules)
    {st, dst} = resolve(disp, st, dst, 1, rules)
    assert {:error, {:one_way, 1}} = Step.revert(st, 1, rules)
    assert {:error, {:one_way, 1}} = disp.revert(dst, 1)

    plain = Map.delete(rules, {:mark, :one_way})
    assert {:ok, _} = Step.revert(st, 1, plain)

    {st, dst} = close_open(disp, st, dst, rules)
    assert {:error, {:one_way, 1}} = Step.revert(st, 1, rules)
    assert {:error, {:one_way, 1}} = disp.revert(dst, 1)
    assert {:error, {:held_by, [0]}} = Step.revert(st, 1, plain)
  end

  test "never reverted on a family that is not may revert is refused" do
    src = book("", "worker held until front resolved, never reverted")
    assert {:error, msg} = check(src)
    assert msg =~ "rollout:"
    assert msg =~ "never reverted needs may revert: every kind is already one-way"
  end

  test "the trailer is a mark on a finished constructor rule" do
    assert parse_error(rule("worker never reverted")) =~ "never reverted follows a hold rule"

    assert parse_error(rule("worker held until front resolved, never reverted, never reverted")) =~
             "duplicate rule mark never reverted"

    assert parse_error(rule("worker held until front resolved, never reverted, front")) =~
             "never reverted ends the rule"

    assert parse_error(
             rule("publish once, held until drained resolved for every key, never reverted")
           ) =~ "never reverted marks a constructor"

    assert {:ok, book} =
             Parser.parse(
               rule("worker held while earlier unresolved, never reverted\n") <>
                 "def reverted : run Nat := 0\n"
             )

    rule = Enum.find(book, &(&1.kind == :family)).rules |> hd()
    assert rule.one_way == true
    assert Enum.any?(book, &(&1[:name] == "reverted" and &1[:mode] == :run))
  end

  test "an unmarked may revert dispatcher is the text it had before this mark" do
    assert {:ok, src} = Muro.emit_fsm("examples/keyed-publish.muro", :Golden)
    assert src == File.read!(@publish)
    refute src =~ "one_way"
    refute src =~ "never reverted"

    {:ok, marked} = emit(book("may revert", "worker held until front resolved, never reverted"))
    assert marked =~ "{:error, {:one_way, id}}"
    assert marked =~ "kind in [:worker]"
    assert marked =~ "never reverted"
  end

  test "the hold graph records one_way only on the marked constructor" do
    {:ok, marked} =
      Parser.parse(book("may revert", "worker held until front resolved, never reverted"))

    {:ok, plain} = Parser.parse(book("may revert", "worker held until front resolved"))

    assert {:ok, json} = FamilyOutline.json(marked)
    decoded = Jason.decode!(json)
    rules = hd(decoded["families"])["rules"]
    assert Enum.find(rules, &(&1["constructor"] == "worker"))["one_way"] == true
    refute Map.has_key?(Enum.find(rules, &(&1["constructor"] == "front")), "one_way")

    assert {:ok, plain_json} = FamilyOutline.json(plain)
    refute plain_json =~ "one_way"

    assert {:ok, mmd} = FamilyOutline.mermaid(marked)
    assert mmd =~ "classDef oneway stroke-dasharray: 4 3"
    assert mmd =~ "class worker oneway"
    refute mmd =~ "class front oneway"

    assert {:ok, plain_mmd} = FamilyOutline.mermaid(plain)
    refute plain_mmd =~ "oneway"
  end

  test "Go refuses a resolved one-way kind before the hold check" do
    dir = tmp!()
    path = Path.join(dir, "roll.muro")
    File.write!(path, book("may revert", "worker held until front resolved, never reverted"))
    assert {:ok, [file]} = Muro.emit_go(path, package: "roll")
    src = File.read!(file)
    assert src =~ "var rolloutErrOneWay = muroSentinel(ErrFamily, \"muro: one way\")"
    assert src =~ "row.phase == PhaseResolved && rolloutOneWay(row.kind)"
    revert = revert_fn(src)

    assert :binary.match(revert, "rolloutErrOneWay") |> elem(0) <
             :binary.match(revert, "muroFamRevert") |> elem(0)

    plain = Path.join(dir, "plain.muro")
    File.write!(plain, book("may revert", "worker held until front resolved"))
    assert {:ok, [plain_file]} = Muro.emit_go(plain, package: "plain")
    plain_src = File.read!(plain_file)
    refute plain_src =~ "one way"
    refute plain_src =~ "OneWay"
  end

  defp worker_revert?(search) do
    Enum.any?(Graph.edge_table(search), fn {_src, steps} ->
      Enum.any?(steps, &match?({{:revert, 1}, _}, &1))
    end)
  end

  defp front_revert?(search) do
    Enum.any?(Graph.edge_table(search), fn {_src, steps} ->
      Enum.any?(steps, &match?({{:revert, 0}, _}, &1))
    end)
  end

  defp book(marks, worker) do
    mark = if marks == "", do: "", else: " " <> marks

    kinds(~w(front worker)) <>
      @meet <>
      """
      family rollout : slot per key of Step#{mark}
        front never held
        #{worker}
      """
  end

  defp kinds(names) do
    ctors = Enum.map_join(names, "\n", &"  #{&1} : Step")

    """
    data Step : Type where
    #{ctors}
    """
  end

  defp rule(body) do
    kinds(~w(front worker drained)) <>
      """
      family rollout : slot per key of Step may revert
        #{body}
      """
  end

  defp parse_error(src) do
    assert {:error, msg} = Parser.parse(src)
    msg
  end

  defp check(src) do
    assert {:ok, book} = Parser.parse(src)
    Check.check_sig(book)
  end

  defp emit(src, parent \\ nil) do
    path = Path.join(tmp!(), "book.muro")
    File.write!(path, src)

    parent =
      parent || Module.concat(["OneWay#{System.unique_integer([:positive])}"])

    Muro.emit_fsm(path, parent)
  end

  defp compile!(src) do
    parent = Module.concat(["OneWayFam#{System.unique_integer([:positive])}"])
    assert {:ok, emitted} = emit(src, parent)
    {mods, diags} = Code.with_diagnostics(fn -> Code.compile_string(emitted) end)

    warnings =
      Enum.filter(diags, &(match?(%{severity: :warning}, &1) or match?({:warning, _}, &1)))

    assert warnings == [], inspect(warnings, limit: 20)
    disp = Module.concat(parent, Rollout)
    assert disp in Enum.map(mods, &elem(&1, 0))
    {:ok, book} = Parser.parse(src)
    family = Enum.find(book, &(&1.kind == :family))
    {disp, Muro.Family.step_rules(family)}
  end

  defp arrive(disp, st, dst, key, kind, index, phase, id, rules) do
    assert {:ok, ^phase, ^id, st} = Step.arrive(st, key, kind, index, rules)
    assert {^phase, ^id, dst} = disp.arrive(dst, key, kind, index)
    {st, dst}
  end

  defp resolve(disp, st, dst, id, rules) do
    assert {:ok, [], st} = Step.resolve(st, id, rules)
    assert {:ok, [], dst} = disp.resolved(dst, id)
    {st, dst}
  end

  defp revert_ok(disp, st, dst, id, rules) do
    assert {:ok, st} = Step.revert(st, id, rules)
    assert {:ok, dst} = disp.revert(dst, id)
    {st, dst}
  end

  defp close_open(disp, st, dst, rules) do
    assert {:ok, [{0, :once, :publish}], st} = Step.close_keys(st, rules)
    assert {:ok, [{0, :once, :publish}], dst} = disp.close_keys(dst)
    {st, dst}
  end

  defp revert_fn(src) do
    [_, rest] = String.split(src, "func (s *Rollout) Revert", parts: 2)
    hd(String.split(rest, "\nfunc (s *Rollout) Rerun", parts: 2))
  end

  defp tmp! do
    dir = Path.join(System.tmp_dir!(), "muro-one-way-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    dir
  end
end
