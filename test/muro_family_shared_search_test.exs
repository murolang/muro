defmodule Muro.FamilySharedSearchTest do
  # The explore listener is global, so the suite runs these alone.
  use ExUnit.Case, async: false

  alias Muro.{Check, Parser}
  alias Muro.Emit.FamilyOutline
  alias Muro.Family.Graph

  @two_families """
  data Step : Type where
    drained : Step
    cleanup : Step

  data Slot : Type where
    first : Slot
    second : Slot

  data Report : Type where
    ok : Report

  session task-work := send Report end
  session server-wait := recv Report end

  conform task : task-work := put ok done

  conform server : server-wait :=
    get (r : Report) done

  meet deploy : server with task buffer 1

  family rollout : deploy per key of Step may revert
    drained never held
    cleanup held until publish resolved, never reverted
    publish once, held until drained resolved for every key

  family slots : deploy per key of Slot
    first never held
    second held until first resolved

  temporal publish-after-drain : rollout :=
    forall (k : key). always (((opened publish) and (member k)) implies (some_resolved k drained))
  temporal cleanup-after-publish : rollout :=
    forall (k : key). always ((opened k cleanup) implies (resolved publish))
  temporal cleanup-stays : rollout :=
    forall (k : key). always ((some_resolved k cleanup) implies (always (some_resolved k cleanup)))
  temporal second-after-first : slots :=
    forall (k : key). always ((opened k second) implies (some_resolved k first))
  temporal second-keeps-first : slots :=
    forall (k : key). always ((some_resolved k second) implies (some_resolved k first))
  """

  # `drained` is never held, so it opens before `publish` resolves.
  @failing """
    temporal drained-after-publish : rollout :=
      forall (k : key). always ((opened k drained) implies (resolved publish))
  """

  @unknown_atom """
    temporal names-nothing : slots :=
      forall (k : key). always ((opened k nosuch) implies (some_resolved k first))
  """

  setup do
    on_exit(fn -> Muro.Explore.silence() end)
    :ok
  end

  defp parse(src) do
    assert {:ok, book} = Parser.parse(src)
    book
  end

  defp searches(fun) do
    flush()
    Muro.Explore.listen(self())
    result = fun.()
    Muro.Explore.silence()
    {result, collect([])}
  end

  defp collect(acc) do
    receive do
      {:muro_explore, :family, name} -> collect([name | acc])
    after
      0 -> Enum.sort(acc)
    end
  end

  defp flush do
    receive do
      {:muro_explore, _, _} -> flush()
    after
      0 -> :ok
    end
  end

  defp temporals(json) do
    json
    |> Jason.decode!()
    |> Map.fetch!("families")
    |> Enum.flat_map(fn family -> Enum.map(family["temporals"], &{family["name"], &1}) end)
  end

  defp holds_lines do
    Check.temporal_lines()
    |> Enum.flat_map(fn line ->
      case Regex.run(
             ~r/^temporal (\S+): holds in (\d+) reachable states, (\d+) transition/,
             line
           ) do
        [_, name, n, m] ->
          [{name, {:ok, String.to_integer(n), String.to_integer(m)}}]

        nil ->
          case Regex.run(~r/^temporal (\S+): holds by the hold rule \(([^)]+)\)$/, line) do
            [_, name, lemma] -> [{name, {:lemma, lemma}}]
            nil -> []
          end
      end
    end)
    |> Map.new()
  end

  defp write_book(src) do
    dir = Path.join(System.tmp_dir!(), "muro-shared-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    path = Path.join(dir, "book.muro")
    File.write!(path, src)
    on_exit(fn -> File.rm_rf!(dir) end)
    path
  end

  describe "family-json shares one search per family" do
    test "every formula of a family reads one search, with the counts muro check prints" do
      book = parse(@two_families)

      {result, names} = searches(fn -> Check.check_sig(book) end)
      assert result == :ok

      # `slots` is discharged by lemmas with no search; `rollout` searches once for `cleanup-stays`.
      assert names == ["rollout"]
      printed = holds_lines()
      verdicts = Check.family_verdicts()
      assert map_size(printed) == 5

      for {name, expected} <- printed do
        assert verdicts[name] == expected
      end

      {{:ok, json}, names} = searches(fn -> FamilyOutline.json(book) end)
      assert names == ["rollout"]

      entries = temporals(json)
      assert length(entries) == 5

      for {_family, entry} <- entries do
        assert entry["result"] == "holds"
        assert entry["detail"] == nil

        case printed[entry["name"]] do
          {:ok, n, m} ->
            assert {entry["states"], entry["transitions"]} == {n, m}

          {:lemma, lemma} ->
            assert entry["states"] == nil
            assert entry["transitions"] == nil
            assert entry["lemma"] == lemma
        end
      end

      assert Enum.map(entries, fn {family, entry} -> {family, entry["name"]} end) == [
               {"rollout", "publish-after-drain"},
               {"rollout", "cleanup-after-publish"},
               {"rollout", "cleanup-stays"},
               {"slots", "second-after-first"},
               {"slots", "second-keeps-first"}
             ]
    end

    test "verdicts from a check are written without a second search" do
      book = parse(@two_families)
      assert Check.check_sig(book) == :ok
      verdicts = Check.family_verdicts()

      {{:ok, judged}, _} = searches(fn -> FamilyOutline.json(book) end)
      {{:ok, reused}, names} = searches(fn -> FamilyOutline.json(book, verdicts: verdicts) end)
      assert names == []
      assert reused == judged

      # A family whose non-lemma formula is missing searches once for it.
      partial = Map.delete(verdicts, "cleanup-stays")
      {{:ok, mixed}, names} = searches(fn -> FamilyOutline.json(book, verdicts: partial) end)
      assert names == ["rollout"]
      assert mixed == judged
    end

    test "the checked emit reuses the check's verdicts" do
      path = write_book(@two_families)
      {{:ok, json}, names} = searches(fn -> Muro.emit_family_json(path) end)
      # One search for rollout (nested always), zero for slots (lemmas).
      assert names == ["rollout"]
      assert {:ok, ^json} = FamilyOutline.json(parse(@two_families))
    end

    test "a failing formula fails in the JSON and refuses the check, the rest still hold" do
      book = parse(@two_families <> @failing)
      {{:ok, json}, names} = searches(fn -> FamilyOutline.json(book) end)
      assert names == ["rollout"]

      by_name = Map.new(temporals(json), fn {_f, e} -> {e["name"], e} end)
      failed = by_name["drained-after-publish"]
      assert failed["result"] == "fails"
      assert failed["states"] == nil and failed["transitions"] == nil
      assert {:error, msg} = Check.check_sig(book)
      assert msg =~ "drained-after-publish: "
      assert msg =~ failed["detail"]

      assert Enum.all?(Map.delete(by_name, "drained-after-publish"), fn {_n, e} ->
               e["result"] == "holds"
             end)

      path = write_book(@two_families <> @failing)
      assert {:error, _} = Muro.emit_family_json(path)
    end

    test "an ill-formed formula does not build the graph, and a family that does not check is skipped" do
      book = parse(@two_families <> @unknown_atom)
      {{:ok, json}, _names} = searches(fn -> FamilyOutline.json(book) end)
      bad = Enum.find_value(temporals(json), fn {_f, e} -> e["name"] == "names-nothing" && e end)
      assert bad["result"] == "fails"
      assert bad["detail"] == "nosuch is not a constructor of Slot"

      unbuffered = String.replace(@two_families, " buffer 1", "")
      {{:ok, json}, names} = searches(fn -> FamilyOutline.json(parse(unbuffered)) end)
      assert names == []

      for {family, entry} <- temporals(json) do
        assert entry["result"] == "fails"
        assert entry["detail"] == "skipped because #{family} does not check"
      end
    end
  end

  describe "judge: false" do
    test "writes every formula as not judged and builds no graph" do
      book = parse(@two_families)
      {{:ok, judged}, _} = searches(fn -> FamilyOutline.json(book) end)
      {{:ok, plain}, names} = searches(fn -> FamilyOutline.json(book, judge: false) end)
      assert names == []

      for {_family, entry} <- temporals(plain) do
        assert Map.take(entry, ["result", "detail", "states", "transitions"]) == %{
                 "result" => "not judged",
                 "detail" => nil,
                 "states" => nil,
                 "transitions" => nil
               }

        assert Map.keys(entry) |> Enum.sort() ==
                 Enum.sort(["name", "result", "detail", "states", "transitions", "depends_on"])
      end

      strip = fn text ->
        text
        |> Jason.decode!()
        |> Map.update!("families", fn fams ->
          Enum.map(
            fams,
            &Map.update!(&1, "temporals", fn ts -> Enum.map(ts, fn t -> t["name"] end) end)
          )
        end)
      end

      assert strip.(plain) == strip.(judged)

      # A failing formula is not judged either.
      {{:ok, failing}, []} =
        searches(fn -> FamilyOutline.json(parse(@two_families <> @failing), judge: false) end)

      assert Enum.all?(temporals(failing), fn {_f, e} -> e["result"] == "not judged" end)
    end

    test "the check walks each formula and searches no family graph" do
      book = parse(@two_families)
      {result, names} = searches(fn -> Check.check_sig(book, judge: false) end)
      assert result == :ok
      assert names == []
      assert Check.family_verdicts() == %{}
      refute Enum.any?(Check.temporal_lines(), &String.starts_with?(&1, "temporal "))

      # The family lines and the once-step notes are still printed.
      assert Enum.any?(Check.temporal_lines(), &(&1 =~ "family rollout: deploy per key of Step"))

      assert Enum.any?(
               Check.temporal_lines(),
               &(&1 == "publish: once, held until drained resolved for every key")
             )

      # An ill-formed formula is refused with the judged message.
      bad = parse(@two_families <> @unknown_atom)
      assert {:error, judged} = Check.check_sig(bad)
      assert {:error, ^judged} = Check.check_sig(bad, judge: false)

      not_key = String.replace(@unknown_atom, "(k : key)", "(k : Slot)")
      bad = parse(@two_families <> not_key)
      assert {:error, judged} = Check.check_sig(bad)
      assert {:error, ^judged} = Check.check_sig(bad, judge: false)

      unbuffered = parse(String.replace(@two_families, " buffer 1", ""))
      assert {:error, judged} = Check.check_sig(unbuffered)
      assert {:error, ^judged} = Check.check_sig(unbuffered, judge: false)
    end

    test "emit_family_json and emit_mermaid take judge: false" do
      path = write_book(@two_families)
      {{:ok, json}, names} = searches(fn -> Muro.emit_family_json(path, judge: false) end)
      assert names == []
      assert {:ok, ^json} = FamilyOutline.json(parse(@two_families), judge: false)

      assert {:ok, judged} = Muro.emit_mermaid(path)
      {{:ok, plain}, names} = searches(fn -> Muro.emit_mermaid(path, judge: false) end)
      assert names == []
      assert plain == judged

      # A formula that fails is not judged, so the unjudged emit writes it.
      failing = write_book(@two_families <> @failing)
      assert {:error, _} = Muro.emit_family_json(failing)
      assert {:ok, text} = Muro.emit_family_json(failing, judge: false)
      assert text =~ "\"name\": \"drained-after-publish\",\n"
      assert {:ok, _} = Muro.emit_mermaid(failing, judge: false)
    end
  end

  describe "muro emit --no-judge" do
    test "family-json and mermaid accept it" do
      path = write_book(@two_families)

      {{:ok, out, ""}, names} =
        searches(fn -> Muro.CLI.Emit.run([path, "--backend", "family-json", "--no-judge"]) end)

      assert names == []
      assert {:ok, ^out} = Muro.emit_family_json(path, judge: false)
      assert Enum.all?(temporals(out), fn {_f, e} -> e["result"] == "not judged" end)

      assert {:ok, judged, ""} = Muro.CLI.Emit.run([path, "--backend", "family-json"])
      assert Enum.all?(temporals(judged), fn {_f, e} -> e["result"] == "holds" end)

      assert {:ok, diagram, ""} = Muro.CLI.Emit.run([path, "--backend", "mermaid", "--no-judge"])
      assert {:ok, ^diagram, ""} = Muro.CLI.Emit.run([path, "--backend", "mermaid"])
    end

    test "other backends refuse it" do
      path = write_book(@two_families)

      for backend <- ["elixir", "rust", "c", "go", "fsm", "exunit", "mbi"] do
        assert Muro.CLI.Emit.run([path, "--backend", backend, "--no-judge"]) ==
                 {:raise, "",
                  "--no-judge is only valid with --backend family-json or --backend mermaid"}
      end

      assert Muro.CLI.Emit.run([path, "--no-judge"]) ==
               {:raise, "",
                "--no-judge is only valid with --backend family-json or --backend mermaid"}
    end

    test "help documents the flag" do
      help = Muro.CLI.Emit.help()
      assert help =~ "--no-judge"
      assert help =~ "not judged"
    end
  end

  describe "the compact search" do
    @counter """
    data Step : Type where
      first : Step
      second : Step

    data Report : Type where
      deployed : Report

    session operator-work := send Report end
    session gate-wait := recv Report end

    conform operator : operator-work := put deployed done

    conform gate : gate-wait :=
      get (r : Report) done

    meet deploy : gate with operator buffer 1

    family rollout : deploy per key of Step may revert
      first never held
      second held until first resolved
      release once, held until first resolved for every key
    """

    defp prepared(src) do
      book = parse(src)
      family = Enum.find(book, &(&1.kind == :family))
      assert {:ok, search} = Graph.prepare(book, family)
      search
    end

    # The parent map and the edge table the search used to keep, built
    # the way the breadth-first pass settled them: the first edge into an
    # unseen state is its parent step.
    defp old_shape(search) do
      table = Graph.edge_table(search)

      {parents, _seen} =
        Enum.reduce(search.states, {%{}, MapSet.new([search.g.start])}, fn state, acc ->
          Enum.reduce(Map.fetch!(table, state), acc, fn {tag, dest}, {parents, seen} ->
            if MapSet.member?(seen, dest),
              do: {parents, seen},
              else: {Map.put(parents, dest, {tag, state}), MapSet.put(seen, dest)}
          end)
        end)

      search |> Map.put(:parents, parents) |> Map.put(:edges, table)
    end

    test "parents are numbers, and the states by number are the states" do
      search = prepared(@counter)
      assert {:ids, parent, by_id} = search.parents
      n = length(search.states)
      assert tuple_size(parent) == n and tuple_size(by_id) == n
      assert Tuple.to_list(by_id) == search.states
      assert elem(parent, 0) == -1
      assert elem(by_id, 0) == search.g.start
      refute Map.has_key?(search, :edges)

      # A parent is numbered before its child, and its edges reach it.
      for id <- 1..(n - 1) do
        pid = elem(parent, id)
        assert pid >= 0 and pid < id
        state = elem(by_id, id)
        assert Enum.any?(Graph.edges(search.g, elem(by_id, pid)), &match?({_, ^state}, &1))
      end

      assert search.transitions ==
               search
               |> Graph.edge_table()
               |> Enum.map(fn {_s, steps} -> length(steps) end)
               |> Enum.sum()
    end

    test "counterexamples are the text the parent map and the stored table printed" do
      search = prepared(@counter)
      old = old_shape(search)

      formulas = [
        # A safety failure after the key set closes.
        {:forall, "k", {:dat, "key", []},
         {:always,
          {:imp, {:and, {:opened_once, "release"}, {:member, "k"}},
           {:some_resolved, "k", "second"}}}},
        # A liveness failure: the stutter keeps second unresolved.
        {:forall, "k", {:dat, "key", []}, {:eventually, {:some_resolved, "k", "second"}}},
        {:forall, "k", {:dat, "key", []},
         {:leads_to, {:opened, "k", "first"}, {:some_resolved, "k", "second"}}},
        # One that holds.
        {:forall, "k", {:dat, "key", []},
         {:always, {:imp, {:opened, "k", "second"}, {:some_resolved, "k", "first"}}}}
      ]

      for state <- search.states do
        assert Graph.path(search, state) == Graph.path(old, state)
      end

      assert Graph.path(search, search.g.start) == []

      results = Enum.map(formulas, &Graph.decide(search, &1))
      assert Enum.map(formulas, &Graph.decide(old, &1)) == results
      assert [{:error, safety}, {:error, live}, {:error, leads}, {:ok, _, _}] = results
      assert safety =~ "the key set closes"
      assert live =~ "then forever"
      assert leads =~ "then forever"
    end

    test "a narrowing that leaves no run is still refused" do
      g = %{in_order: true, dense: false, instances: [%{id: 0}]}
      assert Graph.emptied?(g, %{{} => [{:stay, {}}]})
      refute Graph.emptied?(g, %{{} => [{:stay, {}}, {{:arrive, 0}, {:x}}]})
    end
  end
end
