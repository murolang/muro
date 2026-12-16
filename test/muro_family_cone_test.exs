defmodule Muro.FamilyConeTest do
  # `--family-search` is an application value, so these run alone.
  use ExUnit.Case, async: false

  setup do
    on_exit(fn ->
      Application.delete_env(:muro, :family_search)
      Application.delete_env(:muro, :family_max_states)
    end)

    dir = Path.join(System.tmp_dir!(), "muro_cone_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    {:ok, dir: dir}
  end

  @meeting """
  data Report : Type where
    deployed : Report

  session operator-work := send Report end
  session gate-wait := recv Report end

  conform operator : operator-work := put deployed done

  conform gate : gate-wait :=
    get (r : Report) done

  meet deploy : gate with operator buffer 1
  """

  # An expand and contract schema migration, one key per shard: a chain
  # from expand to contract, with dual_write beside backfill, two once
  # steps the shards wait on, and drop_legacy once every shard has
  # contracted. The full search passes 1,000,000 states. Each formula
  # reads one or two kinds and at most one once step.
  @migration """
  data Step : Type where
    expand : Step
    dual_write : Step
    backfill : Step
    compare : Step
    read_new : Step
    stop_old_writes : Step
    contract : Step

  #{@meeting}
  family migration : deploy per key of Step may revert
    migrator_shipped once, never reverted
    reader_shipped once, never reverted
    expand held until migrator_shipped resolved
    dual_write held until expand resolved
    backfill held until expand resolved
    compare held until backfill resolved, dual_write resolved
    read_new held until compare resolved, reader_shipped resolved
    stop_old_writes held until read_new resolved
    contract held until stop_old_writes resolved
    drop_legacy once, held until contract resolved for every key

  temporal expand-after-migrator : migration :=
    forall (k : key). always ((opened k expand) implies (resolved migrator_shipped))
  temporal backfill-after-expand : migration :=
    forall (k : key). always ((opened k backfill) implies (some_resolved k expand))
  temporal compare-after-dual-write : migration :=
    forall (k : key). always ((opened k compare) implies (some_resolved k dual_write))
  temporal read-new-after-reader : migration :=
    forall (k : key). always ((opened k read_new) implies (resolved reader_shipped))
  temporal contract-after-stop : migration :=
    forall (k : key). always ((opened k contract) implies (some_resolved k stop_old_writes))
  temporal drop-legacy-after-every-contract : migration :=
    forall (k : key). always (((opened drop_legacy) and (member k)) implies (some_resolved k contract))
  """

  # Three kinds in a chain. The full search fits, so the two searches
  # can be compared.
  @three """
  data Step : Type where
    expand : Step
    backfill : Step
    contract : Step

  #{@meeting}
  family migration : deploy per key of Step may revert
    expand never held
    backfill held until expand resolved
    contract held until backfill resolved
    drop_legacy once, held until contract resolved for every key

  temporal backfill-after-expand : migration :=
    forall (k : key). always ((opened k backfill) implies (some_resolved k expand))
  temporal contract-after-backfill : migration :=
    forall (k : key). always ((opened k contract) implies (some_resolved k backfill))
  temporal drop-legacy-after-every-contract : migration :=
    forall (k : key). always (((opened drop_legacy) and (member k)) implies (some_resolved k contract))
  """

  # contract waits on backfill, and backfill on expand. The smaller
  # model of this formula drops backfill, so contract opens freely there
  # and the formula fails on it. The full search holds it.
  @through """
  temporal contract-after-expand : migration :=
    forall (k : key). always ((opened k contract) implies (some_resolved k expand))
  """

  @false_formulas """
  temporal backfill-after-contract : migration :=
    forall (k : key). always ((opened k backfill) implies (some_resolved k contract))
  temporal member-contracted : migration :=
    forall (k : key). always ((member k) implies (some_resolved k contract))
  temporal expand-after-drop : migration :=
    forall (k : key). always ((opened k expand) implies (resolved drop_legacy))
  """

  # A compound always formula over two `until` dependencies: does not match
  # a single rule lemma, so it goes through cone/full search.
  @compound """
  temporal compare-needs-both : migration :=
    forall (k : key). always ((opened k compare) implies ((some_resolved k backfill) and (some_resolved k dual_write)))
  """

  # Non-lemma always formula on `@three`: `expand` and `backfill` cannot both
  # be held (since `expand` is never held), so its smaller model keeps only
  # `expand` and `backfill` and decides it in 247 states.
  @three_cone_formula """
  temporal backfill-and-not-held-expand : migration :=
    forall (k : key). always ((opened k backfill) implies ((some_resolved k expand) and (not (held k expand))))
  """

  test "cone and full agree on the keyed examples and a three-kind migration", %{dir: dir} do
    three = write(dir, "three.muro", @three <> @three_cone_formula)

    books =
      [three] ++
        Enum.map(
          ~w(keyed-commands keyed-publish keyed-release keyed-rollback keyed-slots),
          &"examples/#{&1}.muro"
        )

    for path <- books do
      full = check(path, ["--family-search", "full"])
      cone = check(path, [])
      assert elem(full, 0) == :ok, path
      assert verdicts(full) == verdicts(cone), path
      assert cone == check(path, ["--family-search", "cone"]), path
    end

    {:ok, out, _} = check(three, [])

    assert out =~
             "drop_legacy: for every key holds by the hold rule (Muro.Family.Unified.once-every-obligation)\n"

    assert out =~
             "temporal backfill-after-expand: holds by the hold rule (Muro.Family.Unified.until-open)"

    assert out =~
             "temporal contract-after-backfill: holds by the hold rule (Muro.Family.Unified.until-open)"

    assert out =~
             "temporal backfill-and-not-held-expand: holds in 247 reachable states of its smaller model"
  end

  test "a false always is refuted under cone with the full search's counterexample", %{dir: dir} do
    path = write(dir, "false.muro", @three <> @false_formulas)
    {:raise, _, full} = check(path, ["--family-search", "full"])
    {:raise, _, cone} = check(path, [])
    assert cone == full
    assert cone =~ "backfill-after-contract: always ((opened a backfill) implies"
    assert cone =~ "member-contracted: always ((member a) implies"
    assert cone =~ "expand-after-drop: always ((opened a expand) implies"
  end

  test "a formula its smaller model does not show is decided on the full search", %{dir: dir} do
    path = write(dir, "through.muro", @three <> @through)
    {:ok, full, _} = check(path, ["--family-search", "full"])
    {:ok, cone, _} = check(path, [])
    [line] = Regex.run(~r/temporal contract-after-expand: [^\n]*\n/, full)
    assert cone =~ line
    refute line =~ "smaller model"
  end

  test "lemmas check the migration book with no search, and cone checks a non-lemma formula on it by default",
       %{
         dir: dir
       } do
    path = write(dir, "migration.muro", @migration)

    # All 6 declarations and the `for every key` obligation are discharged
    # by the proved Agda lemmas with zero family search, even under full and
    # `--max-states 1`.
    {:ok, out, ""} = check(path, ["--family-search", "full", "--max-states", "1"])

    assert out =~
             "drop_legacy: for every key holds by the hold rule (Muro.Family.Unified.once-every-obligation)\n"

    assert out =~
             "temporal expand-after-migrator: holds by the hold rule (Muro.Family.Unified.until-once-open)\n"

    assert out =~
             "temporal backfill-after-expand: holds by the hold rule (Muro.Family.Unified.until-open)\n"

    assert out =~
             "temporal compare-after-dual-write: holds by the hold rule (Muro.Family.Unified.until-open)\n"

    assert out =~
             "temporal read-new-after-reader: holds by the hold rule (Muro.Family.Unified.until-once-open)\n"

    assert out =~
             "temporal contract-after-stop: holds by the hold rule (Muro.Family.Unified.until-open)\n"

    assert out =~
             "temporal drop-legacy-after-every-contract: holds by the hold rule (Muro.Family.Unified.once-every-open)\n"

    refute out =~ "reachable states"

    # Adding a compound non-lemma `always` formula exceeds `--max-states`
    # under full search and succeeds on its smaller model by default (cone).
    with_compound = write(dir, "migration_compound.muro", @migration <> @compound)
    {:raise, _, err} = check(with_compound, ["--family-search", "full", "--max-states", "100000"])
    assert err =~ "more than 100000 reachable states"

    {:ok, cout, ""} = check(with_compound, ["--max-states", "100000"])

    assert cout =~
             ~r/temporal compare-needs-both: holds in \d+ reachable states of its smaller model/
  end

  test "the default is cone, --family-search full uses full search, and liveness stays on full",
       %{
         dir: dir
       } do
    path = write(dir, "three_cone.muro", @three <> @three_cone_formula)
    default = check(path, [])
    assert default == check(path, ["--family-search", "cone"])
    {:ok, out, ""} = default

    assert out =~
             "temporal backfill-and-not-held-expand: holds in 247 reachable states of its smaller model"

    {:ok, full_out, ""} = check(path, ["--family-search", "full"])
    refute full_out =~ "smaller model"

    assert full_out =~
             ~r/temporal backfill-and-not-held-expand: holds in \d+ reachable states, \d+ transitions\n/

    # Liveness (`leads_to` / `eventually`) stays on the full search under default cone mode.
    live_path =
      write(
        dir,
        "three_live.muro",
        """
        data Step : Type where
          expand : Step
          backfill : Step
          contract : Step

        #{@meeting}
        family migration : deploy per key of Step
          expand never held
          backfill held until expand resolved
          contract held until backfill resolved

        temporal expand-resolves : migration :=
          forall (k : key). (opened k expand) leads_to (some_resolved k expand)
        temporal expand-eventually : migration :=
          forall (k : key). eventually (some_resolved k expand)
        """
      )

    {:ok, live_out, ""} = check(live_path, [])
    {:ok, live_full, ""} = check(live_path, ["--family-search", "full"])

    for name <- ~w(expand-resolves expand-eventually) do
      [live_line] = Regex.run(~r/temporal #{name}: [^\n]*\n/, live_out)
      assert live_full =~ live_line
      refute live_line =~ "smaller model"
    end
  end

  test "--family-search takes full or cone" do
    {:raise, _, err} = check("examples/keyed-publish.muro", ["--family-search", "some"])
    assert err =~ "--family-search must be full or cone"
  end

  test "a run without a flag does not keep the flag of an earlier run", %{dir: dir} do
    path = write(dir, "three_cone.muro", @three <> @three_cone_formula)
    {:ok, default, ""} = check(path, [])

    {:raise, _, err} = check(path, ["--max-states", "0"])
    assert err =~ "--max-states must be a positive integer"
    assert check(path, []) == {:ok, default, ""}

    {:raise, _, _} = check(path, ["--max-states", "5"])
    assert check(path, []) == {:ok, default, ""}

    {:raise, _, _} = check(path, ["--family-search", "full", "--fuel", "0"])
    assert Muro.Family.Graph.search_mode() == :cone

    {:ok, full, ""} = check(path, ["--family-search", "full"])
    refute full =~ "smaller model"
    assert check(path, []) == {:ok, default, ""}
  end

  test "a run uses the configured values and gives them back", %{dir: dir} do
    path = write(dir, "three_cone.muro", @three <> @three_cone_formula)
    Application.put_env(:muro, :family_search, :full)
    Application.put_env(:muro, :family_max_states, 5)

    {:raise, _, err} = check(path, [])
    assert err =~ "more than 5 reachable states"
    assert Application.get_env(:muro, :family_search) == :full
    assert Application.get_env(:muro, :family_max_states) == 5

    {:ok, out, ""} = check(path, ["--family-search", "cone", "--max-states", "100000"])
    assert out =~ "smaller model"
    assert Application.get_env(:muro, :family_search) == :full
    assert Application.get_env(:muro, :family_max_states) == 5

    Application.delete_env(:muro, :family_search)
    Application.delete_env(:muro, :family_max_states)
    {:ok, _, ""} = check(path, ["--family-search", "full", "--max-states", "50000"])
    assert Application.fetch_env(:muro, :family_search) == :error
    assert Application.fetch_env(:muro, :family_max_states) == :error
  end

  test "the help default for --max-states does not follow a run's flag" do
    {:raise, _, _} = check("examples/keyed-commands.muro", ["--max-states", "5"])
    Application.put_env(:muro, :family_max_states, 5)
    max = Enum.find(Muro.CLI.Check.options(), &(&1.name == :max_states))
    assert max.default == "1000000"
  end

  test "one smaller model is held at a time" do
    # Each of these formulas reads a different kind, so each has its own
    # smaller model. Only the last one built stays in memory.
    {:ok, book} = Muro.Parser.parse(@three)
    family = Enum.find(book, &match?(%{kind: :family}, &1))
    cone = Muro.Family.Graph.cone_prep(book, family)
    {:cone, %{ref: ref}} = cone

    held = fn ->
      Enum.count(Process.get_keys(), &match?({Muro.Family.Graph, :cone, ^ref, _}, &1))
    end

    for %{kind: :temporal} = decl <- book do
      assert {:smaller, _, _} = Muro.Family.Graph.decide_cone(cone, decl.formula)
      assert held.() == 1
    end

    assert {:ok, _} = Muro.Family.Graph.obligation_cone(cone)
    assert held.() == 1
    Muro.Family.Graph.cone_release(cone)
    assert held.() == 0
  end

  test "once the full search is built, the rest of the family is decided on it" do
    # contract-after-expand does not hold on its smaller model, so it
    # builds the full search. The formulas after it, and the obligation,
    # read that search and build no smaller model beside it.
    {:ok, book} = Muro.Parser.parse(@three <> @through)
    family = Enum.find(book, &match?(%{kind: :family}, &1))
    formula = fn name -> Enum.find(book, &match?(%{kind: :temporal, name: ^name}, &1)).formula end
    cone = Muro.Family.Graph.cone_prep(book, family)
    {:cone, %{ref: ref}} = cone
    held = fn what -> Process.get({Muro.Family.Graph, :cone, ref, what}) end

    assert {:ok, n, _} = Muro.Family.Graph.decide_cone(cone, formula.("contract-after-expand"))
    assert {:ok, %{states: states}} = held.(:full)
    assert n == length(states)
    assert held.(:smaller) == nil

    for name <- ~w(backfill-after-expand contract-after-backfill drop-legacy-after-every-contract) do
      assert {:ok, ^n, _} = Muro.Family.Graph.decide_cone(cone, formula.(name))
      assert held.(:smaller) == nil
    end

    assert Muro.Family.Graph.obligation_cone(cone) == :full
    assert held.(:smaller) == nil
    Muro.Family.Graph.cone_release(cone)
  end

  test "a cut whose smaller model failed is not built again" do
    # The full search passes --max-states, so the family has no search
    # to fall back on. The second formula on the same cut goes to the
    # full search's refusal without building the smaller model again.
    Application.put_env(:muro, :family_max_states, 2000)
    {:ok, book} = Muro.Parser.parse(@three <> @through)
    family = Enum.find(book, &match?(%{kind: :family}, &1))
    decl = Enum.find(book, &match?(%{kind: :temporal, name: "contract-after-expand"}, &1))
    cone = Muro.Family.Graph.cone_prep(book, family)
    {:cone, %{ref: ref}} = cone
    held = fn what -> Process.get({Muro.Family.Graph, :cone, ref, what}) end

    assert {:error, msg} = Muro.Family.Graph.decide_cone(cone, decl.formula)
    assert msg =~ "more than 2000 reachable states"
    assert held.(:smaller) == nil
    assert MapSet.size(held.(:failed)) == 1

    assert {:error, ^msg} = Muro.Family.Graph.decide_cone(cone, decl.formula)
    assert held.(:smaller) == nil
    assert MapSet.size(held.(:failed)) == 1

    Muro.Family.Graph.cone_release(cone)
  end

  defp write(dir, name, text) do
    path = Path.join(dir, name)
    File.write!(path, text)
    path
  end

  defp check(path, flags), do: Muro.CLI.Check.run([path | flags])

  # The verdict of each declaration, without the counts and without the
  # obligation line cone adds.
  defp verdicts({tag, out, err}) do
    lines =
      (out <> "\n" <> err)
      |> String.split("\n")
      |> Enum.reject(&(&1 =~ "for every key holds in"))
      |> Enum.map(
        &String.replace(
          &1,
          ~r/holds in \d+ reachable states( of its smaller model)?, \d+ transitions?/,
          "holds"
        )
      )

    {tag, lines}
  end
end
