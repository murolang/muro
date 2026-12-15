defmodule Muro.FamilyLemmasTest do
  use ExUnit.Case, async: false

  alias Muro.{Check, Parser}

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

  setup do
    on_exit(fn -> Muro.Explore.silence() end)
    :ok
  end

  test "migration book checks with zero family graph searches and names each lemma" do
    {:ok, book} = Parser.parse(@migration)
    Muro.Explore.listen(self())
    assert Check.check_sig(book) == :ok
    Muro.Explore.silence()

    assert collect_searches([]) == []

    assert Check.temporal_lines() == [
             "family migration: deploy per key of Step may revert",
             "migrator_shipped: once, open from the start",
             "reader_shipped: once, open from the start",
             "drop_legacy: once, held until contract resolved for every key",
             "drop_legacy: an empty closed set opens it",
             "drop_legacy: for every key holds by the hold rule (Muro.Family.Unified.once-every-obligation)",
             "temporal expand-after-migrator: holds by the hold rule (Muro.Family.Unified.until-once-open)",
             "temporal backfill-after-expand: holds by the hold rule (Muro.Family.Unified.until-open)",
             "temporal compare-after-dual-write: holds by the hold rule (Muro.Family.Unified.until-open)",
             "temporal read-new-after-reader: holds by the hold rule (Muro.Family.Unified.until-once-open)",
             "temporal contract-after-stop: holds by the hold rule (Muro.Family.Unified.until-open)",
             "temporal drop-legacy-after-every-contract: holds by the hold rule (Muro.Family.Unified.once-every-open)"
           ]
  end

  test "all six lemma variants discharge and mismatched shapes stay on the search" do
    src = """
    data Step : Type where
      front : Step
      worker : Step
      cleanup : Step

    #{@meeting}
    family rollout : deploy per key of Step may revert
      released once
      front never held
      worker held until front resolved, released resolved
      publish once, held until worker resolved for every key
      cleanup held until publish resolved

    temporal l1-open : rollout :=
      forall (k : key). always ((opened k worker) implies (some_resolved k front))
    temporal l1-res : rollout :=
      forall (k : key). always ((some_resolved k worker) implies (some_resolved k front))
    temporal l2-open : rollout :=
      forall (k : key). always ((opened k worker) implies (resolved released))
    temporal l2-res : rollout :=
      forall (k : key). always ((some_resolved k cleanup) implies (resolved publish))
    temporal l4-open-comm : rollout :=
      forall (k : key). always (((member k) and (opened publish)) implies (some_resolved k worker))
    temporal l4-res : rollout :=
      forall (k : key). always (((resolved publish) and (member k)) implies (some_resolved k worker))
    """

    {:ok, book} = Parser.parse(src)
    Muro.Explore.listen(self())
    assert Check.check_sig(book) == :ok
    Muro.Explore.silence()
    assert collect_searches([]) == []

    lines = Check.temporal_lines()
    assert "temporal l1-open: holds by the hold rule (Muro.Family.Unified.until-open)" in lines
    assert "temporal l1-res: holds by the hold rule (Muro.Family.Unified.until-resolved)" in lines

    assert "temporal l2-open: holds by the hold rule (Muro.Family.Unified.until-once-open)" in lines

    assert "temporal l2-res: holds by the hold rule (Muro.Family.Unified.until-once-resolved)" in lines

    assert "temporal l4-open-comm: holds by the hold rule (Muro.Family.Unified.once-every-open)" in lines

    assert "temporal l4-res: holds by the hold rule (Muro.Family.Unified.once-every-resolved)" in lines

    # Mismatched key variables must NOT be discharged by a lemma (and fail the search).
    cross_key =
      src <>
        """
        temporal wrong-key : rollout :=
          forall (k : key). forall (j : key). always ((opened k worker) implies (some_resolved j front))
        """

    {:ok, bad_book} = Parser.parse(cross_key)
    assert {:error, msg} = Check.check_sig(bad_book)
    assert msg =~ "wrong-key:"
    assert msg =~ "fails in rollout"
  end

  test "front-before-worker is not matched by any lemma" do
    {:ok, book} = Parser.parse(File.read!("examples/keyed-rollback.muro"))
    family = Enum.find(book, &(&1.kind == :family))
    front = Enum.find(book, &(&1.kind == :temporal and &1.name == "front-before-worker"))
    some = Enum.find(book, &(&1.kind == :temporal and &1.name == "some-front-before-worker"))
    stays = Enum.find(book, &(&1.kind == :temporal and &1.name == "worker-stays"))

    assert Muro.Family.match_lemma(family, front.formula) == nil
    assert Muro.Family.match_lemma(family, some.formula) == "Muro.Family.Unified.until-resolved"
    assert Muro.Family.match_lemma(family, stays.formula) == nil
  end

  defp collect_searches(acc) do
    receive do
      {:muro_explore, :family, name} -> collect_searches([name | acc])
    after
      0 -> Enum.reverse(acc)
    end
  end
end
