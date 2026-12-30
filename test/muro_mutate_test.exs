defmodule Muro.MutateTest do
  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  @half "examples/half_ok.muro"

  test "half_ok reports every mutant of half, byte for byte" do
    {:ok, report} = Muro.Mutate.report(@half, only: ["half"], concurrency: 1)
    version = Mix.Tasks.Muro.version()

    assert report.version == version
    assert report.book == @half

    assert report.summary == %{
             killed: 5,
             surviving: 1,
             equivalent: 0,
             out_of_fuel: 0,
             discarded: 11
           }

    assert report.defs == [
             %{name: "half", rechecked: 1, evidence: 5, evidence_names: ["half_ok"]}
           ]

    assert Enum.map(report.mutants, & &1.outcome) |> Enum.uniq() |> Enum.sort() ==
             ["discarded", "killed", "surviving"]

    for mutant <- report.mutants do
      assert mutant.def == "half"
      assert mutant.location =~ ~r/examples\/half_ok\.muro:\d+:\d+$/
      assert mutant.before != ""
      assert Map.fetch!(mutant, :after) != ""

      if mutant.outcome == "killed" do
        assert mutant.killed_by == [
                 %{name: "half_ok", location: "examples/half_ok.muro:37:1"}
               ]
      else
        assert mutant.killed_by == []
      end
    end

    survivor = Enum.find(report.mutants, &(&1.outcome == "surviving"))
    assert survivor.id == "half#12"
    assert survivor.operator == "replace_ctor"
    assert survivor.location == "examples/half_ok.muro:25:18"
    assert survivor.before == "0"
    assert Map.fetch!(survivor, :after) == "suc(0)"

    body = File.read!("test/fixtures/mutate/half_only.txt")
    assert Muro.Mutate.render(report) == "Muro v#{version}\n" <> body

    json = Muro.Mutate.render_json(report)
    assert json == second_json()
    assert json == schedulers_json()
    assert_json(json, version)
  end

  test "a weak theorem leaves the unconstrained arm surviving" do
    path = write!("weak.muro", weak_src())
    {:ok, report} = Muro.Mutate.report(path, only: ["not"])

    survivors = Enum.filter(report.mutants, &(&1.outcome == "surviving"))
    assert length(survivors) == 2

    arm = Enum.find(survivors, &(&1.operator == "replace_ctor"))
    assert arm.location =~ ~r/:9:18$/
    assert arm.before == "true"
    assert Map.fetch!(arm, :after) == "false"
    assert arm.killed_by == []

    scrutinee = Enum.find(survivors, &(&1.operator == "replace_var" and &1.before == "b"))
    assert Map.fetch!(scrutinee, :after) == "true"
    assert scrutinee.killed_by == []

    killed = Enum.find(report.mutants, &(&1.id == "not#4"))
    assert killed.outcome == "killed"
    assert killed.before == "false"
    assert hd(killed.killed_by).name == "not_true"
  end

  test "an arm swap that computes the same value is equivalent" do
    path = write!("same.muro", same_src())
    {:ok, report} = Muro.Mutate.report(path, only: ["same"])

    swap = Enum.find(report.mutants, &(&1.operator == "swap_arms"))
    assert swap.outcome == "equivalent"
    assert swap.killed_by == []
    assert swap.before =~ "true  => plus 0 0"
    assert Map.fetch!(swap, :after) =~ "true  => 0"
    assert Map.fetch!(swap, :after) =~ "false  => plus 0 0"
    assert report.summary.equivalent >= 1
  end

  test "a mutant the fuel cannot decide is out of fuel" do
    path = write!("fuel.muro", fuel_src(40))
    {:ok, report} = Muro.Mutate.report(path, only: ["use"], fuel: 30, concurrency: 1)

    dear =
      Enum.find(report.mutants, fn mutant ->
        mutant.operator == "replace_call" and Map.fetch!(mutant, :after) == "dear n n"
      end)

    assert dear.outcome == "out_of_fuel"
    assert dear.killed_by == []
    refute Enum.any?(report.mutants, &(&1.outcome == "killed" and &1.id == dear.id))
    assert report.summary.out_of_fuel >= 1
  end

  test "a theorem that does not mention the definition is not re-checked" do
    path = write!("deps.muro", deps_src())
    {:ok, report} = Muro.Mutate.report(path, only: ["a"])
    [info] = report.defs

    assert info.name == "a"
    assert info.evidence_names == ["a_ok"]
    assert info.rechecked == 1
    assert info.evidence > info.rechecked
    refute "b_ok" in info.evidence_names

    assert Muro.Mutate.render(report) =~
             "a: re-checked #{info.rechecked} of #{info.evidence} evidence definitions"
  end

  test "plus is re-checked only through definitions that mention it" do
    {:ok, report} = Muro.Mutate.report(@half, only: ["plus"], concurrency: 1)
    [info] = report.defs

    assert info.evidence_names == ["plus_suc", "half_ok"]
    assert info.rechecked == 2
    assert info.evidence == 5

    swap = Enum.find(report.mutants, &(&1.operator == "swap_args"))
    assert swap.outcome == "discarded"
    assert swap.discard == :termination
    assert swap.location == "examples/half_ok.muro:8:23"
    assert Map.fetch!(swap, :after) == "plus m np"
  end

  test "the same book run twice is byte-identical JSON under two schedulers" do
    opts = [only: ["not"]]
    path = write!("det.muro", weak_src())

    {:ok, once} = Muro.Mutate.report(path, opts ++ [concurrency: 1])
    {:ok, twice} = Muro.Mutate.report(path, opts ++ [concurrency: 1])
    {:ok, wide} = Muro.Mutate.report(path, opts ++ [concurrency: System.schedulers_online()])

    assert Muro.Mutate.render_json(once) == Muro.Mutate.render_json(twice)
    assert Muro.Mutate.render_json(once) == Muro.Mutate.render_json(wide)
    assert Muro.Mutate.render(once) == Muro.Mutate.render(wide)
  end

  test "--only keeps the named run and --max-mutants-per-def stops the enumeration" do
    {:ok, capped} = Muro.Mutate.report(@half, only: ["half"], max_mutants_per_def: 1)
    assert Enum.map(capped.mutants, & &1.id) == ["half#1"]
    assert hd(capped.defs).name == "half"

    {:ok, none} = Muro.Mutate.report(@half, only: ["half"], max_mutants_per_def: 0)
    assert none.mutants == []
    assert hd(none.defs).rechecked == 1
    assert Muro.Mutate.render(none) =~ "half: re-checked 1 of 5 evidence definitions"
    refute Muro.Mutate.render(none) =~ "half#1"

    assert {:error, :only, msg} = Muro.Mutate.report(@half, only: ["half_ok"])
    assert msg =~ "half_ok"
    assert {:error, :only, _} = Muro.Mutate.report(@half, only: ["missing"])
  end

  test "mix muro.mutate prints the report and the JSON object" do
    version = Mix.Tasks.Muro.version()
    {out, err, code} = run_task(["--only", "half", "--max-mutants-per-def", "0", @half])
    assert code == :ok
    assert err == ""
    assert out =~ "Muro v#{version}\n"
    assert out =~ "half: re-checked 1 of 5 evidence definitions\n"
    refute out =~ "plus: re-checked"
    refute out =~ "half#1"

    {json_out, json_err, json_code} =
      run_task(["--only", "half", "--max-mutants-per-def", "0", "--json", @half])

    assert json_code == :ok
    assert json_err == ""
    decoded = JSON.decode!(json_out)
    assert decoded["summary"]["killed"] == 0
    assert decoded["mutants"] == []
    assert MapSet.new(Map.keys(decoded)) == MapSet.new(["book", "version", "summary", "mutants"])
    refute Map.has_key?(decoded, "defs")

    assert String.starts_with?(
             json_out,
             ~s({"book":"#{@half}","version":"#{version}","summary":{"killed":0,"surviving":0,"equivalent":0,"out_of_fuel":0,"discarded":0},"mutants":[]}\n)
           )
  end

  test "--max-survivors exits 1 after the report, and a clean cap exits 0" do
    path = write!("cap.muro", weak_src())
    {out, err, code} = run_task(["--max-survivors", "0", path])
    assert code == {:shutdown, 1}
    assert out =~ "surviving: 2\n"
    assert err =~ "2 survivors exceed --max-survivors 0\n"

    quiet = write!("quiet.muro", deps_src())
    {quiet_out, quiet_err, quiet_code} = run_task(["--only", "a", "--max-survivors", "0", quiet])
    assert quiet_code == :ok
    assert quiet_err =~ "a#1 replace_ctor killed\n"
    refute quiet_err =~ "survivors exceed"
    assert quiet_out =~ "surviving: 0\n"
  end

  test "replacing a passed-along key with a different constructor is killed" do
    path = write!("find.muro", find_true_src())
    {:ok, report} = Muro.Mutate.report(path, only: ["g"], concurrency: 1)

    mutant =
      Enum.find(report.mutants, fn mutant ->
        mutant.operator == "replace_var" and mutant.before == "k" and mutant.after == "wild"
      end)

    assert mutant.outcome == "killed"
    assert Enum.any?(mutant.killed_by, &(&1.name == "g-is-find"))
  end

  test "a book that does not check exits 2 and is not mutated" do
    version = Mix.Tasks.Muro.version()
    path = write!("bad.muro", "def z : run Nat := true\n")
    {out, err, code} = run_task(["--json", path])

    assert code == {:shutdown, 2}

    assert Muro.Test.MixOutput.drop_project_headers(out) == "Muro v#{version}\n"
    assert err =~ "refusing to mutate a book that does not check\n"
    refute out =~ "{"
    refute err =~ "{"
  end

  test "the task rejects a bad flag and a name that is not a run definition" do
    assert_raise Mix.Error, ~r/unknown option/, fn ->
      Mix.Tasks.Muro.Mutate.run(["--nope", @half])
    end

    assert_raise Mix.Error, ~r/expected one path/, fn ->
      Mix.Tasks.Muro.Mutate.run([])
    end

    assert_raise Mix.Error, ~r/--fuel must be a positive integer/, fn ->
      Mix.Tasks.Muro.Mutate.run(["--fuel", "0", @half])
    end

    assert_raise Mix.Error, ~r/half_ok is not a run definition/, fn ->
      Mix.Tasks.Muro.Mutate.run(["--only", "half_ok", @half])
    end
  end

  defp second_json do
    {:ok, report} = Muro.Mutate.report(@half, only: ["half"], concurrency: 1)
    Muro.Mutate.render_json(report)
  end

  defp schedulers_json do
    {:ok, report} =
      Muro.Mutate.report(@half, only: ["half"], concurrency: System.schedulers_online())

    Muro.Mutate.render_json(report)
  end

  defp assert_json(json, version) do
    assert String.ends_with?(json, "\n")

    assert String.starts_with?(
             json,
             ~s({"book":"#{@half}","version":"#{version}","summary":{"killed":5,"surviving":1,"equivalent":0,"out_of_fuel":0,"discarded":11},"mutants":[)
           )

    decoded = JSON.decode!(json)
    assert decoded["version"] == version
    assert decoded["summary"]["surviving"] == 1
    assert decoded["summary"]["killed"] == 5

    assert String.contains?(
             json,
             ~s|{"id":"half#12","def":"half","operator":"replace_ctor","location":"examples/half_ok.muro:25:18","before":"0","after":"suc(0)","outcome":"surviving","killed_by":[]}|
           )

    assert String.contains?(
             json,
             ~s|"outcome":"killed","killed_by":[{"name":"half_ok","location":"examples/half_ok.muro:37:1"}]|
           )
  end

  defp run_task(args) do
    parent = self()

    stdout =
      capture_io(fn ->
        stderr =
          capture_io(:stderr, fn ->
            send(parent, {:result, task_result(args)})
          end)

        send(parent, {:stderr, stderr})
      end)

    assert_received {:stderr, stderr}
    assert_received {:result, code}
    {Muro.Test.MixOutput.drop_project_headers(stdout), stderr, code}
  end

  defp task_result(args) do
    try do
      Mix.Tasks.Muro.Mutate.run(args)
      :ok
    catch
      :exit, reason -> reason
    end
  end

  defp write!(name, src) do
    dir = Path.join(System.tmp_dir!(), "muro_mutate_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, name)
    File.write!(path, src)
    path
  end

  defp weak_src do
    """
    data Bool : Type where
      true : Bool
      false : Bool

    def not : run Π (b : Bool) → Bool :=
      λ (b : Bool) →
        match b motive (λ _ → Bool)
          | true => false
          | false => true

    def not_true : evidence {not true ≡ false : Bool} := refl
    """
  end

  defp same_src do
    """
    data Bool : Type where
      true : Bool
      false : Bool

    def same : run Π (b : Bool) → Nat :=
      λ (b : Bool) →
        match b motive (λ _ → Nat)
          | true => plus 0 0
          | false => 0

    def same_true : evidence {same true ≡ 0 : Nat} := refl
    def same_false : evidence {same false ≡ 0 : Nat} := refl
    """
  end

  defp deps_src do
    """
    def a : run Nat := 0
    def b : run Nat := 0
    def a_ok : evidence {a ≡ 0 : Nat} := refl
    def b_ok : evidence {b ≡ 0 : Nat} := refl
    """
  end

  defp fuel_src(k) do
    n = numeral(k)

    """
    def dear : run Π (n : Nat) → Π (m : Nat) → Nat :=
      λ (n : Nat) → λ (m : Nat) →
        match n motive (λ _ → Nat)
          | 0 => m
          | suc np => suc(dear np m)

    def cheap : run Π (n : Nat) → Π (m : Nat) → Nat :=
      λ (n : Nat) → λ (m : Nat) → m

    def use : run Π (+ n : Nat) → Nat :=
      λ (+ n : Nat) → cheap n n

    def use_ok : evidence {use #{n} ≡ #{n} : Nat} := refl
    """
  end

  defp numeral(0), do: "0"
  defp numeral(k) when k > 0, do: "suc(#{numeral(k - 1)})"

  defp find_true_src do
    """
    data Bool : Type where
      true : Bool
      false : Bool
    data List (A : Type) : Type where
      nil : List A
      cons : A → List A → List A
    data Key : Type where
      wild : Key
      named : Nat → Key

    def eq-nat : run Π (a : Nat) → Π (b : Nat) → Bool :=
      λ (a : Nat) → λ (b : Nat) →
        match a motive (λ _ → Bool)
          | 0 => (match b motive (λ _ → Bool) | 0 => true | suc _ => false)
          | suc p => (match b motive (λ _ → Bool) | 0 => false | suc q => eq-nat p q)

    def eq-key : run Π (k : Key) → Π (j : Key) → Bool :=
      λ (k : Key) → λ (j : Key) →
        match k motive (λ _ → Bool)
          | wild => (match j motive (λ _ → Bool) | wild => true | named _ => false)
          | named n => (match j motive (λ _ → Bool) | wild => false | named m => eq-nat n m)

    def or : run Π (a : Bool) → Π (b : Bool) → Bool :=
      λ (a : Bool) → λ (b : Bool) → match a motive (λ _ → Bool) | true => true | false => b

    def find : run Π (+ k : Key) → Π (t : List Key) → Bool :=
      λ (+ k : Key) → λ (t : List Key) →
        match t motive (λ _ → Bool)
          | nil => false
          | cons x xs => or (find k xs) (eq-key k x)

    def g : run Π (+ k : Key) → Π (t : List Key) → Bool :=
      λ (+ k : Key) → λ (t : List Key) → find k t

    def g-is-find : evidence Π (k : Key) → Π (t : List Key) → {g k t ≡ find k t : Bool} :=
      λ (k : Key) → λ (t : List Key) → refl
    def same-key : evidence Π (t : List Key) → {find wild t ≡ find wild t : Bool} :=
      λ (t : List Key) → refl
    """
  end

  test "motive substitution shadows interval binders in coe and hcom inside run definitions" do
    valid =
      write!("kan_motive_ok.muro", """
      data Box : Type where
        wrap : Nat → Box

      def unbox : run Box → Nat :=
        λ (b : Box) →
          match b motive (λ (x : Box) →
            match (hcom i0 i0 (λ (x : I) → Nat) i0
                     (λ (x : I) → coe x x (λ _ → Nat) 0)
                     (λ (x : I) → coe x x (λ _ → Nat) 0)
                     (λ (x : I) → coe x x (λ _ → Nat) 0))
            motive (λ _ → Type)
              | 0 => Nat
              | suc _ => Empty)
            | wrap n => n

      def unbox-ok : evidence {unbox (wrap (suc 0)) ≡ suc 0 : Nat} := refl
      """)

    assert {:ok, report} = Muro.Mutate.report(valid, only: ["unbox"], concurrency: 1)

    assert Enum.any?(
             report.mutants,
             &(&1.operator == "replace_ctor" and &1.outcome == "killed")
           ) or
             Enum.any?(
               report.mutants,
               &(&1.operator == "replace_var" and &1.outcome == "killed")
             )
  end

  @vacuity "test/fixtures/mutate/evidence_vacuity.muro"

  test "evidence mutation flags vacuous theorems and clears meaningful ones" do
    # Default run mode stays unchanged: mutates run defs (not evidence models),
    # and refuses evidence names in --only.
    {:ok, run_only} = Muro.Mutate.report(@vacuity, concurrency: 1)
    run_names = Enum.map(run_only.defs, & &1.name)
    assert "policy" in run_names
    refute "reward" in run_names
    refute "stepModel" in run_names
    assert {:error, :only, msg} = Muro.Mutate.report(@vacuity, only: ["stepModel"])
    assert msg =~ "stepModel is not a run definition"

    # Evidence mode selects model/specification evidence defs in the entry file.
    {:ok, report} = Muro.Mutate.report(@vacuity, evidence: true, concurrency: 1)
    assert Enum.map(report.defs, & &1.name) == ["reward", "stepModel"]
    refute report.truncation.truncated
    assert report.summary.timeout == 0

    reward_thm = Enum.find(report.theorems, &(&1.def == "reward"))
    assert reward_thm.mode == :evidence
    assert Enum.map(reward_thm.broken_directly, & &1.name) == ["meaningful-reward-active"]
    assert reward_thm.broken_via == []
    assert Enum.map(reward_thm.surviving_theorems, & &1.name) == ["vacuous-nonneg"]
    assert reward_thm.uncertain_theorems == []

    # Numeric literal perturbation runs on reward literals (10, 20).
    assert Enum.any?(
             report.mutants,
             &(&1.def == "reward" and &1.operator == "perturb_num" and &1.before == "20" and
                 &1.after == "19" and &1.outcome == "killed")
           )

    step_thm = Enum.find(report.theorems, &(&1.def == "stepModel"))
    assert step_thm.mode == :evidence
    assert Enum.map(step_thm.broken_directly, & &1.name) == ["meaningful-step-go"]

    assert [%{name: "meaningful-via-lemma", via: ["meaningful-step-go"]}] =
             Enum.map(step_thm.broken_via, &Map.take(&1, [:name, :via]))

    assert Enum.map(step_thm.surviving_theorems, & &1.name) == ["vacuous-refl"]
    # Incremental re-check excludes unrelated theorems.
    step_def = Enum.find(report.defs, &(&1.name == "stepModel"))
    refute "unrelated-policy" in step_def.evidence_names

    # All four requested operator families produce mutants on the fixture.
    ops = report.mutants |> Enum.map(& &1.operator) |> MapSet.new()
    assert "swap_arms" in ops
    assert "replace_ctor" in ops
    assert "perturb_num" in ops
    assert "redirect_target" in ops

    text = Muro.Mutate.render(report)
    assert text =~ "reward (evidence): re-checked 2 of"
    assert text =~ "theorems broken directly (1): meaningful-reward-active"
    assert text =~ "theorems still checking (1, potential vacuity): vacuous-nonneg"
    assert text =~ "stepModel (evidence): re-checked 3 of"

    assert text =~
             "theorems broken transitively (1): meaningful-via-lemma (via meaningful-step-go"

    assert text =~ "theorems still checking (1, potential vacuity): vacuous-refl"

    json = Muro.Mutate.render_json(report)
    decoded = JSON.decode!(json)
    assert decoded["truncation"]["truncated"] == false
    assert decoded["summary"]["timeout"] == 0
    assert Enum.map(decoded["defs"], & &1["name"]) == ["reward", "stepModel"]
    step_json = Enum.find(decoded["defs"], &(&1["name"] == "stepModel"))
    assert Enum.map(step_json["broken_directly"], & &1["name"]) == ["meaningful-step-go"]
    assert Enum.map(step_json["broken_via"], & &1["name"]) == ["meaningful-via-lemma"]
    assert Enum.map(step_json["surviving_theorems"], & &1["name"]) == ["vacuous-refl"]
  end

  test "evidence mode --only accepts run and model evidence defs and rejects proofs" do
    {:ok, both} =
      Muro.Mutate.report(@vacuity,
        evidence: true,
        only: ["policy", "stepModel"],
        max_mutants: 10,
        concurrency: 1
      )

    assert Enum.map(both.defs, & &1.name) == ["policy", "stepModel"]

    assert {:error, :only, msg} =
             Muro.Mutate.report(@vacuity, evidence: true, only: ["meaningful-step-go"])

    assert msg =~ "theorem/proof"

    assert {:error, :only, msg2} =
             Muro.Mutate.report(@vacuity, evidence: true, only: ["missing"])

    assert msg2 =~ "not a run or model evidence definition"
  end

  test "redirect_target handles pair transitions, unfold coalgebras, and Stream model evidence" do
    path =
      write!("transitions.muro", """
      data Mode : Type where
        s0 : Mode
        s1 : Mode

      data Act : Type where
        go : Act
        hold : Act

      def nextMode : run Π (m : Mode) → Π (a : Act) → Mode :=
        λ (m : Mode) → λ (a : Act) →
          match m motive (λ _ → Mode)
            | s0 => (match a motive (λ _ → Mode) | go => s1 | hold => s0)
            | s1 => s1

      def stepPair : run Π (+ m : Mode) → Π (a : Act) → Mode × Nat :=
        λ (+ m : Mode) → λ (a : Act) → (nextMode m a, 5)

      def trace : evidence Π (+ m : Mode) → Stream Nat :=
        λ (+ m : Mode) → unfold m (λ (+ x : Mode) → (1, nextMode x go))

      def stepPair-moves : evidence {fst (stepPair s0 go) ≡ s1 : Mode} := refl
      def trace-second : evidence {head (tail (trace s0)) ≡ 1 : Nat} := refl
      """)

    {:ok, pair_rep} =
      Muro.Mutate.report(path, evidence: true, only: ["stepPair"], concurrency: 1)

    assert Enum.any?(
             pair_rep.mutants,
             &(&1.operator == "redirect_target" and &1.before == "nextMode m a" and
                 &1.after == "m" and
                 &1.outcome == "killed")
           )

    assert Enum.any?(
             pair_rep.mutants,
             &(&1.operator == "perturb_num" and &1.before == "5" and &1.outcome == "surviving")
           )

    # Stream Nat evidence def is recognized as a model, not a theorem.
    {:ok, stream_rep} = Muro.Mutate.report(path, evidence: true, concurrency: 1)
    assert Enum.map(stream_rep.defs, & &1.name) == ["trace"]

    assert Enum.any?(
             stream_rep.mutants,
             &(&1.def == "trace" and &1.operator == "redirect_target" and
                 &1.before == "nextMode x go" and &1.after == "x")
           )
  end

  test "invalid mutants and timeouts are distinguished from genuine kills and vacuous survivors" do
    # 1. Invalid (discarded) mutants never count as theorem kills or vacuity proof.
    bad_only =
      write!("invalid_only.muro", """
      data Box : Type where
        wrap : Nat → Box
        emptyBox : Box

      def unwrap : evidence Π (b : Box) → Nat :=
        λ (b : Box) →
          match b motive (λ _ → Nat)
            | wrap n => n
            | emptyBox => 0

      def unwrap-ok : evidence {unwrap (wrap (suc 0)) ≡ suc 0 : Nat} := refl
      """)

    {:ok, inv_rep} =
      Muro.Mutate.report(bad_only, evidence: true, only: ["unwrap"], concurrency: 1)

    assert Enum.any?(inv_rep.mutants, &(&1.outcome == "discarded" and &1.discard == :type))
    [unwrap_thm] = inv_rep.theorems
    assert unwrap_thm.invalid_mutants >= 1
    assert unwrap_thm.invalid_type >= 1
    assert Enum.map(unwrap_thm.broken_directly, & &1.name) == ["unwrap-ok"]

    # When only invalid mutants run, the theorem is untested (neither broken nor surviving).
    {:ok, only_discarded} =
      Muro.Mutate.report(bad_only,
        evidence: true,
        only: ["unwrap"],
        max_mutants_per_def: 1,
        concurrency: 1
      )

    assert [%{outcome: "discarded", discard: :type}] = only_discarded.mutants
    [untested_thm] = only_discarded.theorems
    assert untested_thm.broken_directly == []
    assert untested_thm.surviving_theorems == []
    assert Enum.map(untested_thm.untested_theorems, & &1.name) == ["unwrap-ok"]

    # 2. Timeouts are classified as timeout, not killed and not surviving.
    slow =
      write!("slow_timeout.muro", """
      data Tag : Type where
        tok : Tag

      def expSlow : evidence Π (_ : Tag) → Π (n : Nat) → Nat :=
        λ (_ : Tag) → λ (n : Nat) →
          match n motive (λ _ → Nat)
            | 0 => 0
            | suc m => plus (expSlow tok m) (expSlow tok m)

      def fastId : evidence Π (_ : Tag) → Π (n : Nat) → Nat :=
        λ (_ : Tag) → λ (n : Nat) → n

      def model : evidence Π (t : Tag) → Π (n : Nat) → Nat :=
        λ (t : Tag) → λ (n : Nat) → fastId t n

      def model-ok : evidence {model tok 22 ≡ 22 : Nat} := refl
      """)

    {:ok, to_rep} =
      Muro.Mutate.report(slow,
        evidence: true,
        only: ["model"],
        fuel: 50_000_000,
        timeout_ms: 5,
        concurrency: 1
      )

    slow_mut =
      Enum.find(to_rep.mutants, &(&1.operator == "replace_call" and &1.after == "expSlow t n"))

    assert slow_mut.outcome == "timeout"
    assert slow_mut.killed_by == []
    assert to_rep.summary.timeout >= 1

    text = Muro.Mutate.render(to_rep)
    assert text =~ "timeout: #{to_rep.summary.timeout}"

    # When only the equivalent/timed-out mutants run, the theorem is uncertain
    # (neither broken nor surviving).
    {:ok, only_to} =
      Muro.Mutate.report(slow,
        evidence: true,
        only: ["model"],
        max_mutants: 2,
        fuel: 50_000_000,
        timeout_ms: 5,
        concurrency: 1
      )

    assert Enum.any?(only_to.mutants, &(&1.outcome == "timeout"))
    refute Enum.any?(only_to.mutants, &(&1.outcome == "killed"))
    [unc_thm] = only_to.theorems
    assert unc_thm.broken_directly == []
    assert unc_thm.surviving_theorems == []
    assert Enum.map(unc_thm.uncertain_theorems, & &1.name) == ["model-ok"]
  end

  test "per-run mutation cap truncates deterministically and reports truncation in text and JSON" do
    {:ok, one} =
      Muro.Mutate.report(@vacuity,
        evidence: true,
        max_mutants: 4,
        concurrency: 1
      )

    {:ok, wide} =
      Muro.Mutate.report(@vacuity,
        evidence: true,
        max_mutants: 4,
        concurrency: System.schedulers_online()
      )

    assert length(one.mutants) == 4
    assert one.truncation.truncated == true
    assert one.truncation.selected_candidates == 4
    assert one.truncation.total_candidates > 4
    assert one.truncation.max_mutants == 4

    # Round-robin across the two entry-file model defs gives 2 each.
    counts = Enum.frequencies_by(one.mutants, & &1.def)
    assert counts == %{"reward" => 2, "stepModel" => 2}

    assert Muro.Mutate.render(one) == Muro.Mutate.render(wide)
    assert Muro.Mutate.render_json(one) == Muro.Mutate.render_json(wide)

    text = Muro.Mutate.render(one)
    assert text =~ "truncated: selected 4 of #{one.truncation.total_candidates} candidates"
    assert text =~ "--max-mutants 4"
    assert text =~ "deterministic selection"

    decoded = JSON.decode!(Muro.Mutate.render_json(one))
    assert decoded["truncation"]["truncated"] == true
    assert decoded["truncation"]["selected_candidates"] == 4
    assert decoded["truncation"]["max_mutants"] == 4
  end

  test "CLI rejects invalid --max-mutants and --timeout-ms values" do
    assert_raise Mix.Error, ~r/--max-mutants must be a non-negative integer/, fn ->
      Mix.Tasks.Muro.Mutate.run(["--max-mutants", "-1", @half])
    end

    assert_raise Mix.Error, ~r/--timeout-ms must be a positive integer/, fn ->
      Mix.Tasks.Muro.Mutate.run(["--timeout-ms", "0", @half])
    end
  end
end
