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

  test "caps above 512, single-site matches below caps, and exact total_candidates are preserved" do
    # 1. No hidden 512 ceiling: a 25-arm match (> 1,000 candidates) with
    # --max-mutants-per-def 600 --max-mutants 1000 selects 600 and reports
    # truncation with the real total > 1,000.
    ctors25 = Enum.map_join(0..24, "\n", fn i -> "  c#{i} : C25" end)

    arms25 =
      Enum.map_join(0..24, "\n", fn i ->
        "      | c#{i} => c#{rem(i + 1, 25)}"
      end)

    rot25 =
      write!("rot25.muro", """
      data C25 : Type where
      #{ctors25}

      def rot25 : evidence Π (x : C25) → C25 :=
        λ (x : C25) →
          match x motive (λ _ → C25)
      #{arms25}

      def rot25-0 : evidence {rot25 c0 ≡ c1 : C25} := refl
      """)

    {:ok, big} =
      Muro.Mutate.report(rot25,
        evidence: true,
        max_mutants_per_def: 600,
        max_mutants: 1000,
        concurrency: 2
      )

    assert length(big.mutants) == 600
    assert big.truncation.truncated == true
    assert big.truncation.selected_candidates == 600
    assert big.truncation.total_candidates == 925

    # 2. No hidden site_cap dropping candidates below user caps: a 12-arm match
    # with 89 total candidates (66 swap_arms sharing one span) under default
    # --evidence caps (100 / 200) keeps all 89 candidates and reports truncated: false.
    ctors12 = Enum.map_join(0..11, "\n", fn i -> "  k#{i} : Nat → T12" end)

    arms12 =
      Enum.map_join(0..11, "\n", fn i ->
        if i == 0 do
          "      | k0 x0 => x0"
        else
          "      | k#{i} x#{i} => suc x#{i}"
        end
      end)

    f12 =
      write!("f12.muro", """
      data T12 : Type where
      #{ctors12}

      def f12 : evidence Π (t : T12) → Nat :=
        λ (t : T12) →
          match t motive (λ _ → Nat)
      #{arms12}

      def f12-ok : evidence {f12 (k11 0) ≡ 1 : Nat} := refl
      """)

    {:ok, rep12} = Muro.Mutate.report(f12, evidence: true, concurrency: 2)
    assert rep12.truncation.truncated == false
    assert rep12.truncation.total_candidates == 89
    assert rep12.truncation.selected_candidates == 89
    assert Enum.count(rep12.mutants, &(&1.operator == "swap_arms")) == 66
    [f12_thm] = rep12.theorems
    assert Enum.map(f12_thm.broken_directly, & &1.name) == ["f12-ok"]
    refute Muro.Mutate.render(rep12) =~ "truncated:"

    # 3. --max-mutants-per-def 0 in --evidence mode reports the true candidate total.
    {:ok, ev_zero} =
      Muro.Mutate.report(@vacuity, evidence: true, max_mutants_per_def: 0, concurrency: 1)

    assert ev_zero.mutants == []
    assert ev_zero.truncation.truncated == true
    assert ev_zero.truncation.selected_candidates == 0
    assert ev_zero.truncation.total_candidates == 40

    assert Enum.map(ev_zero.truncation.by_def, &{&1.def, &1.total, &1.selected}) == [
             {"reward", 17, 0},
             {"stepModel", 23, 0}
           ]

    assert Muro.Mutate.render(ev_zero) =~ "truncated: selected 0 of 40 candidates"

    # 4. Default run mode keeps main's exact text and JSON output with no truncated: line.
    {:ok, run_cap1} =
      Muro.Mutate.report(@half, only: ["half"], max_mutants_per_def: 1, concurrency: 1)

    refute Muro.Mutate.render(run_cap1) =~ "truncated:"
    refute Map.has_key?(run_cap1, :truncation)
    refute Map.has_key?(run_cap1.summary, :timeout)

    {:ok, run_cap0} =
      Muro.Mutate.report(@half, only: ["half"], max_mutants_per_def: 0, concurrency: 1)

    refute Muro.Mutate.render(run_cap0) =~ "truncated:"
    refute Map.has_key?(run_cap0, :truncation)
  end

  test "perturb_num is gated on --evidence and covers Nat, non-result 0, words, I64, and F32" do
    path =
      write!("num_literals.muro", """
      def five : run Nat := 5
      def addZero : run Π (n : Nat) → Nat := λ (n : Nat) → plus 0 n
      def wfive : run U32 := toU32 5
      def bfive : run U8 := toU8 5
      def ineg5 : run I64 := toI64 18446744073709551611
      def fval : run F32 := f32 2.5

      def five-ok : evidence {five ≡ 5 : Nat} := refl
      def addZero-ok : evidence {addZero 3 ≡ 3 : Nat} := refl
      def wfive-ok : evidence {wfive ≡ toU32 5 : U32} := refl
      def bfive-ok : evidence {bfive ≡ toU8 5 : U8} := refl
      def ineg5-ok : evidence {ineg5 ≡ toI64 18446744073709551611 : I64} := refl
      """)

    # Default run mode must NOT run perturb_num or print a perturb_num operator line.
    {:ok, run_only} =
      Muro.Mutate.report(path, only: ["five", "wfive", "bfive", "ineg5", "fval"], concurrency: 1)

    assert run_only.mutants == []
    run_text = Muro.Mutate.render(run_only)
    refute run_text =~ "perturb_num:"
    refute run_text =~ "redirect_target:"
    run_json = JSON.decode!(Muro.Mutate.render_json(run_only))
    assert MapSet.new(Map.keys(run_json)) == MapSet.new(["book", "version", "summary", "mutants"])

    # With --evidence, perturb_num fires on Nat, non-result 0, words, and F32.
    {:ok, ev_rep} =
      Muro.Mutate.report(path,
        evidence: true,
        only: ["five", "addZero", "wfive", "bfive", "ineg5", "fval"],
        concurrency: 1
      )

    five_muts = Enum.filter(ev_rep.mutants, &(&1.def == "five"))
    assert Enum.all?(five_muts, &(&1.operator == "perturb_num" and &1.outcome == "killed"))
    assert Enum.map(five_muts, & &1.after) == ["4", "6", "0"]

    assert Enum.any?(
             ev_rep.mutants,
             &(&1.def == "addZero" and &1.operator == "perturb_num" and &1.before == "0" and
                 &1.after == "1" and &1.outcome == "killed")
           )

    wfive_muts =
      Enum.filter(ev_rep.mutants, &(&1.def == "wfive" and &1.operator == "perturb_num"))

    assert Enum.map(wfive_muts, & &1.after) == ["4", "6", "0"]
    assert Enum.all?(wfive_muts, &(&1.outcome == "killed"))

    bfive_muts =
      Enum.filter(ev_rep.mutants, &(&1.def == "bfive" and &1.operator == "perturb_num"))

    assert Enum.map(bfive_muts, & &1.after) == ["4", "6", "0"]
    assert Enum.all?(bfive_muts, &(&1.outcome == "killed"))

    ineg5_muts =
      Enum.filter(ev_rep.mutants, &(&1.def == "ineg5" and &1.operator == "perturb_num"))

    assert Enum.map(ineg5_muts, & &1.after) == [
             "18446744073709551610",
             "18446744073709551612",
             "0"
           ]

    assert Enum.all?(ineg5_muts, &(&1.outcome == "killed"))

    fval_muts = Enum.filter(ev_rep.mutants, &(&1.def == "fval" and &1.operator == "perturb_num"))
    assert length(fval_muts) == 2

    # Signed two's-complement I64 literals perturb both z - 1 and z + 1 within signed bounds.
    neg5 = Muro.Word.residue(:i64, -5)

    assert Muro.Mutate.word_lit_perturbations(:i64, neg5) == [
             Muro.Word.lit(:i64, -6),
             Muro.Word.lit(:i64, -4),
             Muro.Word.lit(:i64, 0)
           ]

    neg1 = Muro.Word.residue(:i64, -1)

    assert Muro.Mutate.word_lit_perturbations(:i64, neg1) == [
             Muro.Word.lit(:i64, -2),
             Muro.Word.lit(:i64, 0)
           ]

    assert Muro.Mutate.word_lit_perturbations(:i64, 0) == [
             Muro.Word.lit(:i64, -1),
             Muro.Word.lit(:i64, 1)
           ]

    i64_min = -9_223_372_036_854_775_808
    i64_max = 9_223_372_036_854_775_807

    assert Muro.Mutate.word_lit_perturbations(:i64, Muro.Word.residue(:i64, i64_min)) == [
             Muro.Word.lit(:i64, i64_min + 1),
             Muro.Word.lit(:i64, 0)
           ]

    assert Muro.Mutate.word_lit_perturbations(:i64, i64_max) == [
             Muro.Word.lit(:i64, i64_max - 1),
             Muro.Word.lit(:i64, 0)
           ]

    assert Muro.Mutate.word_lit_perturbations(:u8, 255) == [
             {:word, {:lit, :u8, 254}, []},
             {:word, {:lit, :u8, 0}, []}
           ]
  end

  test "model vs theorem classification handles transitive prop data, wrappers, indexed predicates, and match-indexed value data" do
    path =
      write!("classify_models.muro", """
      import "std:bool.muro"

      data EqBox : Type where
        mkEq : {0 ≡ 0 : Nat} → EqBox

      data OuterProp : Type where
        mkOuter : EqBox → OuterProp

      data Either (A : Type) (B : Type) : Type where
        left : A → Either A B
        right : B → Either A B

      data Even : Nat → Type where
        ez : Even 0
        es : Π (n : Nat) → Even n → Even (suc (suc n))

      data Fin : Nat → Type where
        fzero : Π (n : Nat) → Fin (suc n)
        fsuc : Π (n : Nat) → Fin n → Fin (suc n)

      data Cell : Nat → Nat → Type where
        cell : Π (w : Nat) → Π (q : Nat) → Fin q → Fin w → Cell w q

      data Vec (A : Type) : Nat → Type where
        vnil : Vec A 0
        vcons : Π (n : Nat) → A → Vec A n → Vec A (suc n)

      def modelVal : evidence Nat := 0
      def even-thm : evidence Even modelVal := ez
      def outer-thm : evidence OuterProp := mkOuter (mkEq refl)
      def either-prop-thm : evidence Either EqBox EqBox := left (mkEq refl)

      def either-val-model : evidence Either Nat Bool := left 5
      def fin-model : evidence Fin 2 := fzero 1
      def cell-model : evidence Cell 2 2 := cell 2 2 (fzero 1) (fzero 1)

      def match-vec-model : evidence Π (b : Bool) → Vec Nat (match b motive (λ _ → Nat) | true => 1 | false => 0) :=
        λ (b : Bool) →
          match b motive (λ (x : Bool) → Vec Nat (match x motive (λ _ → Nat) | true => 1 | false => 0))
            | true => vcons 0 1 vnil
            | false => vnil
      """)

    {:ok, rep} = Muro.Mutate.report(path, evidence: true, concurrency: 1)

    assert Enum.map(rep.defs, & &1.name) == [
             "modelVal",
             "either-val-model",
             "fin-model",
             "cell-model",
             "match-vec-model"
           ]

    model_val_thm = Enum.find(rep.theorems, &(&1.def == "modelVal"))
    assert model_val_thm.theorems_rechecked == 1
    assert model_val_thm.killed_mutants >= 1
    assert Enum.map(model_val_thm.broken_directly, & &1.name) == ["even-thm"]

    for thm_name <- ["even-thm", "outer-thm", "either-prop-thm"] do
      assert {:error, :only, msg} =
               Muro.Mutate.report(path, evidence: true, only: [thm_name], concurrency: 1)

      assert msg =~ "theorem/proof"
    end

    {:ok, vec_only} =
      Muro.Mutate.report(path, evidence: true, only: ["match-vec-model"], concurrency: 1)

    assert Enum.map(vec_only.defs, & &1.name) == ["match-vec-model"]
    assert vec_only.mutants != []
  end

  test "open_pi expands simple, chained, and parameterized spec Pi type aliases" do
    path =
      write!("pi_aliases.muro", """
      data Mode : Type where
        ready : Mode
        fault : Mode

      def StepFn : spec Type := Π (m : Mode) → Mode
      def StepFn2 : spec Type := StepFn
      def Endo : spec Π (A : Type) → Type := λ (A : Type) → Π (x : A) → A

      def helper : evidence Π (m : Mode) → Mode := λ (m : Mode) → fault

      def directBody : evidence Π (m : Mode) → Mode := λ (m : Mode) → ready
      def aliasBody : evidence StepFn := λ (m : Mode) → ready
      def chainedBody : evidence StepFn2 := λ (m : Mode) → ready
      def paramAliasBody : evidence Endo Mode := λ (m : Mode) → ready
      def aliasCall : evidence StepFn := λ (m : Mode) → helper m
      """)

    {:ok, rep} = Muro.Mutate.report(path, evidence: true, concurrency: 1)

    for name <- ["directBody", "aliasBody", "chainedBody", "paramAliasBody"] do
      muts = Enum.filter(rep.mutants, &(&1.def == name and &1.operator == "replace_ctor"))
      assert Enum.map(muts, &{&1.before, &1.after}) == [{"ready", "fault"}]
    end

    assert Enum.any?(
             rep.mutants,
             &(&1.def == "aliasCall" and &1.operator == "redirect_target" and
                 &1.before == "helper m" and &1.after == "m")
           )
  end

  test "judge_all invokes on_mutant lazily as each mutant completes" do
    path =
      write!("streaming_progress.muro", """
      data Tag : Type where
        tok : Tag

      def expSlow : evidence Π (_ : Tag) → Π (n : Nat) → Nat :=
        λ (_ : Tag) → λ (n : Nat) →
          match n motive (λ _ → Nat)
            | 0 => 0
            | suc m => plus (expSlow tok m) (expSlow tok m)

      def fastId : evidence Π (_ : Tag) → Π (n : Nat) → Nat :=
        λ (_ : Tag) → λ (n : Nat) → n

      def fastFirst : evidence Nat := 5

      def slowSecond : evidence Π (t : Tag) → Π (n : Nat) → Nat :=
        λ (t : Tag) → λ (n : Nat) → fastId t n

      def fast-ok : evidence {fastFirst ≡ 5 : Nat} := refl
      def slow-ok : evidence {slowSecond tok 23 ≡ 23 : Nat} := refl
      """)

    parent = self()

    {:ok, rep} =
      Muro.Mutate.report(path,
        evidence: true,
        only: ["fastFirst", "slowSecond"],
        fuel: 50_000_000,
        timeout_ms: 250,
        concurrency: 2,
        on_mutant: fn m ->
          send(parent, {:seen, m.id, m.outcome, System.monotonic_time(:millisecond)})
        end
      )

    events =
      Enum.map(rep.mutants, fn _ ->
        assert_receive {:seen, id, outcome, ts}, 1_000
        {id, outcome, ts}
      end)

    {_, _, first_ts} = Enum.find(events, fn {id, _, _} -> id == "fastFirst#1" end)
    {_, _, timeout_ts} = Enum.find(events, fn {_, outcome, _} -> outcome == "timeout" end)

    assert timeout_ts - first_ts >= 100
  end

  test "extended JSON includes summary.timeout when --max-mutants or --timeout-ms is set without --evidence" do
    {:ok, cap_rep} =
      Muro.Mutate.report(@half, only: ["half"], max_mutants: 5, concurrency: 1)

    cap_json = JSON.decode!(Muro.Mutate.render_json(cap_rep))
    assert cap_json["summary"]["timeout"] == 0
    assert cap_json["truncation"]["truncated"] == true
    assert cap_json["truncation"]["total_candidates"] == 17
    assert cap_json["truncation"]["selected_candidates"] == 5
    assert cap_json["truncation"]["max_mutants"] == 5
    assert Enum.map(cap_json["defs"], & &1["name"]) == ["half"]

    assert Enum.any?(
             cap_json["mutants"],
             &(&1["outcome"] == "discarded" and &1["discard_reason"] in ["type", "termination"])
           )

    cap_text = Muro.Mutate.render(cap_rep)
    assert cap_text =~ "truncated: selected 5 of 17 candidates"
    assert cap_text =~ "timeout: 0"

    {:ok, to_rep} =
      Muro.Mutate.report(@half, only: ["half"], timeout_ms: 5_000, concurrency: 1)

    to_json = JSON.decode!(Muro.Mutate.render_json(to_rep))
    assert to_json["summary"]["timeout"] == 0
    assert to_json["truncation"]["truncated"] == false
    assert to_json["truncation"]["total_candidates"] == 17
    assert to_json["truncation"]["selected_candidates"] == 17
    assert to_json["truncation"]["max_mutants"] == nil
  end

  test "stratification preserves operator and location diversity under both --max-mutants-per-def and --max-mutants" do
    path =
      write!("stratify.muro", """
      data Four : Type where
        f0 : Four
        f1 : Four
        f2 : Four
        f3 : Four

      def modelA : evidence Π (x : Four) → Nat :=
        λ (x : Four) →
          match x motive (λ _ → Nat)
            | f0 => 10
            | f1 => 20
            | f2 => 30
            | f3 => 0

      def modelB : evidence Π (x : Four) → Nat :=
        λ (x : Four) →
          match x motive (λ _ → Nat)
            | f0 => 1
            | f1 => 2
            | f2 => 3
            | f3 => 4
      """)

    # 1. Two-level stratification under --max-mutants-per-def interleaves operators
    # and distinct locations within an operator, then restores enumeration order.
    {:ok, per_def} =
      Muro.Mutate.report(path,
        evidence: true,
        only: ["modelA"],
        max_mutants_per_def: 8,
        max_mutants: 100,
        concurrency: 1
      )

    assert length(per_def.mutants) == 8
    per_def_ops = per_def.mutants |> Enum.map(& &1.operator) |> MapSet.new()
    assert "swap_arms" in per_def_ops
    assert "replace_ctor" in per_def_ops
    assert "replace_var" in per_def_ops
    assert "perturb_num" in per_def_ops
    assert "redirect_target" in per_def_ops

    # Distinct locations within perturb_num are interleaved (10 at line 10 and 20 at line 11).
    pnum_locs =
      per_def.mutants
      |> Enum.filter(&(&1.operator == "perturb_num"))
      |> Enum.map(& &1.location)
      |> Enum.uniq()

    assert length(pnum_locs) >= 2

    # 2. Stratification also applies after --max-mutants reduces a definition's
    # quota below --max-mutants-per-def (100).
    {:ok, per_run} =
      Muro.Mutate.report(path,
        evidence: true,
        max_mutants: 8,
        max_mutants_per_def: 100,
        concurrency: 1
      )

    a_muts = Enum.filter(per_run.mutants, &(&1.def == "modelA"))
    assert length(a_muts) == 4
    a_ops = a_muts |> Enum.map(& &1.operator) |> Enum.uniq()
    assert length(a_ops) == 4
  end

  test "mutually recursive theorems inherit transitive upstream breaks via fixed-point closure" do
    path =
      write!("mutual_upstreams.muro", """
      def m : evidence Nat := 0

      def base-lemma : evidence {m ≡ 0 : Nat} := refl

      def thmA : evidence Π (n : Nat) → Π (_ : {m ≡ 0 : Nat}) → {m ≡ 0 : Nat} :=
        λ (n : Nat) → λ (h : {m ≡ 0 : Nat}) →
          match n motive (λ _ → {m ≡ 0 : Nat})
            | 0 => h
            | suc k => thmB k h

      def thmB : evidence Π (n : Nat) → Π (_ : {m ≡ 0 : Nat}) → {m ≡ 0 : Nat} :=
        λ (n : Nat) → λ (h : {m ≡ 0 : Nat}) →
          match n motive (λ _ → {m ≡ 0 : Nat})
            | 0 => base-lemma
            | suc k => thmA k h
      """)

    {:ok, rep} = Muro.Mutate.report(path, evidence: true, only: ["m"], concurrency: 1)
    [thm] = rep.theorems

    assert Enum.map(thm.broken_directly, & &1.name) == ["base-lemma"]

    assert Enum.map(thm.broken_via, &{&1.name, &1.via}) == [
             {"thmA", ["base-lemma"]},
             {"thmB", ["base-lemma"]}
           ]

    assert thm.surviving_theorems == []
  end

  test "replace_ctor descends into pair results and nested constructor arguments and deduplicates bodies under --evidence" do
    path =
      write!("nested_ctor_dedup.muro", """
      data Mode : Type where
        ready : Mode
        active : Mode
        fault : Mode

      data Wrap : Type where
        wrap : Mode → Wrap

      data Flag : Type where
        f0 : Flag
        f1 : Flag

      def pairRes : evidence Mode × Flag := (ready, f0)
      def wrapRes : evidence Wrap := wrap ready

      def twoArm : evidence Π (f : Flag) → Mode :=
        λ (f : Flag) →
          match f motive (λ _ → Mode)
            | f0 => ready
            | f1 => fault
      """)

    {:ok, rep} = Muro.Mutate.report(path, evidence: true, concurrency: 1)

    pair_ctors =
      Enum.filter(rep.mutants, &(&1.def == "pairRes" and &1.operator == "replace_ctor"))

    assert {"ready", "active"} in Enum.map(pair_ctors, &{&1.before, &1.after})
    assert {"f0", "f1"} in Enum.map(pair_ctors, &{&1.before, &1.after})

    wrap_ctors =
      Enum.filter(rep.mutants, &(&1.def == "wrapRes" and &1.operator == "replace_ctor"))

    assert Enum.map(wrap_ctors, &{&1.before, &1.after}) == [
             {"ready", "active"},
             {"ready", "fault"}
           ]

    # On twoArm, both redirect_target (f0 => fault) and replace_ctor (ready => fault)
    # would produce the identical mutated body; deduplication keeps only one.
    two_arm_f0_to_fault =
      Enum.filter(
        rep.mutants,
        &(&1.def == "twoArm" and &1.before == "ready" and &1.after == "fault")
      )

    assert length(two_arm_f0_to_fault) == 1
  end

  test "evidence mode skips axioms and unsupplied params of value type, and classifies out_of_fuel as uncertain" do
    # 1. Axioms of value type are skipped and refused by --only.
    ax_path =
      write!("axiom_model.muro", """
      axiom axVal : evidence Nat
      def model : evidence Nat := 5
      def model-ok : evidence {model ≡ 5 : Nat} := refl
      """)

    {:ok, ax_rep} = Muro.Mutate.report(ax_path, evidence: true, concurrency: 1)
    assert Enum.map(ax_rep.defs, & &1.name) == ["model"]

    assert {:error, :only, msg} =
             Muro.Mutate.report(ax_path, evidence: true, only: ["axVal"], concurrency: 1)

    assert msg =~ "not a run or model evidence definition"

    # 2. An unsupplied param of value type is refused as an unchecked book, while
    # a library's supplied param + imported model def is skipped from default entry-file targets.
    dir = Path.join(System.tmp_dir!(), "muro_param_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)

    lib_path = Path.join(dir, "lib.muro")

    File.write!(lib_path, """
    param pVal : evidence Nat
    def libModel : evidence Nat := 7
    """)

    assert {:error, :book, pmsg} = Muro.Mutate.report(lib_path, evidence: true, concurrency: 1)
    assert pmsg =~ "param pVal"

    entry_path = Path.join(dir, "entry.muro")

    File.write!(entry_path, """
    def pVal : evidence Nat := 5
    import "lib.muro"
    def entryModel : evidence Nat := 3
    """)

    {:ok, entry_rep} = Muro.Mutate.report(entry_path, evidence: true, concurrency: 1)
    assert Enum.map(entry_rep.defs, & &1.name) == ["pVal", "entryModel"]

    # 3. out_of_fuel marks dependent theorems as uncertain_theorems, never broken or surviving.
    oof_single =
      write!("ev_oof_single.muro", """
      data UnitTag : Type where
        ut : UnitTag

      def dear : evidence Π (_ : UnitTag) → Π (n : Nat) → Nat :=
        λ (_ : UnitTag) → λ (n : Nat) →
          match n motive (λ _ → Nat)
            | 0 => 0
            | suc np => suc(dear ut np)

      def cheap : evidence Π (_ : UnitTag) → Π (n : Nat) → Nat :=
        λ (_ : UnitTag) → λ (n : Nat) → n

      def use : evidence Π (t : UnitTag) → Π (n : Nat) → Nat :=
        λ (t : UnitTag) → λ (n : Nat) → cheap t n

      def use-ok : evidence {use ut #{numeral(40)} ≡ #{numeral(40)} : Nat} := refl
      """)

    {:ok, unc_rep} =
      Muro.Mutate.report(oof_single,
        evidence: true,
        only: ["use"],
        fuel: 30,
        max_mutants: 2,
        concurrency: 1
      )

    assert Enum.any?(unc_rep.mutants, &(&1.outcome == "out_of_fuel"))
    refute Enum.any?(unc_rep.mutants, &(&1.outcome == "killed"))
    [unc_thm] = unc_rep.theorems
    assert unc_thm.broken_directly == []
    assert unc_thm.surviving_theorems == []
    assert Enum.map(unc_thm.uncertain_theorems, & &1.name) == ["use-ok"]
    assert Muro.Mutate.render(unc_rep) =~ "theorems uncertain (1): use-ok"
  end
end
