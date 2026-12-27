defmodule Muro.ContractTest do
  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  alias Muro.{Check, Contract, Parser}
  alias Muro.Family.Graph

  @moduletag timeout: 120_000

  setup do
    on_exit(&purge/0)
    :ok
  end

  test "a contract entry and the redelivery mark parse, and the words stay names" do
    assert {:ok, book} =
             Parser.parse("""
             family slots : wire per key of Event may redeliver
               init never held
             contract slots : idempotent init
             contract other : idempotent init skip
             contract slots : in order
             contract slots : dense skip
             temporal plain : slots := always true
             temporal waived : slots := always true relies idempotent init
             temporal ordered : slots := always true relies in order
             temporal packed : slots := always true relies dense
             def contract : run Nat := 0
             def may : run Π (n : Nat) → Nat := λ (n : Nat) → n
             def redeliver : run Nat := 0
             def app : run Nat := may redeliver
             def idempotent : run Nat := 0
             def relies : run Nat := 0
             def skip : run Nat := 0
             def init : run Nat := 0
             def dense : run Nat := 0
             def dedupe : run Nat := 0
             def in : run Nat := 0
             def order : run Nat := 0
             data Box : Type where
               contract : Box
             """)

    [slots] = for %{kind: :family} = d <- book, do: d
    assert slots.redeliver == true

    contracts = for %{kind: :contract} = d <- book, do: d

    assert [
             %{family: "slots", entry: :idempotent_init, skip: false},
             %{family: "other", entry: :idempotent_init, skip: true},
             %{family: "slots", entry: :in_order, skip: false},
             %{family: "slots", entry: :dense, skip: true}
           ] = contracts

    by_name = Map.new(for %{name: name} = d <- book, is_binary(name), do: {name, d})
    assert by_name["plain"].relies == nil
    assert by_name["waived"].relies == :idempotent_init
    assert by_name["ordered"].relies == :in_order
    assert by_name["packed"].relies == :dense
    assert by_name["in"].mode == :run
    assert by_name["order"].mode == :run
    assert {:app, {:var, "may"}, {:var, "redeliver"}} = by_name["app"].body
    assert by_name["contract"].mode == :run

    assert check("""
           def contract : run Nat := 0
           def may : run Π (n : Nat) → Nat := λ (n : Nat) → n
           def redeliver : run Nat := 0
           def app : run Nat := may redeliver
           def idempotent : run Nat := 0
           def relies : run Nat := 0
           def skip : run Nat := 0
           def init : run Nat := 0
           def dense : run Nat := 0
           def dedupe : run Nat := 0
           def in : run Nat := 0
           def order : run Nat := 0
           """) == :ok

    [box] = for %{kind: :data, name: "Box"} = d <- book, do: d
    assert Enum.any?(box.ctors, &(&1.name == "contract"))
    refute Enum.any?(book, &(&1[:kind] == :contract and &1[:family] == "Box"))
  end

  test "the closed list refuses a name that is not in this version" do
    assert parse_error("contract slots : dedupe\n") =~ "dedupe is not in this version"
    assert parse_error("contract slots : foo\n") =~ "unknown contract entry foo"
    assert parse_error("contract slots : idempotent\n") =~ "expected init"
    assert parse_error("contract slots : in sideways\n") =~ "unknown contract entry in"

    assert parse_error("contract slots : may redeliver\n") =~
             "may redeliver is a mark on a family, not a contract entry"

    assert parse_error("contract slots : may fail\n") =~
             "may fail is only a mark on a party of a meet"

    for {entry, msg} <- [
          {"dedupe", "dedupe is not in this version"},
          {"foo", "unknown contract entry foo"},
          {"idempotent", "expected init"}
        ] do
      assert parse_error("temporal t : slots := always true relies #{entry}\n") =~ msg
    end

    assert parse_error("temporal t : slots := always true relies may redeliver\n") =~
             "may redeliver is a mark, not a contract a formula relies on"

    assert parse_error("temporal t : slots := always true relies idempotent init skip\n") =~
             "skip is a mark on a contract entry"
  end

  test "may redeliver is only a mark on a family" do
    assert parse_error("may redeliver\n") =~ "may redeliver is only a mark on a family"

    assert parse_error("""
           session ping := send Nat end
           session pong := recv Nat end
           conform a : ping := put 0 done
           conform b : pong := get (n : Nat) done
           meet wire : a with b may redeliver buffer 1
           """) =~ "may redeliver is only a mark on a family"

    assert parse_error(once(" may fail")) =~ "may fail is only a mark on a party of a meet"

    assert parse_error("""
           #{once()}
             may redeliver
           """) =~ "may redeliver is only a mark on a family"

    assert parse_error(once(" may redeliver skip")) =~
             "skip is a mark on a contract entry, not on may redeliver"
  end

  test "a reserved entry is refused by the checker with the same words" do
    decl = %{kind: :contract, family: "slots", entry: :dedupe, skip: false, loc: {1, 1}}
    assert {:error, msg} = Contract.check([], decl)
    assert msg =~ "dedupe is not in this version"
  end

  test "a contract is not an axiom, and a run that reaches one is still refused" do
    assert {:error, msg} =
             check("""
             axiom lem : evidence Nat
             def bad : run internal Nat := lem
             #{slots(contract: :assert)}
             """)

    assert msg =~ "bad: a run depends on lem"
    refute msg =~ "depends on contract"
    assert Check.temporal_lines() == []
    assert Check.axiom_lines() == []
  end

  test "a book with no contract still prints an axiom line and stays silent on contracts" do
    assert check("""
           axiom lem : evidence Nat
           def use : evidence Nat := lem
           #{slots()}
           """) == :ok

    assert Check.axiom_lines() == ["use: depends on lem"]
    assert Check.temporal_lines() == ["family slots: wire per key of Event"]
    refute Enum.any?(Check.temporal_lines(), &String.contains?(&1, "depends on"))
    refute Enum.any?(Check.temporal_lines(), &String.contains?(&1, "redeliver"))
  end

  test "may redeliver is a family line and not a depends line" do
    assert check(slots(redeliver: true)) == :ok
    assert Check.temporal_lines() == ["family slots: wire per key of Event may redeliver"]
    assert Check.axiom_lines() == []
  end

  test "a formula relies on idempotent init only when it says so" do
    src = """
    #{slots(contract: :assert, redeliver: true)}
    temporal plain : slots := forall (k : key). always ((opened k init) or (opened k signal) or true)
    temporal waived : slots := forall (k : key). always ((opened k init) or (opened k signal) or true) relies idempotent init
    """

    assert check(src) == :ok
    assert [family, plain, waived, depends] = Check.temporal_lines()
    assert family == "family slots: wire per key of Event may redeliver"
    assert plain =~ ~r/^temporal plain: holds in (\d+) reachable states, (\d+) transitions$/
    assert waived =~ ~r/^temporal waived: holds in \d+ reachable states, \d+ transitions$/
    assert counts(plain) == counts(waived)
    assert depends == "waived: depends on contract idempotent init"
    refute plain =~ "depends on"
  end

  test "a formula cannot rely on a contract the family does not declare" do
    src = """
    #{slots()}
    temporal bad : slots := always true relies idempotent init
    """

    assert {:error, msg} = no_family_graph(fn -> check(src) end)
    assert msg =~ "bad: assumes contract idempotent init, which slots does not declare"
  end

  test "a formula over a meeting does not rely on a contract" do
    src = """
    #{once()}
    temporal bad : wire := always true relies idempotent init
    """

    assert {:error, msg} = check(src)
    assert msg =~ "bad: a formula over a meeting does not rely on a contract"
  end

  test "the contract has to name a family that can open init" do
    assert {:error, msg} = check("contract slots : idempotent init\n")
    assert msg =~ "unknown family slots"

    assert {:error, msg} =
             check("""
             data Event : Type where
               signal : Event
             session ping := send Nat end
             session pong := recv Nat end
             conform a : ping := put 0 done
             conform b : pong := get (n : Nat) done
             meet wire : a with b buffer 1
             family slots : wire per key of Event
               signal never held
             contract slots : idempotent init
             """)

    assert msg =~ "no constructor init"

    assert {:error, msg} =
             check("""
             #{slots(contract: :assert)}
             contract slots : idempotent init skip
             """)

    assert msg =~ "duplicate contract idempotent init"
    refute msg =~ "1:1: duplicate"
  end

  test "may redeliver widens the family graph and leaves the state count" do
    assert check("""
           #{once()}
           temporal safe : slots := forall (k : key). always ((opened k init) or (not (opened k init)))
           temporal opens : slots := forall (k : key). eventually (opened k init)
           """) == :ok

    [family, safe, opens] = Check.temporal_lines()
    assert family == "family slots: wire per key of Event"
    assert opens =~ "temporal opens: holds in "
    {states, transitions} = counts(safe)

    assert check("""
           #{once(" may redeliver")}
           temporal safe : slots := forall (k : key). always ((opened k init) or (not (opened k init)))
           """) == :ok

    [marked, marked_safe] = Check.temporal_lines()
    assert marked == "family slots: wire per key of Event may redeliver"
    assert {^states, marked_transitions} = counts(marked_safe)
    assert marked_transitions == transitions + states

    assert {:error, msg} =
             check("""
             #{once(" may redeliver")}
             temporal opens : slots := forall (k : key). eventually (opened k init)
             """)

    assert msg =~ "a message is redelivered"
    assert msg =~ "opens:"
  end

  test "the redelivery loop is one self-loop on every reachable state" do
    {:ok, plain} = prepare(once())
    {:ok, marked} = prepare(once(" may redeliver"))

    assert length(plain.states) == length(marked.states)
    assert marked.transitions == plain.transitions + length(marked.states)

    refute Enum.any?(plain.states, fn state ->
             Enum.any?(Graph.edges(plain.g, state), &match?({:redeliver, _}, &1))
           end)

    assert Enum.all?(marked.states, fn state ->
             tags = Graph.edges(marked.g, state)
             Enum.count(tags, &match?({:redeliver, ^state}, &1)) == 1
           end)
  end

  test "no contract emits the same dispatcher, including under may redeliver" do
    plain = emit!(slots())
    marked = emit!(slots(redeliver: true))
    assert plain == marked
    assert IO.iodata_to_binary(Code.format_string!(plain)) =~ fresh_v22_22()
    assert plain =~ "defp fresh(rows, key, index, st) do"
    refute plain =~ "defp fresh(rows, key, index, st, kind) do"
    refute plain =~ ":idempotent_init"
    refute plain =~ "{:contract,"

    {disp, _src} = compile!(slots())
    state = disp.new()
    assert {:open, 0, state} = disp.arrive(state, "a", :init, 0)
    assert {:error, {:duplicate, "a", 0}} = disp.arrive(state, "a", :init, 0)
    assert {:ok, _, done} = disp.resolved(state, 0)
    assert {:error, {:departed, "a", 0}} = disp.arrive(done, "a", :init, 0)
    assert {:ok, floor} = disp.skip_below(disp.new(), 0)
    assert {:error, {:departed, "a", 0}} = disp.arrive(floor, "a", :init, 0)
    assert {:error, {:departed, "a", 0}} = disp.arrive(floor, "a", :signal, 0)

    assert {:error, {1, {:duplicate, "a", 0}}} =
             disp.check_trace([{:arrive, "a", :init, 0}, {:arrive, "a", :init, 0}])

    assert {:error, {2, {:departed, "a", 0}}} =
             disp.check_trace([
               {:arrive, "a", :init, 0},
               {:resolved, 0},
               {:arrive, "a", :init, 0}
             ])
  end

  test "an asserted idempotent init reports the contract error" do
    {disp, src} = compile!(slots(contract: :assert))
    assert src =~ "defp fresh(rows, key, index, st, kind) do"
    assert src =~ "{:contract, :idempotent_init, key, index}"
    assert src =~ ":already -> {:error, {:state, st}}"
    refute src =~ "defp fresh(rows, key, index, st) do"

    state = disp.new()
    assert {:open, 0, state} = disp.arrive(state, "a", :init, 0)
    assert map_size(state.by["a"]) == 1
    assert {:error, {:contract, :idempotent_init, "a", 0}} = disp.arrive(state, "a", :init, 0)
    assert {:error, {:duplicate, "a", 0}} = disp.arrive(state, "a", :signal, 0)

    assert {:held, 1, held} = disp.arrive(state, "a", :signal, 1)
    assert {:error, {:duplicate, "a", 1}} = disp.arrive(held, "a", :init, 1)
    assert {:error, {:duplicate, "a", 1}} = disp.arrive(held, "a", :signal, 1)

    assert {:ok, _, done} = disp.resolved(state, 0)
    assert {:error, {:contract, :idempotent_init, "a", 0}} = disp.arrive(done, "a", :init, 0)

    signal = disp.new()
    assert {:open, 0, signal} = disp.arrive(signal, "a", :signal, 5)
    assert {:ok, _, left} = disp.resolved(signal, 0)
    assert {:error, {:departed, "a", 5}} = disp.arrive(left, "a", :signal, 5)
    assert {:error, {:contract, :idempotent_init, "a", 5}} = disp.arrive(left, "a", :init, 5)

    assert {:ok, floor} = disp.skip_below(disp.new(), 0)
    assert {:error, {:contract, :idempotent_init, "a", 0}} = disp.arrive(floor, "a", :init, 0)
    assert {:error, {:departed, "a", 0}} = disp.arrive(floor, "a", :signal, 0)

    assert {:error, {1, {:contract, :idempotent_init, "a", 0}}} =
             disp.check_trace([{:arrive, "a", :init, 0}, {:arrive, "a", :init, 0}])

    assert {:error, {2, {:contract, :idempotent_init, "a", 0}}} =
             disp.check_trace([
               {:arrive, "a", :init, 0},
               {:resolved, 0},
               {:arrive, "a", :init, 0}
             ])
  end

  test "skip opens a new init where the floor or the departed record would refuse one" do
    {disp, src} = compile!(slots(contract: :skip))
    assert src =~ ":already -> {:ok, st.departed}"
    refute src =~ ":already -> {:error, {:state, st}}"

    state = disp.new()
    assert {:open, 0, state} = disp.arrive(state, "a", :init, 0)
    assert {:error, {:duplicate, "a", 0}} = disp.arrive(state, "a", :init, 0)
    assert map_size(state.by["a"]) == 1

    assert {:ok, _, done} = disp.resolved(state, 0)
    assert {:open, 1, again} = disp.arrive(done, "a", :init, 0)
    assert map_size(again.by["a"]) == 1
    assert {:error, {:duplicate, "a", 0}} = disp.arrive(again, "a", :init, 0)
    assert {:ok, _, done2} = disp.resolved(again, 1)
    assert {:open, 2, third} = disp.arrive(done2, "a", :init, 0)
    assert map_size(third.by["a"]) == 1

    signal = disp.new()
    assert {:open, 0, signal} = disp.arrive(signal, "a", :signal, 5)
    assert {:ok, _, left} = disp.resolved(signal, 0)
    assert {:error, {:departed, "a", 5}} = disp.arrive(left, "a", :signal, 5)
    assert {:open, 1, reopened} = disp.arrive(left, "a", :init, 5)
    assert map_size(reopened.by["a"]) == 1

    assert {:ok, floor} = disp.skip_below(disp.new(), 0)
    assert {:open, 0, opened} = disp.arrive(floor, "a", :init, 0)
    assert {:error, {:duplicate, "a", 0}} = disp.arrive(opened, "a", :init, 0)
    assert {:error, {:departed, "a", 0}} = disp.arrive(floor, "a", :signal, 0)

    assert {:error, {1, {:duplicate, "a", 0}}} =
             disp.check_trace([{:arrive, "a", :init, 0}, {:arrive, "a", :init, 0}])
  end

  test "mix muro.check prints the family, the formula, and the contract line" do
    path =
      write!(
        slots(contract: :assert) <>
          "temporal waived : slots := always true relies idempotent init\n"
      )

    version = Mix.Tasks.Muro.version()
    out = check_out(path)
    assert out =~ "Muro v#{version}\n"
    assert out =~ "family slots: wire per key of Event\n"
    assert out =~ "waived: depends on contract idempotent init\n"
    assert out =~ "All terms check. Design rule: evidence never becomes a run.\n"
    refute out =~ "may redeliver"
  end

  test "a duplicate contract across imports is refused" do
    dir = tmp()
    File.write!(Path.join(dir, "base.muro"), slots())

    File.write!(Path.join(dir, "lib.muro"), """
    import "base.muro"
    contract slots : idempotent init
    """)

    same = Path.join(dir, "same.muro")

    File.write!(same, """
    import "lib.muro"
    contract slots : idempotent init
    """)

    assert {:error, msg} = Muro.check_file(same)
    assert msg =~ "duplicate contract idempotent init"

    conflict = Path.join(dir, "conflict.muro")

    File.write!(conflict, """
    import "lib.muro"
    contract slots : idempotent init skip
    """)

    assert {:error, msg} = Muro.check_file(conflict)
    assert msg =~ "duplicate contract idempotent init"

    File.write!(Path.join(dir, "other.muro"), """
    import "base.muro"
    contract slots : idempotent init skip
    """)

    both = Path.join(dir, "both.muro")

    File.write!(both, """
    import "lib.muro"
    import "other.muro"
    """)

    assert {:error, msg} = Muro.check_file(both)
    assert msg =~ "duplicate contract idempotent init"
  end

  test "an imported contract is checked, reported, and emitted" do
    dir = tmp()
    File.write!(Path.join(dir, "lib.muro"), slots(contract: :assert))
    use = Path.join(dir, "use.muro")

    File.write!(use, """
    import "lib.muro"
    temporal waived : slots := always true relies idempotent init
    """)

    assert :ok = Muro.check_file(use)
    assert "waived: depends on contract idempotent init" in Check.temporal_lines()

    parent = Module.concat(["ContractFam#{System.unique_integer([:positive])}"])
    assert {:ok, fsm} = Muro.emit_file(use, parent)
    {mods, diags} = Code.with_diagnostics(fn -> Code.compile_string(fsm) end)

    warnings =
      Enum.filter(diags, &(match?(%{severity: :warning}, &1) or match?({:warning, _}, &1)))

    assert warnings == [], inspect(warnings, limit: 20)
    disp = Module.concat(parent, Slots)
    assert disp in Enum.map(mods, &elem(&1, 0))
    assert {:ok, floor} = disp.skip_below(disp.new(), 0)
    assert {:error, {:contract, :idempotent_init, "a", 0}} = disp.arrive(floor, "a", :init, 0)
  end

  test "check_trace reports an asserted contract under skip_below" do
    {disp, _src} = compile!(slots(contract: :assert))

    assert {:error, {1, {:contract, :idempotent_init, "a", 0}}} =
             disp.check_trace([{:skip_below, 0}, {:arrive, "a", :init, 0}])
  end

  test "check_trace accepts a skip reopen after resolved and after skip_below" do
    {disp, _src} = compile!(slots(contract: :skip))

    assert :ok =
             disp.check_trace([
               {:arrive, "a", :init, 0},
               {:resolved, 0},
               {:arrive, "a", :init, 0},
               {:resolved, 1}
             ])

    assert :ok =
             disp.check_trace([
               {:skip_below, 0},
               {:arrive, "a", :init, 0},
               {:resolved, 0}
             ])
  end

  test "a skip reopen that departs again still refuses a signal at that index" do
    {disp, _src} = compile!(slots(contract: :skip))

    state = disp.new()
    assert {:open, 0, state} = disp.arrive(state, "a", :init, 0)
    assert {:ok, _, done} = disp.resolved(state, 0)
    assert {:open, 1, again} = disp.arrive(done, "a", :init, 0)
    assert {:ok, _, done2} = disp.resolved(again, 1)
    assert {:error, {:departed, "a", 0}} = disp.arrive(done2, "a", :signal, 0)
    assert {:open, 2, _} = disp.arrive(done2, "a", :init, 0)

    assert {:ok, floor} = disp.skip_below(disp.new(), 0)
    assert floor.floor == 0
    assert {:open, 0, opened} = disp.arrive(floor, "a", :init, 0)
    assert {:ok, _, left} = disp.resolved(opened, 0)
    assert left.floor == 0
    assert {:error, {:departed, "a", 0}} = disp.arrive(left, "a", :signal, 0)
    assert {:open, 1, _} = disp.arrive(left, "a", :init, 0)
  end

  test "relies is per family" do
    src = """
    #{two_families()}
    contract first : idempotent init
    temporal bad : second := always true relies idempotent init
    """

    assert {:error, msg} = no_family_graph(fn -> check(src) end)
    assert msg =~ "bad: assumes contract idempotent init, which second does not declare"
  end

  test "relies still prints when the contract is skip" do
    src = """
    #{slots(contract: :skip)}
    temporal waived : slots := always true relies idempotent init
    """

    assert check(src) == :ok
    assert "waived: depends on contract idempotent init" in Check.temporal_lines()
  end

  test "leads_to is refused under may redeliver" do
    formula =
      "temporal opens : slots := forall (k : key). (held k signal) leads_to (opened k signal)"

    assert check("""
           #{slots()}
           #{formula}
           """) == :ok

    assert {:error, msg} =
             check("""
             #{slots(redeliver: true)}
             #{formula}
             """)

    assert msg =~ "a message is redelivered"
    assert msg =~ "opens:"
  end

  test "elixir emits the contract on its family dispatcher and the other backends omit it" do
    path =
      write!(
        slots(contract: :assert, redeliver: true) <>
          "contract slots : in order\ncontract slots : dense\n"
      )

    assert {:ok, elixir} = Muro.emit_file(path, Book)
    assert elixir =~ "defmodule Slots"
    assert elixir =~ ":idempotent_init"
    assert elixir =~ ":in_order"
    assert elixir =~ ":dense"

    for emit <- [
          &Muro.emit_c/1,
          &Muro.emit_rust/1,
          &Muro.emit_zig/1,
          &Muro.emit_js/1,
          &Muro.emit_asm/1
        ] do
      assert {:ok, files} = emit.(path)

      for file <- files do
        text = File.read!(file)
        refute text =~ "idempotent", file
        refute text =~ "idempotent_init", file
        refute text =~ "in_order", file
      end
    end

    assert {:ok, %{source: suite}} = Muro.emit_exunit(path, BookTest)
    refute suite =~ "idempotent"
    refute suite =~ "idempotent_init"
    refute suite =~ "in_order"
  end

  test "in order and dense do not need a constructor named init" do
    assert check(signal_only("contract slots : in order\ncontract slots : dense\n")) == :ok
  end

  test "a second in order or dense is refused, including skip against assert" do
    assert {:error, msg} =
             check("""
             #{slots()}
             contract slots : in order
             contract slots : in order skip
             """)

    assert msg =~ "duplicate contract in order"
    refute msg =~ "1:1: duplicate"

    assert {:error, msg} =
             check("""
             #{slots()}
             contract slots : dense skip
             contract slots : dense
             """)

    assert msg =~ "duplicate contract dense"
  end

  test "relies names in order or dense only when the formula says so" do
    src = """
    #{slots()}
    contract slots : in order
    contract slots : dense skip
    temporal plain : slots := always true
    temporal ordered : slots := always true relies in order
    temporal packed : slots := always true relies dense
    """

    assert check(src) == :ok
    assert "ordered: depends on contract in order" in Check.temporal_lines()
    assert "packed: depends on contract dense" in Check.temporal_lines()
    refute Enum.any?(Check.temporal_lines(), &(&1 =~ "plain:" and &1 =~ "depends on"))
    plain = Enum.find(Check.temporal_lines(), &(&1 =~ "temporal plain:"))
    ordered = Enum.find(Check.temporal_lines(), &(&1 =~ "temporal ordered:"))
    assert counts(plain) == counts(ordered)
  end

  test "a formula cannot rely on in order or dense when the family does not declare it" do
    assert {:error, msg} =
             no_family_graph(fn ->
               check("""
               #{slots()}
               temporal bad : slots := always true relies in order
               """)
             end)

    assert msg =~ "bad: assumes contract in order, which slots does not declare"

    assert {:error, msg} =
             no_family_graph(fn ->
               check("""
               #{slots()}
               contract slots : in order
               temporal bad : slots := always true relies dense
               """)
             end)

    assert msg =~ "bad: assumes contract dense, which slots does not declare"
  end

  test "a formula over a meeting does not rely on in order" do
    assert {:error, msg} =
             check("""
             #{once()}
             temporal bad : wire := always true relies in order
             """)

    assert msg =~ "bad: a formula over a meeting does not rely on a contract"

    assert {:error, msg} =
             check("""
             #{once()}
             temporal bad : wire := always true relies dense
             """)

    assert msg =~ "bad: a formula over a meeting does not rely on a contract"
  end

  test "relies in order still prints when the entry says skip" do
    src = """
    #{slots()}
    contract slots : in order skip
    temporal ordered : slots := always true relies in order
    """

    assert check(src) == :ok
    assert "ordered: depends on contract in order" in Check.temporal_lines()
  end

  test "relies in order is per family" do
    src = """
    #{two_families()}
    contract first : in order
    temporal bad : second := always true relies in order
    """

    assert {:error, msg} = no_family_graph(fn -> check(src) end)
    assert msg =~ "bad: assumes contract in order, which second does not declare"
  end

  test "mix muro.check prints a depends line for in order and for dense" do
    path =
      write!("""
      #{slots()}
      contract slots : in order
      contract slots : dense
      temporal ordered : slots := always true relies in order
      temporal packed : slots := always true relies dense
      temporal plain : slots := always true
      """)

    version = Mix.Tasks.Muro.version()
    out = check_out(path)
    assert out =~ "Muro v#{version}\n"
    assert out =~ "ordered: depends on contract in order\n"
    assert out =~ "packed: depends on contract dense\n"
    assert out =~ "All terms check. Design rule: evidence never becomes a run.\n"
    refute out =~ "depends on contract plain"
    refute out =~ "may redeliver"
  end

  test "in order and dense narrow the graph and do not empty the fixed script" do
    {:ok, plain} = prepare(slots())
    {:ok, ordered} = prepare(slots() <> "contract slots : in order\n")
    {:ok, packed} = prepare(slots() <> "contract slots : dense\n")

    {:ok, both} =
      prepare(slots() <> "contract slots : in order\ncontract slots : dense\n")

    {:ok, waived} =
      prepare(slots() <> "contract slots : in order\ncontract slots : idempotent init\n")

    {:ok, marked} =
      prepare(slots(redeliver: true) <> "contract slots : in order\n")

    assert length(ordered.states) > 1
    assert length(ordered.states) < length(plain.states)
    assert length(packed.states) < length(ordered.states)
    assert length(both.states) == length(packed.states)
    assert length(waived.states) == length(ordered.states)
    assert waived.transitions == ordered.transitions
    assert length(marked.states) == length(ordered.states)
    assert marked.transitions == ordered.transitions + length(ordered.states)

    g = %{in_order: true, dense: false, instances: [%{id: 0}]}
    assert Graph.emptied?(g, %{start: [{:stay, :start}, {:redeliver, :start}]})
    refute Graph.emptied?(%{g | in_order: false}, %{start: [{:stay, :start}]})
    refute Graph.emptied?(g, %{start: [{{:open, 0}, :next}]})

    refute Graph.emptied?(%{in_order: true, dense: true, instances: []}, %{
             start: [{:stay, :start}]
           })

    refute Graph.emptied?(ordered.g, Graph.edge_table(ordered))
  end

  test "a narrowing that removes every run of a premise is refused" do
    # Both open only when init arrives after a signal. `in order` and
    # `dense` each remove that state. `resolved k init` holds while init
    # is still absent, so that atom does not name the state.
    formula = """
    temporal early : slots := forall (k : key). ((opened k init) and (opened k signal)) leads_to true
    """

    assert check(slots() <> formula) == :ok

    assert {:error, msg} = check(slots() <> "contract slots : dense\n" <> formula)
    assert msg =~ "early:"
    assert msg =~ "dense removes every run the premise needs"
    refute msg =~ "in order removes"

    assert {:error, msg} = check(slots() <> "contract slots : in order\n" <> formula)
    assert msg =~ "early:"
    assert msg =~ "in order removes every run the premise needs"
    refute msg =~ "dense removes"

    assert {:error, msg} =
             check(slots() <> "contract slots : in order\ncontract slots : dense\n" <> formula)

    assert msg =~ "early:"
    assert msg =~ "in order and dense remove every run the premise needs"

    # A premise that is empty on the wide graph stays empty, and holds.
    quiet = """
    temporal quiet : slots := forall (k : key). false leads_to true
    """

    assert check(slots() <> "contract slots : dense\n" <> quiet) == :ok
  end

  test "a narrowed leads_to walks always in a premise on the unmarked graph" do
    # Both-open (init after signal) exists only on the unmarked graph.
    # `not (opened k signal)` holds at the start, not at that wide-only
    # state, so the nested `always` has to see the wide-only path from a
    # state the narrowed graph also contains. The narrowed `ix` would
    # miss it and treat the premise as vacuous.
    formula = """
    temporal early : slots := forall (k : key). ((not (opened k signal)) and (not (always (not ((opened k init) and (opened k signal)))))) leads_to true
    """

    parsed =
      {:forall, "k", {:dat, "key", []},
       {:leads_to,
        {:and, {:not, {:opened, "k", "signal"}},
         {:not, {:always, {:not, {:and, {:opened, "k", "init"}, {:opened, "k", "signal"}}}}}},
        true}}

    assert check(slots() <> formula) == :ok
    {:ok, wide} = prepare(slots())
    assert {:ok, _, _} = Graph.decide(wide, parsed)
    refute always_memo_keys()

    for {contract, text} <- [
          {"contract slots : in order\n", "in order removes every run the premise needs"},
          {"contract slots : dense\n", "dense removes every run the premise needs"},
          {"contract slots : in order\ncontract slots : dense\n",
           "in order and dense remove every run the premise needs"}
        ] do
      assert {:error, msg} = check(slots() <> contract <> formula)
      assert msg =~ "early:"
      assert msg =~ text

      {:ok, search} = prepare(slots() <> contract)
      assert {:error, decided} = Graph.decide(search, parsed)
      assert decided == text
      refute always_memo_keys()
    end
  end

  test "the family's script is refused when it creates an index late or a gap" do
    late = [
      %{id: 0, key: "a", kind: "init", index: 1},
      %{id: 1, key: "a", kind: "signal", index: 0}
    ]

    gap = [
      %{id: 0, key: "a", kind: "init", index: 0},
      %{id: 1, key: "a", kind: "signal", index: 2}
    ]

    assert Contract.creation(late, :in_order) == {:error, "in order creates an index late"}
    assert Contract.creation(late, :dense) == :ok
    assert Contract.creation(gap, :in_order) == :ok
    assert Contract.creation(gap, :dense) == {:error, "dense creates a gap"}

    assert Contract.creation([%{id: 0, key: "a", kind: "init", index: 5}], :dense) ==
             {:error, "dense creates a gap"}

    assert Contract.creation([%{id: 0, key: "a", kind: "init", index: 0}], :in_order) == :ok
    assert Contract.creation([%{id: 0, key: "a", kind: "init", index: 0}], :dense) == :ok

    assert {:ok, book} = Parser.parse(slots() <> "contract slots : in order\n")
    family = Enum.find(book, &(&1.kind == :family))
    assert {:error, msg} = Graph.prepare(book, family, instances: late)
    assert msg =~ "in order creates an index late"

    assert {:ok, packed} = Parser.parse(slots() <> "contract slots : dense\n")
    family = Enum.find(packed, &(&1.kind == :family))
    assert {:error, msg} = Graph.prepare(packed, family, instances: gap)
    assert msg =~ "dense creates a gap"

    assert {:ok, ordered} = Graph.prepare(book, family)
    assert length(ordered.states) > 1
  end

  test "an asserted in order keeps a waterline and refuses a late arrival" do
    {disp, src} = compile!(slots() <> "contract slots : in order\n")
    refute src =~ "{prefix, gaps}"
    refute src =~ "Map.has_key?(gaps"
    refute src =~ "defp fresh(rows, key, index, st) do"
    assert src =~ "defp fresh(rows, key, index, st, _kind) do"
    assert src =~ "{:contract, :in_order, key, index}"
    refute src =~ "{:contract, :dense,"

    state = disp.new()
    assert {:open, 0, state} = disp.arrive(state, "a", :init, 1)
    assert {:error, {:contract, :in_order, "a", 0}} = disp.arrive(state, "a", :init, 0)
    assert {:error, {:duplicate, "a", 1}} = disp.arrive(state, "a", :init, 1)
    assert map_size(state.by["a"]) == 1

    assert {:ok, _, done} = disp.resolved(state, 0)
    assert done.departed["a"] == {1, 1}
    assert {:error, {:departed, "a", 0}} = disp.arrive(done, "a", :init, 0)
    assert {:error, {:departed, "a", 1}} = disp.arrive(done, "a", :init, 1)

    {state, _id} =
      Enum.reduce(0..50, {disp.new(), 0}, fn i, {st, id} ->
        assert {:open, ^id, st} = disp.arrive(st, "a", :init, i)
        assert {:ok, _, st} = disp.resolved(st, id)
        assert st.departed["a"] == {i, i}
        assert map_size(st.departed) == 1
        {st, id + 1}
      end)

    assert state.departed["a"] == {50, 50}

    assert {:error, {1, {:contract, :in_order, "a", 0}}} =
             disp.check_trace([{:arrive, "a", :init, 1}, {:arrive, "a", :init, 0}])
  end

  test "in order skip keeps the waterline and admits a late arrival" do
    {disp, src} = compile!(slots() <> "contract slots : in order skip\n")
    refute src =~ "{prefix, gaps}"
    refute src =~ "Map.has_key?(gaps"
    refute src =~ "{:contract, :in_order,"

    state = disp.new()
    assert {:open, 0, state} = disp.arrive(state, "a", :init, 1)
    assert {:open, 1, state} = disp.arrive(state, "a", :init, 0)
    assert state.departed["a"] == {1, -1}
    assert map_size(state.by["a"]) == 2
    assert {:error, {:duplicate, "a", 0}} = disp.arrive(state, "a", :init, 0)

    assert {:ok, _, state} = disp.resolved(state, 0)
    assert {:ok, _, state} = disp.resolved(state, 1)
    # Index 1 left while 0 was still live, so the waterline stops at 0.
    # The skipped check then accepts 1 again. 0 is covered.
    assert state.departed["a"] == {1, 0}
    assert {:error, {:departed, "a", 0}} = disp.arrive(state, "a", :init, 0)
    assert {:open, _, _} = disp.arrive(state, "a", :init, 1)
  end

  test "skip and skip_below stay exact on the waterline" do
    {disp, _src} = compile!(slots() <> "contract slots : in order\n")

    assert {:ok, skipped} = disp.skip(disp.new(), "a", 5)
    assert skipped.departed["a"] == {5, 5}
    assert {:error, {:departed, "a", 3}} = disp.arrive(skipped, "a", :init, 3)
    assert {:open, 0, opened} = disp.arrive(skipped, "a", :init, 6)
    assert opened.departed["a"] == {6, 5}

    state = disp.new()
    assert {:open, 0, state} = disp.arrive(state, "a", :init, 0)
    assert {:open, 1, state} = disp.arrive(state, "a", :init, 1)
    assert {:open, 2, state} = disp.arrive(state, "a", :init, 2)
    assert {:ok, raised} = disp.skip(state, "a", 5)
    assert raised.departed["a"] == {5, 5}
    assert map_size(raised.by["a"]) == 3
    assert {:ok, _, left} = disp.resolved(raised, 0)
    assert left.departed["a"] == {5, 5}
    assert {:error, {:departed, "a", 0}} = disp.arrive(left, "a", :init, 0)

    assert {:ok, floor} = disp.skip_below(state, 1)
    assert floor.floor == 1
    assert floor.departed["a"] == {2, 1}
    assert map_size(floor.by["a"]) == 3
    assert {:ok, _, left} = disp.resolved(floor, 0)
    assert {:error, {:departed, "a", 0}} = disp.arrive(left, "a", :init, 0)
    assert {:error, {:duplicate, "a", 1}} = disp.arrive(floor, "a", :init, 1)
  end

  test "an out-of-order departure is the in-order refusal until the waterline catches up" do
    {disp, _src} = compile!(slots() <> "contract slots : in order\n")
    state = disp.new()
    assert {:open, 0, state} = disp.arrive(state, "a", :init, 0)
    assert {:open, 1, state} = disp.arrive(state, "a", :init, 1)
    assert {:ok, _, left} = disp.resolved(state, 1)
    assert left.departed["a"] == {1, -1}
    assert map_size(left.by["a"]) == 1
    assert {:error, {:contract, :in_order, "a", 1}} = disp.arrive(left, "a", :init, 1)
    assert {:ok, _, done} = disp.resolved(left, 0)
    # 1 left while 0 was live, so it was not stored. 0 then leaves and the
    # waterline stops at 0. 1 stays above it and is still the in-order refusal.
    assert done.departed["a"] == {1, 0}
    assert {:error, {:contract, :in_order, "a", 1}} = disp.arrive(done, "a", :init, 1)
  end

  test "an asserted dense index refuses a gap and keeps the departed map" do
    {disp, src} = compile!(slots() <> "contract slots : dense\n")
    assert src =~ "{prefix, gaps}"
    assert src =~ "{:contract, :dense, key, index}"
    assert src =~ "defp index_gap?"
    refute src =~ "{:contract, :in_order,"

    assert {:error, {:contract, :dense, "a", 2}} = disp.arrive(disp.new(), "a", :init, 2)
    state = disp.new()
    assert {:open, 0, state} = disp.arrive(state, "a", :init, 0)
    assert {:error, {:contract, :dense, "a", 2}} = disp.arrive(state, "a", :signal, 2)
    assert {:held, 1, held} = disp.arrive(state, "a", :signal, 1)
    assert {:error, {:duplicate, "a", 1}} = disp.arrive(held, "a", :signal, 1)

    assert {:error, {0, {:contract, :dense, "a", 2}}} =
             disp.check_trace([{:arrive, "a", :init, 2}])
  end

  test "dense skip admits a gap and emits the dispatcher with no contract" do
    plain = emit!(slots())
    skipped = emit!(slots() <> "contract slots : dense skip\n")
    assert skipped == plain
    {disp, _src} = compile!(slots() <> "contract slots : dense skip\n")
    assert {:open, _, _} = disp.arrive(disp.new(), "a", :init, 2)
  end

  test "in order together with dense distinguishes a late index from a gap" do
    {disp, src} =
      compile!(slots() <> "contract slots : in order\ncontract slots : dense\n")

    refute src =~ "{prefix, gaps}"
    assert src =~ "{:contract, :in_order, key, index}"
    assert src =~ "{:contract, :dense, key, index}"

    assert {:error, {:contract, :dense, "a", 1}} = disp.arrive(disp.new(), "a", :init, 1)
    state = disp.new()
    assert {:open, 0, state} = disp.arrive(state, "a", :init, 0)
    assert {:error, {:contract, :dense, "a", 2}} = disp.arrive(state, "a", :init, 2)
    assert {:open, 1, state} = disp.arrive(state, "a", :init, 1)
    assert {:ok, _, left} = disp.resolved(state, 1)
    assert {:error, {:contract, :in_order, "a", 1}} = disp.arrive(left, "a", :init, 1)
  end

  test "in order composes with idempotent init and may redeliver does not change the text" do
    {disp, _src} =
      compile!(
        slots(contract: :assert, redeliver: true) <>
          "contract slots : in order\n"
      )

    src = emit!(slots(contract: :assert, redeliver: true) <> "contract slots : in order\n")
    same = emit!(slots(contract: :assert) <> "contract slots : in order\n")
    assert src == same
    refute src =~ "{prefix, gaps}"
    assert src =~ "{:contract, :idempotent_init, key, index}"
    assert src =~ "{:contract, :in_order, key, index}"

    state = disp.new()
    assert {:open, 0, state} = disp.arrive(state, "a", :init, 0)
    assert {:error, {:contract, :idempotent_init, "a", 0}} = disp.arrive(state, "a", :init, 0)
    assert {:error, {:duplicate, "a", 0}} = disp.arrive(state, "a", :signal, 0)
    assert {:ok, _, done} = disp.resolved(state, 0)
    assert {:error, {:contract, :idempotent_init, "a", 0}} = disp.arrive(done, "a", :init, 0)
    later = disp.new()
    assert {:open, 0, later} = disp.arrive(later, "a", :signal, 1)
    assert {:error, {:contract, :in_order, "a", 0}} = disp.arrive(later, "a", :init, 0)
  end

  test "a duplicate in order across imports is refused, and an import is emitted" do
    dir = tmp()
    File.write!(Path.join(dir, "base.muro"), slots())

    File.write!(Path.join(dir, "lib.muro"), """
    import "base.muro"
    contract slots : in order
    """)

    conflict = Path.join(dir, "conflict.muro")

    File.write!(conflict, """
    import "lib.muro"
    contract slots : in order skip
    """)

    assert {:error, msg} = Muro.check_file(conflict)
    assert msg =~ "duplicate contract in order"

    use = Path.join(dir, "use.muro")

    File.write!(use, """
    import "lib.muro"
    temporal ordered : slots := always true relies in order
    """)

    assert :ok = Muro.check_file(use)
    assert "ordered: depends on contract in order" in Check.temporal_lines()

    parent = Module.concat(["ContractFam#{System.unique_integer([:positive])}"])
    assert {:ok, fsm} = Muro.emit_file(use, parent)
    {mods, diags} = Code.with_diagnostics(fn -> Code.compile_string(fsm) end)

    warnings =
      Enum.filter(diags, &(match?(%{severity: :warning}, &1) or match?({:warning, _}, &1)))

    assert warnings == [], inspect(warnings, limit: 20)
    disp = Module.concat(parent, Slots)
    assert disp in Enum.map(mods, &elem(&1, 0))
    state = disp.new()
    assert {:open, 0, state} = disp.arrive(state, "a", :init, 1)
    assert {:error, {:contract, :in_order, "a", 0}} = disp.arrive(state, "a", :init, 0)
  end

  defp two_families do
    """
    data Event : Type where
      init : Event
      signal : Event
    session ping := send Nat end
    session pong := recv Nat end
    conform a : ping := put 0 done
    conform b : pong := get (n : Nat) done
    meet wire : a with b buffer 1
    family first : wire per key of Event
      init never held
      signal held while earlier unresolved
    family second : wire per key of Event
      init never held
      signal held while earlier unresolved
    """
  end

  # Exact `fresh/4` as 0.22.22 emits it inside the parent module
  # (the family child is indented two spaces). A no-contract
  # dispatcher must contain this block.
  defp fresh_v22_22 do
    Enum.join(
      [
        "    defp fresh(rows, key, index, st) do",
        "      case Map.fetch(rows, index) do",
        "        {:ok, {id, kind, phase}}",
        "        when is_integer(id) and id >= 0 and is_atom(kind) and phase in [:open, :held] ->",
        "          {:error, {:duplicate, key, index}}",
        "",
        "        {:ok, _} ->",
        "          {:error, {:state, st}}",
        "",
        "        :error ->",
        "          case record(st, key) do",
        "            {:error, reason} ->",
        "              {:error, reason}",
        "",
        "            {:ok, {prefix, gaps}} ->",
        "              if index <= st.floor or index <= prefix or Map.has_key?(gaps, index) do",
        "                {:error, {:departed, key, index}}",
        "              else",
        "                :ok",
        "              end",
        "          end",
        "      end",
        "    end",
        ""
      ],
      "\n"
    )
  end

  defp tmp do
    dir = Path.join(System.tmp_dir!(), "muro-contract-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    dir
  end

  defp signal_only(extra) do
    """
    data Event : Type where
      signal : Event
    session ping := send Nat end
    session pong := recv Nat end
    conform a : ping := put 0 done
    conform b : pong := get (n : Nat) done
    meet wire : a with b buffer 1
    family slots : wire per key of Event
      signal never held
    #{extra}
    """
  end

  defp once(mark \\ "") do
    """
    data Event : Type where
      init : Event
    session ping := send Nat end
    session pong := recv Nat end
    conform a : ping := put 0 done
    conform b : pong := get (n : Nat) done
    meet wire : a with b buffer 1
    family slots : wire per key of Event#{mark}
      init never held
    """
  end

  defp slots(opts \\ []) do
    mark = if opts[:redeliver], do: " may redeliver", else: ""

    contract =
      case opts[:contract] do
        nil -> ""
        :assert -> "contract slots : idempotent init\n"
        :skip -> "contract slots : idempotent init skip\n"
      end

    """
    data Event : Type where
      init : Event
      signal : Event
    session ping := send Nat end
    session pong := recv Nat end
    conform a : ping := put 0 done
    conform b : pong := get (n : Nat) done
    meet wire : a with b buffer 1
    family slots : wire per key of Event#{mark}
      init never held
      signal held while earlier unresolved
    #{contract}
    """
  end

  defp check(src) do
    assert {:ok, book} = Parser.parse(src)
    Check.check_sig(book)
  end

  defp always_memo_keys do
    Enum.any?(Process.get_keys(), fn
      {Muro.Family.Graph, :always_bad, _, _} -> true
      {Muro.Family.Graph, :always_bad_keys} -> true
      {Muro.Family.Graph, :always_bad_depth} -> true
      _ -> false
    end)
  end

  defp prepare(src) do
    assert {:ok, book} = Parser.parse(src)
    family = Enum.find(book, &(&1.kind == :family))
    Graph.prepare(book, family)
  end

  defp parse_error(src) do
    assert {:error, msg} = Parser.parse(src)
    msg
  end

  defp counts(line) do
    [_, n, m] = Regex.run(~r/holds in (\d+) reachable states, (\d+) transitions/, line)
    {String.to_integer(n), String.to_integer(m)}
  end

  defp no_family_graph(fun) do
    Muro.Explore.listen(self())

    try do
      result = fun.()
      refute_received {:muro_explore, :family, _}
      result
    after
      Muro.Explore.silence()
      flush_explores()
    end
  end

  defp flush_explores do
    receive do
      {:muro_explore, _, _} -> flush_explores()
    after
      0 -> :ok
    end
  end

  defp emit!(src) do
    path = write!(src)
    assert {:ok, fsm} = Muro.emit_file(path, BookFsm)
    fsm
  end

  defp compile!(src) do
    path = write!(src)
    parent = Module.concat(["ContractFam#{System.unique_integer([:positive])}"])
    assert {:ok, fsm} = Muro.emit_file(path, parent)
    {mods, diags} = Code.with_diagnostics(fn -> Code.compile_string(fsm) end)

    warnings =
      Enum.filter(diags, &(match?(%{severity: :warning}, &1) or match?({:warning, _}, &1)))

    assert warnings == [], inspect(warnings, limit: 20)
    assert parent in Enum.map(mods, &elem(&1, 0))
    {Module.concat(parent, Slots), fsm}
  end

  defp write!(src) do
    dir = Path.join(System.tmp_dir!(), "muro-contract-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    path = Path.join(dir, "book.muro")
    File.write!(path, src)
    path
  end

  defp check_out(path) do
    fn -> assert Mix.Tasks.Muro.Check.run([path]) == :ok end
    |> capture_io()
    |> Muro.Test.MixOutput.drop_project_headers()
  end

  defp purge do
    for {mod, _} <- :code.all_loaded(),
        name = Atom.to_string(mod),
        String.starts_with?(name, "Elixir.ContractFam") do
      :code.purge(mod)
      :code.delete(mod)
    end
  end
end
