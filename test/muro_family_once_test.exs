defmodule Muro.FamilyOnceTest do
  use ExUnit.Case, async: false

  alias Muro.{Check, Parser}
  alias Muro.Emit.FamilyOutline
  alias Muro.Family.Graph
  alias Muro.Family.Step

  @rules %{
    :drained => :never,
    :cleanup => {:named, %{while: [], until: [:publish]}},
    :publish => {:once, %{until: :drained}},
    {:mark, :revert} => true
  }

  @once [%{name: :publish, until: :drained}]

  @plain %{
    :drained => :never,
    :cleanup => {:named, %{while: [], until: [:publish]}},
    :publish => {:once, %{until: :drained}}
  }

  setup_all do
    parent = Module.concat(["OncePub#{System.unique_integer([:positive])}"])
    assert {:ok, src} = Muro.emit_fsm("examples/keyed-publish.muro", parent)
    assert src =~ "def close_keys(state)"
    assert src =~ "closed: false"
    assert src =~ "{:error, {:closed, key}}"

    {mods, diags} = Code.with_diagnostics(fn -> Code.compile_string(src) end)

    unexpected =
      diags
      |> Enum.filter(&(match?(%{severity: :warning}, &1) or match?({:warning, _}, &1)))
      |> Enum.reject(fn diag ->
        text = warning_text(diag)
        text =~ "landed/" or text =~ "stepped/"
      end)

    assert unexpected == [], inspect(unexpected, limit: 20)
    disp = Module.concat(parent, Rollout)
    assert disp in Enum.map(mods, &elem(&1, 0))
    %{disp: disp}
  end

  test "the example discharges the obligation and the acceptance formula" do
    assert Muro.check_file("examples/keyed-publish.muro") == :ok

    assert Check.temporal_lines() == [
             "family rollout: deploy per key of Step may revert",
             "publish: once, held until drained resolved for every key",
             "publish: an empty closed set opens it",
             "temporal publish-after-drain: holds in 999 reachable states, 2711 transitions"
           ]
  end

  test "the family view draws the per-key rules and skips the once step" do
    assert {:ok, book} = Parser.parse(File.read!("examples/keyed-publish.muro"))
    assert {:ok, view} = Muro.Family.view(book, "rollout")
    assert Enum.map(view.nodes, & &1.ctor) == ["drained", "cleanup"]
    assert {:ok, []} = Muro.Family.trace_picture(book, "rollout", [])
  end

  test "the same formula is refused when publish is not for every key" do
    assert {:error, msg} = Muro.check_file("test/fixtures/once_not_every_key.muro")
    assert msg =~ "opened publish names a constructor of Step; it needs a key"
    refute msg =~ "holds in"
  end

  test "an open once step before every member has resolved fails the obligation" do
    g = %{
      instances: [],
      keys: ["a"],
      once: [%{name: "publish", until: "drained", slot: 2}]
    }

    refute Graph.obligation_ok?(%{g: g, states: [{false, 1, :open}]})
    refute Graph.obligation_ok?(%{g: g, states: [{true, 1, :open}]})
    assert Graph.obligation_ok?(%{g: g, states: [{false, 1, :held}]})
    assert Graph.obligation_ok?(%{g: g, states: [{true, 0, :open}]})
    assert Graph.obligation_ok?(%{g: g, states: [{true, 0, :resolved}]})
    assert Graph.obligation_ok?(%{g: %{instances: []}, states: [{}]})
  end

  test "the hold graph gains one once node and the until edges" do
    assert {:ok, json} = Muro.emit_family_json("examples/keyed-publish.muro")
    decoded = Jason.decode!(json)
    [family] = decoded["families"]
    assert family["constructors"] == ["drained", "cleanup"]

    assert Enum.find(family["rules"], &(&1["hold"] == "once")) == %{
             "constructor" => "publish",
             "hold" => "once",
             "while" => [],
             "until" => ["drained"],
             "node" => "once"
           }

    [temporal] = family["temporals"]
    assert temporal["name"] == "publish-after-drain"
    assert temporal["result"] == "holds"
    assert temporal["states"] == 999
    assert temporal["transitions"] == 2711

    assert {:ok, text} = Muro.emit_mermaid("examples/keyed-publish.muro")

    assert text ==
             """
             flowchart LR
               publish(["publish"])
               publish -- until --> cleanup
               drained -- until --> publish
             """

    assert {:ok, book} =
             Parser.parse("""
             data Event : Type where
               init : Event
             family slots : wire per key of Event
               init never held
             """)

    assert {:ok, plain} = FamilyOutline.json(book)
    refute plain =~ "\"node\""
    refute plain =~ "\"once\""
    assert {:ok, diagram} = FamilyOutline.mermaid(book)
    refute diagram =~ "(["
  end

  test "go refuses a family that has a for every key step" do
    assert Muro.emit_go("examples/keyed-publish.muro") == {:error, "go: unsupported family"}
  end

  test "close, arrive, drop, and revert agree with Step", %{disp: disp} do
    {st, dst} = boot(disp)
    assert waiting(disp, st, dst, 0) == {:ok, %{closed: false, keys: []}}

    assert {:ok, [{0, :once, :publish}], st} = Step.close_keys(st, @rules)
    assert {:ok, [{0, :once, :publish}], dst} = disp.close_keys(dst)
    agree(disp, st, dst)
    assert once_phase(st, dst) == :open
    assert waiting(disp, st, dst, 0) == {:error, {:opened, 0}}

    assert {:ok, st} = Step.close_keys(st, @rules)
    assert {:ok, dst} = disp.close_keys(dst)
    agree(disp, st, dst)
    assert {:error, {:closed, "a"}} = Step.arrive(st, "a", :drained, 0, @rules)
    assert {:error, {:closed, "a"}} = disp.arrive(dst, "a", :drained, 0)

    assert {:ok, [], st} = Step.resolve(st, 0, @rules)
    assert {:ok, [], dst} = disp.resolved(dst, 0)
    agree(disp, st, dst)
    assert once_phase(st, dst) == :resolved
    assert waiting(disp, st, dst, 0) == {:error, {:resolved, 0}}

    {st, dst} = boot(disp)
    {st, dst} = arrive(disp, st, dst, "a", :cleanup, 0, :held, 1)
    assert waiting(disp, st, dst, 1) == {:ok, %{kinds: [:publish], ids: []}}
    {st, dst} = close_ok(disp, st, dst)
    assert once_phase(st, dst) == :held
    assert waiting(disp, st, dst, 0) == {:ok, %{closed: true, keys: ["a"]}}
    {st, dst} = arrive(disp, st, dst, "a", :cleanup, 1, :held, 2)
    arrive_error(disp, st, dst, "b", :drained, 0, {:closed, "b"})

    {st, dst} = boot(disp)
    {st, dst} = arrive(disp, st, dst, "a", :drained, 0, :open, 1)
    drop_error(disp, st, dst, "a", {:live, "a"})
    {st, dst} = resolve(disp, st, dst, 1, [])
    {st, dst} = drop_ok(disp, st, dst)
    refute Map.has_key?(st.members, "a")
    refute Map.has_key?(dst.members, "a")
    {_st, _dst} = arrive(disp, st, dst, "a", :drained, 0, :open, 2)

    {st, dst} = boot(disp)
    {st, dst} = arrive(disp, st, dst, "a", :cleanup, 0, :held, 1)
    {st, dst} = withdraw(disp, st, dst, 1, [])
    {st, dst} = close_ok(disp, st, dst)
    assert once_phase(st, dst) == :held
    assert waiting(disp, st, dst, 0) == {:ok, %{closed: true, keys: ["a"]}}
    {st, dst} = drop_open(disp, st, dst, [{0, :once, :publish}])
    assert once_phase(st, dst) == :open
    assert st.members == %{}

    {st, dst} = boot(disp)
    {st, dst} = arrive(disp, st, dst, "a", :drained, 0, :open, 1)
    {st, dst} = resolve(disp, st, dst, 1, [])
    {st, dst} = arrive(disp, st, dst, "a", :cleanup, 1, :held, 2)
    {st, dst} = close_open(disp, st, dst, [{0, :once, :publish}])
    assert once_phase(st, dst) == :open
    {st, dst} = drop_ok(disp, st, dst)
    assert Enum.any?(Step.snapshot(st, @rules), &(&1.kind == :cleanup and &1.phase == :held))
    revert_error(disp, st, dst, 1, {:held_by, [0]})

    {st, dst} = boot(disp)
    {st, dst} = arrive(disp, st, dst, "a", :drained, 0, :open, 1)
    {st, dst} = resolve(disp, st, dst, 1, [])
    {st, dst} = revert_ok(disp, st, dst, 1)
    assert once_phase(st, dst) == :held
    assert Enum.any?(Step.snapshot(st, @rules), &(&1.id == 1 and &1.phase == :open))

    {st, dst} = boot(disp)
    {st, dst} = arrive(disp, st, dst, "b", :drained, 0, :open, 1)
    {st, dst} = arrive(disp, st, dst, "a", :cleanup, 0, :held, 2)
    assert waiting(disp, st, dst, 0) == {:ok, %{closed: false, keys: ["a", "b"]}}
    {st, dst} = resolve(disp, st, dst, 1, [])
    assert waiting(disp, st, dst, 0) == {:ok, %{closed: false, keys: ["a"]}}

    {st, dst} = boot(disp)
    {st, dst} = arrive(disp, st, dst, "a", :drained, 0, :open, 1)
    {st, dst} = resolve(disp, st, dst, 1, [])
    {st, dst} = arrive(disp, st, dst, "b", :drained, 0, :open, 2)
    {st, dst} = resolve(disp, st, dst, 2, [])
    {st, dst} = arrive(disp, st, dst, "a", :cleanup, 1, :held, 3)
    {st, dst} = close_open(disp, st, dst, [{0, :once, :publish}])
    {st, dst} = resolve(disp, st, dst, 0, [{3, "a", :cleanup}])
    assert once_phase(st, dst) == :resolved
    assert Enum.any?(Step.snapshot(st, @rules), &(&1.id == 3 and &1.phase == :open))
    assert waiting(disp, st, dst, 3) == {:error, {:opened, 3}}
    assert waiting(disp, st, dst, 1) == {:error, {:unknown, 1}}
    assert waiting(disp, st, dst, 2) == {:error, {:unknown, 2}}
    assert waiting(disp, st, dst, 0) == {:error, {:resolved, 0}}
  end

  test "a family without may revert still opens the step" do
    dir = System.tmp_dir!() |> Path.join("muro-once-plain-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, "plain.muro")

    File.write!(path, """
    data Step : Type where
      drained : Step
      cleanup : Step

    data Report : Type where
      ok : Report

    session task-work := send Report end
    session server-wait := recv Report end

    conform task : task-work := put ok done

    conform server : server-wait :=
      get (r : Report) done

    meet deploy : server with task buffer 1

    family rollout : deploy per key of Step
      drained never held
      cleanup held until publish resolved
      publish once, held until drained resolved for every key

    temporal publish-after-drain : rollout :=
      forall (k : key). always (((opened publish) and (member k)) implies (some_resolved k drained))
    """)

    assert Muro.check_file(path) == :ok

    assert "publish: an empty closed set opens it" in Check.temporal_lines()

    assert Enum.any?(
             Check.temporal_lines(),
             &(&1 =~ "temporal publish-after-drain: holds in")
           )

    parent = Module.concat(["OncePlain#{System.unique_integer([:positive])}"])
    assert {:ok, src} = Muro.emit_fsm(path, parent)
    {mods, diags} = Code.with_diagnostics(fn -> Code.compile_string(src) end)
    assert unexpected_warnings(diags) == []
    disp = Module.concat(parent, Rollout)
    assert disp in Enum.map(mods, &elem(&1, 0))
    refute function_exported?(disp, :revert, 2)

    rules = @plain
    {st, dst} = boot(disp, rules)
    {st, dst} = close_open(disp, st, dst, [{0, :once, :publish}], rules)
    assert once_phase(st, dst) == :open
    arrive_error(disp, st, dst, "a", :drained, 0, {:closed, "a"}, rules)

    {st, dst} = boot(disp, rules)
    {st, dst} = arrive(disp, st, dst, "a", :drained, 0, :open, 1, rules)
    drop_error(disp, st, dst, "a", {:live, "a"}, rules)
    {st, dst} = resolve(disp, st, dst, 1, [], rules)
    {st, dst} = close_open(disp, st, dst, [{0, :once, :publish}], rules)
    {st, dst} = arrive(disp, st, dst, "a", :cleanup, 1, :held, 2, rules)
    {st, _dst} = drop_ok(disp, st, dst, rules)
    assert Enum.any?(Step.snapshot(st, rules), &(&1.kind == :cleanup and &1.phase == :held))

    {st, dst} = boot(disp, rules)
    {st, dst} = arrive(disp, st, dst, "a", :cleanup, 0, :held, 1, rules)
    {st, dst} = withdraw(disp, st, dst, 1, [], rules)
    {st, dst} = close_ok(disp, st, dst, rules)
    assert once_phase(st, dst) == :held
    {st, dst} = drop_open(disp, st, dst, [{0, :once, :publish}], rules)
    assert once_phase(st, dst) == :open

    {st, dst} = boot(disp, rules)
    {st, dst} = arrive(disp, st, dst, "a", :drained, 0, :open, 1, rules)
    {st, dst} = resolve(disp, st, dst, 1, [], rules)
    {st, dst} = drop_ok(disp, st, dst, rules)
    refute Map.has_key?(st.members, "a")
    {_st, _dst} = arrive(disp, st, dst, "a", :drained, 0, :open, 2, rules)
  end

  test "a family without the step has no close_keys" do
    assert Step.close_keys(:nope, %{drained: :never}) == {:error, {:unmarked, :once}}
    assert Step.close_keys(Step.empty(), %{}) == {:error, {:unmarked, :once}}

    bad = %{next: 0, tick: 0, rows: [], departed: %{}, floor: -1}
    assert Step.close_keys(bad, @rules) == {:error, {:state, bad}}
  end

  defp boot(disp, rules \\ @rules) do
    st = Step.boot(@once)
    dst = disp.new()
    agree(disp, st, dst, rules)
    {st, dst}
  end

  defp agree(disp, st, dst, rules \\ @rules) do
    snap = Step.snapshot(st, rules)
    assert snap == disp.snapshot(dst)
    assert st.closed == dst.closed
    assert st.members == dst.members
    assert Map.get(st, :kinds, %{}) == Map.get(dst, :kinds, %{})

    for row <- snap do
      assert Step.waiting_on(st, row.id, rules) == disp.waiting_on(dst, row.id)
    end
  end

  defp once_phase(st, dst) do
    assert %{0 => %{phase: phase}} = st.once
    assert %{0 => {:publish, :drained, ^phase}} = dst.once
    phase
  end

  defp waiting(disp, st, dst, id, rules \\ @rules) do
    answer = Step.waiting_on(st, id, rules)
    assert answer == disp.waiting_on(dst, id)
    answer
  end

  defp arrive(disp, st, dst, key, kind, index, phase, id, rules \\ @rules) do
    assert {:ok, ^phase, ^id, st} = Step.arrive(st, key, kind, index, rules)
    assert {^phase, ^id, dst} = disp.arrive(dst, key, kind, index)
    agree(disp, st, dst, rules)
    {st, dst}
  end

  defp arrive_error(disp, st, dst, key, kind, index, reason, rules \\ @rules) do
    assert {:error, ^reason} = Step.arrive(st, key, kind, index, rules)
    assert {:error, ^reason} = disp.arrive(dst, key, kind, index)
    agree(disp, st, dst, rules)
  end

  defp resolve(disp, st, dst, id, released, rules \\ @rules) do
    assert {:ok, ^released, st} = Step.resolve(st, id, rules)
    assert {:ok, ^released, dst} = disp.resolved(dst, id)
    agree(disp, st, dst, rules)
    {st, dst}
  end

  defp withdraw(disp, st, dst, id, released, rules \\ @rules) do
    assert {:ok, ^released, st} = Step.withdraw(st, id, rules)
    assert {:ok, ^released, dst} = disp.withdraw(dst, id)
    agree(disp, st, dst, rules)
    {st, dst}
  end

  defp close_ok(disp, st, dst, rules \\ @rules) do
    assert {:ok, st} = Step.close_keys(st, rules)
    assert {:ok, dst} = disp.close_keys(dst)
    agree(disp, st, dst, rules)
    {st, dst}
  end

  defp close_open(disp, st, dst, released, rules \\ @rules) do
    assert {:ok, ^released, st} = Step.close_keys(st, rules)
    assert {:ok, ^released, dst} = disp.close_keys(dst)
    agree(disp, st, dst, rules)
    {st, dst}
  end

  defp drop_ok(disp, st, dst, rules \\ @rules) do
    assert {:ok, st} = Step.drop_key(st, "a")
    assert {:ok, dst} = disp.drop_key(dst, "a")
    agree(disp, st, dst, rules)
    {st, dst}
  end

  defp drop_open(disp, st, dst, released, rules \\ @rules) do
    assert {:ok, ^released, st} = Step.drop_key(st, "a")
    assert {:ok, ^released, dst} = disp.drop_key(dst, "a")
    agree(disp, st, dst, rules)
    {st, dst}
  end

  defp drop_error(disp, st, dst, key, reason, rules \\ @rules) do
    assert {:error, ^reason} = Step.drop_key(st, key)
    assert {:error, ^reason} = disp.drop_key(dst, key)
    agree(disp, st, dst, rules)
  end

  defp revert_ok(disp, st, dst, id, rules \\ @rules) do
    assert {:ok, st} = Step.revert(st, id, rules)
    assert {:ok, dst} = disp.revert(dst, id)
    agree(disp, st, dst, rules)
    {st, dst}
  end

  defp revert_error(disp, st, dst, id, reason, rules \\ @rules) do
    assert {:error, ^reason} = Step.revert(st, id, rules)
    assert {:error, ^reason} = disp.revert(dst, id)
    agree(disp, st, dst, rules)
  end

  defp unexpected_warnings(diags) do
    diags
    |> Enum.filter(&(match?(%{severity: :warning}, &1) or match?({:warning, _}, &1)))
    |> Enum.reject(fn diag ->
      text = warning_text(diag)
      text =~ "landed/" or text =~ "stepped/"
    end)
  end

  defp warning_text(%{message: message}), do: to_string(message)
  defp warning_text({:warning, message}), do: to_string(message)
  defp warning_text(other), do: inspect(other)
end
