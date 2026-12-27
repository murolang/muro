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
    assert {:ok, src} = Muro.emit_file("examples/keyed-publish.muro", parent)
    assert src =~ "def close_keys(state)"
    assert src =~ "closed: false"
    assert src =~ "once_met?(st"
    assert src =~ "{:error, {:closed, key}}"

    {mods, diags} = Code.with_diagnostics(fn -> Code.compile_string(src) end)

    assert unexpected_warnings(diags) == []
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
             "publish: for every key holds by the hold rule (Muro.Family.Unified.once-every-obligation)",
             "temporal publish-after-drain: holds by the hold rule (Muro.Family.Unified.once-every-open)"
           ]
  end

  test "the family view draws publish and both until edges" do
    assert {:ok, book} = Parser.parse(File.read!("examples/keyed-publish.muro"))
    assert {:ok, view} = Muro.Family.view(book, "rollout")

    assert Enum.map(view.nodes, &{&1.ctor, &1.mark}) == [
             {"drained", :never},
             {"cleanup", "named"},
             {"publish", :once}
           ]

    assert Enum.find(view.nodes, &(&1.ctor == "drained")).doc ==
             "no run started before the release is still open"

    assert Enum.find(view.nodes, &(&1.ctor == "cleanup")).doc ==
             "the worker drops the old call"

    assert Enum.find(view.nodes, &(&1.ctor == "publish")).doc ==
             "announce the release once every key has drained"

    assert Enum.find(view.nodes, &(&1.ctor == "publish")).node == "once"

    assert Enum.map(view.edges, &{&1.from, &1.kind, &1.to, Map.get(&1, :every)}) == [
             {"publish", :until, "cleanup", nil},
             {"drained", :until, "publish", true}
           ]

    assert {:ok, text} = FamilyOutline.mermaid(book)

    mermaid =
      Regex.scan(~r/(\S+) -- \w+ --> (\S+)/, text)
      |> Enum.map(fn [_, from, to] -> {from, to} end)

    assert Enum.map(view.edges, &{&1.from, &1.to}) == mermaid
  end

  test "trace_run holds publish until the set is closed, then opens it" do
    assert {:ok, book} = Parser.parse(File.read!("examples/keyed-publish.muro"))

    events = [
      {:arrive, "site-a", "drained", 0},
      {:arrive, "site-a", "cleanup", 1},
      {:arrive, "site-b", "drained", 0},
      {:resolved, 1},
      {:resolved, 3},
      {:close_keys},
      {:resolved, 0}
    ]

    assert {:ok, mid} = Muro.Family.trace_run(book, "rollout", Enum.take(events, 3))
    assert [%{phase: :held, waiting_on: %{closed: false, keys: ["site-a", "site-b"]}}] = mid.once

    assert {:ok, drained} = Muro.Family.trace_run(book, "rollout", Enum.take(events, 5))
    assert [%{phase: :held, waiting_on: %{closed: false, keys: []}}] = drained.once

    assert {:ok, opened} = Muro.Family.trace_run(book, "rollout", Enum.take(events, 6))
    assert [%{phase: :open} = step] = opened.once
    refute Map.has_key?(step, :waiting_on)

    assert {:ok, done} = Muro.Family.trace_run(book, "rollout", events)
    assert [%{phase: :resolved}] = done.once

    assert {:ok, []} = Muro.Family.trace_picture(book, "rollout", [])

    assert {:error, %{reason: {:step, {:close_keys}}}} =
             Muro.Family.trace_picture(book, "rollout", [{:close_keys}])
  end

  test "trace_run spells a once step whose atom is not the book name" do
    src = """
    data Step : Type where
      drained : Step
    family rollout : slot per key of Step
      drained never held
      roll-out once doc "the hyphen", held until drained resolved for every key
      o'clock once doc "the mark", held until drained resolved for every key
    """

    assert {:ok, book} = Parser.parse(src)
    assert {:ok, view} = Muro.Family.view(book, "rollout")
    assert {:ok, %{once: steps}} = Muro.Family.trace_run(book, "rollout", [])

    for {name, doc} <- [{"roll-out", "the hyphen"}, {"o'clock", "the mark"}] do
      assert [%{kind: ^name}] = Enum.filter(steps, &(&1.kind == name))
      node = Enum.find(view.nodes, &(&1.ctor == name))
      assert node.node == "once"
      assert node.doc == doc
    end

    refute Enum.any?(steps, &(&1.kind == "roll_out"))
    refute Enum.any?(steps, &String.starts_with?(to_string(&1.kind), "muro__"))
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

    assert Enum.find(family["rules"], &(&1["constructor"] == "drained"))["doc"] ==
             "no run started before the release is still open"

    assert Enum.find(family["rules"], &(&1["constructor"] == "cleanup"))["doc"] ==
             "the worker drops the old call"

    assert Enum.find(family["rules"], &(&1["hold"] == "once")) == %{
             "constructor" => "publish",
             "hold" => "once",
             "while" => [],
             "until" => ["drained"],
             "node" => "once",
             "doc" => "announce the release once every key has drained"
           }

    [temporal] = family["temporals"]
    assert temporal["name"] == "publish-after-drain"
    assert temporal["result"] == "holds"
    assert temporal["states"] == nil
    assert temporal["transitions"] == nil
    assert temporal["lemma"] == "Muro.Family.Unified.once-every-open"

    assert {:ok, text} = Muro.emit_mermaid("examples/keyed-publish.muro")

    assert text ==
             """
             flowchart LR
               drained["drained<br/>no run started before the release is still open"]
               cleanup["cleanup<br/>the worker drops the old call"]
               publish(["publish<br/>announce the release once every key has drained"])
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

  test "go emits a family that has a for every key step" do
    assert {:ok, [file]} = Muro.emit_go("examples/keyed-publish.muro")
    src = File.read!(file)
    File.rm!(file)
    assert src =~ "func (s *Rollout) CloseKeys() ([]Released, error)"
    assert src =~ "func (s *Rollout) ResolveOnce(id int) ([]Released, error)"
    assert src =~ "func (s *Rollout) WaitingOnce(id int) (bool, []string, error)"
    assert src =~ "func (s *Rollout) DropKey(key string) ([]Released, error)"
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
             &(&1 ==
                 "temporal publish-after-drain: holds by the hold rule (Muro.Family.Unified.once-every-open)")
           )

    parent = Module.concat(["OncePlain#{System.unique_integer([:positive])}"])
    assert {:ok, src} = Muro.emit_file(path, parent)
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

  test "a once step with no named hold emits, and close_keys opens it" do
    dir = System.tmp_dir!() |> Path.join("muro-once-never-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, "never.muro")

    File.write!(path, """
    data Step : Type where
      drained : Step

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
      publish once, held until drained resolved for every key
    """)

    assert Muro.check_file(path) == :ok
    assert "publish: once, held until drained resolved for every key" in Check.temporal_lines()
    assert "publish: an empty closed set opens it" in Check.temporal_lines()

    parent = Module.concat(["OnceNever#{System.unique_integer([:positive])}"])
    assert {:ok, src} = Muro.emit_file(path, parent)
    refute src =~ "once_met?"
    assert src =~ "def close_keys(state)"
    {mods, diags} = Code.with_diagnostics(fn -> Code.compile_string(src) end)
    assert unexpected_warnings(diags) == []
    disp = Module.concat(parent, Rollout)
    assert disp in Enum.map(mods, &elem(&1, 0))

    rules = %{
      :drained => :never,
      :publish => {:once, %{until: :drained}}
    }

    assert :ok = disp.check_trace([{:close_keys}])

    {st, dst} = boot(disp, rules)
    {st, dst} = close_open(disp, st, dst, [{0, :once, :publish}], rules)
    assert once_phase(st, dst) == :open
    arrive_error(disp, st, dst, "a", :drained, 0, {:closed, "a"}, rules)

    {st, dst} = boot(disp, rules)
    {st, dst} = arrive(disp, st, dst, "a", :drained, 0, :open, 1, rules)
    {st, dst} = resolve(disp, st, dst, 1, [], rules)
    {st, dst} = close_open(disp, st, dst, [{0, :once, :publish}], rules)
    assert once_phase(st, dst) == :open
  end

  test "give-up after the close opens the once step when every member is done" do
    src = """
    data Step : Type where
      drained : Step

    data Report : Type where
      ok : Report

    session task-work := send Report end
    session server-wait := recv Report end

    conform task : task-work := put ok done

    conform server : server-wait :=
      get (r : Report) done
      fail
        done

    meet deploy : server with task may fail buffer 1

    family rollout : deploy per key of Step
      drained never held
      publish once, held until drained resolved for every key
    """

    assert {:ok, book} = Parser.parse(src)
    family = Enum.find(book, &(&1.kind == :family))
    assert {:ok, search} = Graph.prepare(book, family)
    g = search.g
    assert Graph.obligation_ok?(search)

    ups =
      for {src_state, steps} <- Graph.edge_table(search),
          {{:give_up, id}, dest} <- steps,
          do: {src_state, id, dest}

    assert ups != []

    assert Enum.any?(ups, fn {src_state, _id, dest} ->
             not closed_flag?(g, src_state) and once_at(g, src_state, "publish") == :held and
               once_at(g, dest, "publish") == :held
           end)

    assert Enum.any?(ups, fn {src_state, _id, dest} ->
             closed_flag?(g, src_state) and once_at(g, src_state, "publish") == :held and
               once_at(g, dest, "publish") == :open
           end)

    assert Enum.any?(ups, fn {src_state, id, dest} ->
             closed_flag?(g, src_state) and once_at(g, src_state, "publish") == :held and
               once_at(g, dest, "publish") == :held and other_member_unresolved?(g, src_state, id)
           end)
  end

  test "two once steps open independently when their own kinds are done" do
    dir = System.tmp_dir!() |> Path.join("muro-once-pair-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, "pair.muro")

    src = """
    data Step : Type where
      left : Step
      right : Step

    data Report : Type where
      ok : Report

    session task-work := send Report end
    session server-wait := recv Report end

    conform task : task-work := put ok done

    conform server : server-wait :=
      get (r : Report) done

    meet deploy : server with task buffer 1

    family rollout : deploy per key of Step
      left never held
      right never held
      publish once, held until left resolved for every key
      announce once, held until right resolved for every key
    """

    File.write!(path, src)
    assert Muro.check_file(path) == :ok
    assert "publish: once, held until left resolved for every key" in Check.temporal_lines()
    assert "announce: once, held until right resolved for every key" in Check.temporal_lines()
    assert "publish: an empty closed set opens it" in Check.temporal_lines()
    assert "announce: an empty closed set opens it" in Check.temporal_lines()

    parent = Module.concat(["OncePair#{System.unique_integer([:positive])}"])
    assert {:ok, emitted} = Muro.emit_file(path, parent)
    {mods, diags} = Code.with_diagnostics(fn -> Code.compile_string(emitted) end)
    assert unexpected_warnings(diags) == []
    disp = Module.concat(parent, Rollout)
    assert disp in Enum.map(mods, &elem(&1, 0))

    rules = %{
      :left => :never,
      :right => :never,
      :publish => {:once, %{until: :left}},
      :announce => {:once, %{until: :right}}
    }

    once = [
      %{name: :publish, until: :left},
      %{name: :announce, until: :right}
    ]

    st = Step.boot(once)
    dst = disp.new()
    agree(disp, st, dst, rules)
    {st, dst} = close_open(disp, st, dst, [{0, :once, :publish}, {1, :once, :announce}], rules)
    assert step_phases(st, dst) == %{0 => :open, 1 => :open}

    st = Step.boot(once)
    dst = disp.new()
    {st, dst} = arrive(disp, st, dst, "a", :left, 0, :open, 2, rules)
    {st, dst} = resolve(disp, st, dst, 2, [], rules)
    {st, dst} = close_open(disp, st, dst, [{0, :once, :publish}], rules)
    assert step_phases(st, dst) == %{0 => :open, 1 => :held}
    {st, dst} = arrive(disp, st, dst, "a", :right, 1, :open, 3, rules)
    {st, dst} = resolve(disp, st, dst, 3, [{1, :once, :announce}], rules)
    assert step_phases(st, dst) == %{0 => :open, 1 => :open}

    st = Step.boot(once)
    dst = disp.new()
    {st, dst} = arrive(disp, st, dst, "a", :right, 0, :open, 2, rules)
    {st, dst} = resolve(disp, st, dst, 2, [], rules)
    {st, dst} = close_open(disp, st, dst, [{1, :once, :announce}], rules)
    assert step_phases(st, dst) == %{0 => :held, 1 => :open}

    assert {:ok, book} = Parser.parse(src)
    family = Enum.find(book, &(&1.kind == :family))
    assert {:ok, search} = Graph.prepare(book, family)
    g = search.g
    assert Graph.obligation_ok?(search)

    assert Enum.any?(search.states, fn state ->
             once_at(g, state, "publish") == :open and once_at(g, state, "announce") == :held
           end)

    assert Enum.any?(search.states, fn state ->
             once_at(g, state, "publish") == :held and once_at(g, state, "announce") == :open
           end)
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

  defp step_phases(st, dst) do
    got =
      Map.new(st.once, fn {id, %{name: name, until: until, phase: phase}} ->
        {id, {name, until, phase}}
      end)

    assert got == dst.once
    Map.new(got, fn {id, {_name, _until, phase}} -> {id, phase} end)
  end

  defp once_at(g, state, name) do
    step = Enum.find(g.once, &(&1.name == name))
    elem(state, step.slot)
  end

  defp closed_flag?(g, state), do: elem(state, length(g.instances)) == true

  defp other_member_unresolved?(g, state, id) do
    inst = Enum.find(g.instances, &(&1.id == id))
    word = elem(state, length(g.instances) + 1)

    Enum.any?(g.instances, fn other ->
      other.id != id and other.key != inst.key and other.kind == inst.kind and
        member_bit?(g, word, other.key) and
        Graph.phase(state, other.id) not in [:resolved, :gave_up]
    end)
  end

  defp member_bit?(g, word, key) do
    i = Enum.find_index(g.keys, &(&1 == key))
    Bitwise.band(word, Bitwise.bsl(1, i)) != 0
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
    Enum.filter(diags, &(match?(%{severity: :warning}, &1) or match?({:warning, _}, &1)))
  end
end
