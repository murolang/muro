defmodule Muro.FamilySnapshotTest do
  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  alias Muro.{Check, Parser}
  alias Muro.Family.Step

  @moduletag timeout: 180_000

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
    registry : Step
    front : Step
    worker : Step
    drained : Step
    cleanup : Step
  #{@meet}
  family rollout : deploy per key of Step may revert
    registry never held
    front never held
    worker held until registry resolved, front resolved
    drained held until worker resolved
    cleanup held until drained resolved
  """

  @rules %{
    {:mark, :revert} => true,
    registry: :never,
    front: :never,
    worker: {:named, %{while: [], until: [:registry, :front]}},
    drained: {:named, %{while: [], until: [:worker]}},
    cleanup: {:named, %{while: [], until: [:drained]}}
  }

  @unmarked_rules Map.delete(@rules, {:mark, :revert})

  @rollout_json """
  {
    "families": [
      {
        "name": "rollout",
        "range": "meeting",
        "subject": "deploy",
        "kind": "Step",
        "constructors": [
          "registry",
          "front",
          "worker",
          "drained",
          "cleanup"
        ],
        "rules": [
          {
            "constructor": "registry",
            "hold": "never",
            "while": [],
            "until": []
          },
          {
            "constructor": "front",
            "hold": "never",
            "while": [],
            "until": []
          },
          {
            "constructor": "worker",
            "hold": "named",
            "while": [],
            "until": [
              "registry",
              "front"
            ]
          },
          {
            "constructor": "drained",
            "hold": "named",
            "while": [],
            "until": [
              "worker"
            ]
          },
          {
            "constructor": "cleanup",
            "hold": "named",
            "while": [],
            "until": [
              "drained"
            ]
          }
        ],
        "marks": {
          "redeliver": false,
          "revert": true
        },
        "contracts": [],
        "temporals": []
      }
    ]
  }
  """

  @rollout_mmd """
  flowchart LR
    registry -- until --> worker
    front -- until --> worker
    worker -- until --> drained
    drained -- until --> cleanup
  """

  @holds_json """
  {
    "families": [
      {
        "name": "slots",
        "range": "meeting",
        "subject": "deploy",
        "kind": "Step",
        "constructors": [
          "early",
          "wide"
        ],
        "rules": [
          {
            "constructor": "early",
            "hold": "earlier",
            "while": [],
            "until": []
          },
          {
            "constructor": "wide",
            "hold": "any",
            "while": [],
            "until": []
          }
        ],
        "marks": {
          "redeliver": true,
          "revert": false
        },
        "contracts": [],
        "temporals": []
      }
    ]
  }
  """

  # Those characters are not identifiers, so this golden is the outline of a built book.
  # ~S keeps the two-character JSON escapes as written.
  @escape_raw "say \"hi\"\\\n\t" <> <<1>>
  @escape_json ~S"""
  {
    "families": [
      {
        "name": "say \"hi\"\\\n\t\u0001",
        "range": "meeting",
        "subject": "deploy",
        "kind": "Kind",
        "constructors": [
          "say \"hi\"\\\n\t\u0001"
        ],
        "rules": [
          {
            "constructor": "say \"hi\"\\\n\t\u0001",
            "hold": "never",
            "while": [],
            "until": []
          }
        ],
        "marks": {
          "redeliver": false,
          "revert": false
        },
        "contracts": [],
        "temporals": []
      }
    ]
  }
  """

  test "snapshot lists the rollout rows, and the two readers agree" do
    {disp, _parent, emitted} = compile!(@rollout, Rollout)
    assert emitted =~ "def snapshot(state)"
    assert emitted =~ "phases = [:open, :held, :resolved]"

    assert Step.snapshot(Step.empty(), @rules) == []
    assert disp.snapshot(disp.new()) == []

    trace = [
      {:arrive, "a", :registry, 0},
      {:arrive, "a", :front, 1},
      {:arrive, "a", :worker, 2},
      {:resolved, 0}
    ]

    {st, dst} =
      Enum.reduce(trace, {Step.empty(), disp.new()}, fn act, {st, dst} ->
        {st2, s} = step_act(st, act, @rules)
        {dst2, d} = disp_act(disp, dst, act)
        assert s == d
        assert Step.snapshot(st2, @rules) == disp.snapshot(dst2)
        {st2, dst2}
      end)

    assert Step.snapshot(st, @rules) == [
             %{id: 0, key: "a", kind: :registry, index: 0, phase: :resolved},
             %{id: 1, key: "a", kind: :front, index: 1, phase: :open},
             %{
               id: 2,
               key: "a",
               kind: :worker,
               index: 2,
               phase: :held,
               waiting_on: %{kinds: [:front], ids: [1]}
             }
           ]

    assert disp.snapshot(dst) == Step.snapshot(st, @rules)

    {st, s} = step_act(st, {:withdraw, 2}, @rules)
    {dst, d} = disp_act(disp, dst, {:withdraw, 2})
    assert s == d

    withdrawn = [
      %{id: 0, key: "a", kind: :registry, index: 0, phase: :resolved},
      %{id: 1, key: "a", kind: :front, index: 1, phase: :open},
      %{id: 2, key: "a", kind: :worker, index: 2, phase: :withdrawn}
    ]

    assert Step.snapshot(st, @rules) == withdrawn
    assert disp.snapshot(dst) == withdrawn
    assert st.withdrawn[2] == {"a", 2, :worker}
    assert dst.withdrawn[2] == {"a", 2, :worker}
    refute Map.has_key?(hd(Enum.reverse(withdrawn)), :waiting_on)
  end

  test "snapshot omits a withdrawn id after drop_key and after skip_below" do
    {disp, _parent, _emitted} = compile!(@rollout, Rollout)

    trace = [
      {:arrive, "a", :registry, 0},
      {:arrive, "a", :front, 1},
      {:arrive, "a", :worker, 2},
      {:resolved, 0},
      {:withdraw, 2}
    ]

    {held, held_d} = drive(disp, trace)
    assert snapshot_ids(held) == [0, 1, 2]

    {opened, s} = step_act(held, {:resolved, 1}, @rules)
    {opened_d, d} = disp_act(disp, held_d, {:resolved, 1})
    assert s == d

    assert {:ok, dropped} = Step.drop_key(opened, "a")
    assert {:ok, dropped_d} = disp.drop_key(opened_d, "a")
    assert Step.snapshot(dropped, @rules) == disp.snapshot(dropped_d)
    assert snapshot_ids(dropped) == []

    {again, again_d} = drive(disp, trace)
    assert {:ok, floored} = Step.skip_below(again, 2)
    assert {:ok, floored_d} = disp.skip_below(again_d, 2)
    assert Step.snapshot(floored, @rules) == disp.snapshot(floored_d)
    assert snapshot_ids(floored) == [1]
  end

  test "a bad snapshot state is an error and does not raise" do
    assert Step.snapshot(:no, %{}) == {:error, {:state, :no}}
    assert Step.snapshot(Step.empty(), :no) == {:error, {:state, Step.empty()}}

    bad_row = %{Step.empty() | next: 1, rows: [%{id: 0}]}
    assert Step.snapshot(bad_row, @rules) == {:error, {:state, bad_row}}

    resolved = %{
      Step.empty()
      | next: 1,
        rows: [%{key: "a", index: 0, id: 0, kind: :registry, phase: :resolved}]
    }

    assert Step.snapshot(resolved, @unmarked_rules) == {:error, {:state, resolved}}

    assert Step.snapshot(resolved, @rules) == [
             %{id: 0, key: "a", kind: :registry, index: 0, phase: :resolved}
           ]

    dup = %{
      Step.empty()
      | next: 2,
        rows: [
          %{key: "a", index: 1, id: 0, kind: :front, phase: :open},
          %{key: "b", index: 0, id: 0, kind: :registry, phase: :open}
        ]
    }

    assert Step.snapshot(dup, @rules) == {:error, {:state, dup}}

    pair = Map.put(Step.empty(), :withdrawn, %{0 => {"a", 0}}) |> Map.put(:next, 1)
    assert Step.snapshot(pair, @rules) == {:error, {:state, pair}}

    collide =
      %{
        Step.empty()
        | next: 1,
          rows: [%{key: "a", index: 0, id: 0, kind: :registry, phase: :open}]
      }
      |> Map.put(:withdrawn, %{0 => {"a", 0, :registry}})

    assert Step.snapshot(collide, @rules) == {:error, {:state, collide}}

    held_never = %{
      Step.empty()
      | next: 1,
        rows: [%{key: "a", index: 0, id: 0, kind: :registry, phase: :held}]
    }

    assert {:error, {:state, ^held_never}} = Step.snapshot(held_never, @rules)

    {disp, _parent, _} = compile!(@rollout, Rollout)
    assert disp.snapshot(:bad) == {:error, {:state, :bad}}
    assert disp.snapshot(disp.new()) == []

    state = disp.new()
    assert {:held, 0, state} = disp.arrive(state, "a", :worker, 0)
    assert {:ok, [], state} = disp.withdraw(state, 0)
    broken = put_in(state.withdrawn[0], {"a", 0})
    assert {:error, {:state, _}} = disp.snapshot(broken)
  end

  test "an unmarked dispatcher gains snapshot and not the resolved phase" do
    src = String.replace(@rollout, " may revert", "")
    {disp, _parent, emitted} = compile!(src, Rollout)
    assert emitted =~ "def snapshot(state)"
    assert emitted =~ "phases = [:open, :held]"
    refute emitted =~ "phase in [:open, :held, :resolved]"
    refute emitted =~ "def revert("
    assert disp.snapshot(disp.new()) == []

    assert {:error, {:state, _}} =
             Step.snapshot(
               %{
                 Step.empty()
                 | next: 1,
                   rows: [%{key: "a", index: 0, id: 0, kind: :registry, phase: :resolved}]
               },
               @unmarked_rules
             )
  end

  test "family-json and mermaid of the rollout book are the golden texts" do
    path = write_book(@rollout)
    assert {:ok, json} = Muro.emit_family_json(path)
    assert {:ok, mmd} = Muro.emit_mermaid(path)
    assert json == @rollout_json
    assert mmd == @rollout_mmd
    assert String.ends_with?(json, "\n")
    refute String.ends_with?(json, "\n\n")
    assert String.ends_with?(mmd, "\n")
    refute String.ends_with?(mmd, "\n\n")

    assert capture_emit(path, "family-json") == json
    assert capture_emit(path, "mermaid") == mmd

    for backend <- ["family-json", "mermaid"] do
      assert_raise Mix.Error, ~r/--node writes the placement calls/, fn ->
        Mix.Tasks.Muro.Emit.run([path, "--backend", backend, "--node", "a"])
      end

      assert_raise Mix.Error, ~r/--imports is only valid/, fn ->
        Mix.Tasks.Muro.Emit.run([path, "--backend", backend, "--imports"])
      end

      assert_raise Mix.Error, ~r/--impl is only valid/, fn ->
        Mix.Tasks.Muro.Emit.run([path, "--backend", backend, "--impl", "Host"])
      end

      assert_raise Mix.Error, ~r/--prefix is only valid/, fn ->
        Mix.Tasks.Muro.Emit.run([path, "--backend", backend, "--prefix", "admit_"])
      end

      assert_raise Mix.Error, ~r/--package is only valid/, fn ->
        Mix.Tasks.Muro.Emit.run([path, "--backend", backend, "--package", "roll"])
      end
    end
  end

  test "an empty book, an isolated node, a quoted name, and two families" do
    empty = write_book("def z : run Nat := 0\n")
    assert {:ok, json} = Muro.emit_family_json(empty)
    assert {:ok, mmd} = Muro.emit_mermaid(empty)
    assert json == "{\n  \"families\": []\n}\n"
    assert mmd == "\n"

    iso =
      kinds(~w(registry front worker)) <>
        @meet <>
        """
        family rollout : deploy per key of Step
          registry never held
          front never held
          worker held until front resolved
        """

    assert {:ok, text} = Muro.emit_mermaid(write_book(iso))

    assert text == """
           flowchart LR
             registry
             front -- until --> worker
           """

    hyphen =
      kinds(["go-live", "front"]) <>
        @meet <>
        """
        family rollout : deploy per key of Step
          go-live never held
          front held until go-live resolved
        """

    assert {:ok, text} = Muro.emit_mermaid(write_book(hyphen))

    assert text == """
           flowchart LR
             "go-live" -- until --> front
           """

    two =
      kinds(~w(front worker)) <>
        @meet <>
        """
        family one : deploy per key of Step
          front never held
          worker held until front resolved
        family two : deploy per key of Step
          front never held
          worker held while front unresolved
        """

    assert {:ok, text} = Muro.emit_mermaid(write_book(two))

    assert text == """
           %% family one
           flowchart LR
             front -- until --> worker

           %% family two
           flowchart LR
             front -- while --> worker
           """
  end

  test "a choreography family is a sequence diagram" do
    src = """
    choreography plan
      roles release, front
      release -> front : deploy
      front -> release : deployed
    family rollout : plan per key
    """

    path = write_book(src)
    assert :ok = Check.check_sig(parse!(src))
    assert {:ok, text} = Muro.emit_mermaid(path)

    assert text == """
           sequenceDiagram
             participant release
             participant front
             release->>front: deploy
             front->>release: deployed
           """

    assert {:ok, json} = Muro.emit_family_json(path)
    assert json =~ ~s("range": "choreography")
    assert json =~ ~s("subject": "plan")
    assert json =~ ~s("kind": null)
  end

  test "a choice is a note and then each branch" do
    src = """
    choreography plan
      roles release, front
      release chooses
        keep: release -> front : keep
        undo: release -> front : undo
    family rollout : plan per key
    """

    assert {:ok, text} = Muro.emit_mermaid(write_book(src))

    assert text == """
           sequenceDiagram
             participant release
             participant front
             Note over release: chooses keep
             release->>front: keep
             Note over release: chooses undo
             release->>front: undo
           """
  end

  test "a quoted mermaid id is a json string on one line" do
    raw = @escape_raw
    quoted = ~S("say \"hi\"\\\n\t\u0001")
    assert Jason.decode!(quoted) == raw

    book = [
      %{kind: :data, name: "Kind", ctors: [%{name: raw}, %{name: "front"}]},
      %{
        kind: :family,
        name: "rollout",
        meeting: "deploy",
        key: "Kind",
        rules: [%{ctor: "front", hold: {:named, %{while: [], until: [raw]}}}]
      }
    ]

    assert {:ok, text} = Muro.Emit.FamilyOutline.mermaid(book)

    assert text == """
           flowchart LR
             #{quoted} -- until --> front
           """

    plan = [
      %{
        kind: :choreography,
        name: "plan",
        roles: [raw, "front"],
        body: {:comm, raw, "front", "deploy", nil, :end}
      },
      %{kind: :family, name: "rollout", key: nil, meeting: "plan"}
    ]

    assert {:ok, seq} = Muro.Emit.FamilyOutline.mermaid(plan)

    assert seq == """
           sequenceDiagram
             participant #{quoted}
             participant front
             #{quoted}->>front: deploy
           """
  end

  test "a sequence label uses mermaid entity codes" do
    label = "a:b;c\r\n#58;"

    book = [
      %{
        kind: :choreography,
        name: "plan",
        roles: ["release", "front"],
        body: {:choice, "release", [{label, {:comm, "release", "front", label, nil, :end}}]}
      },
      %{kind: :family, name: "rollout", key: nil, meeting: "plan"}
    ]

    assert {:ok, text} = Muro.Emit.FamilyOutline.mermaid(book)

    assert text == """
           sequenceDiagram
             participant release
             participant front
             Note over release: chooses a#58;b#59;c#13;#10;#35;58#59;
             release->>front: a#58;b#59;c#13;#10;#35;58#59;
           """
  end

  test "a temporal that holds is in the family JSON" do
    src =
      kinds(~w(registry)) <>
        @meet <>
        """
        family tiny : deploy per key of Step
          registry never held
        contract tiny : in order
        temporal ordered : tiny := always true relies in order
        """

    assert {:ok, json} = Muro.emit_family_json(write_book(src))

    assert json =~ ~s("entry": "in order")
    assert json =~ ~s("skip": false)
    assert json =~ ~s("name": "ordered")
    assert json =~ ~s("result": "holds")
    assert json =~ ~s("detail": null)
    assert json =~ ~s("states": 40)
    assert json =~ ~s("transitions": 65)
    assert json =~ ~s("depends_on": "in order")
  end

  test "the encoder records a failing temporal without checking the book" do
    failing =
      kinds(~w(registry)) <>
        @meet <>
        """
        family tiny : deploy per key of Step
          registry never held
        temporal stuck : tiny := forall (k : key). always (some_resolved k registry)
        """

    book = parse!(failing)
    assert {:ok, text} = Muro.Emit.FamilyOutline.json(book)
    assert text =~ ~s("name": "stuck")
    assert text =~ ~s("result": "fails")
    assert text =~ ~s("states": null)
    assert text =~ ~s("transitions": null)
  end

  test "checked family-json emit refuses a failing temporal" do
    failing =
      kinds(~w(registry)) <>
        @meet <>
        """
        family tiny : deploy per key of Step
          registry never held
        temporal stuck : tiny := forall (k : key). always (some_resolved k registry)
        """

    path = write_book(failing)
    assert {:error, message} = Muro.emit_family_json(path)
    assert message =~ "stuck:"
    refute message =~ ~s("result")

    assert_raise Mix.Error, ~r/stuck:/, fn ->
      Mix.Tasks.Muro.Emit.run([path, "--backend", "family-json"])
    end
  end

  test "checked mermaid emit refuses a failing temporal" do
    failing =
      kinds(~w(registry)) <>
        @meet <>
        """
        family tiny : deploy per key of Step
          registry never held
        temporal stuck : tiny := forall (k : key). always (some_resolved k registry)
        """

    path = write_book(failing)
    assert {:error, message} = Muro.emit_mermaid(path)
    assert message =~ "stuck:"
    refute message =~ "sequenceDiagram"

    assert_raise Mix.Error, ~r/stuck:/, fn ->
      Mix.Tasks.Muro.Emit.run([path, "--backend", "mermaid"])
    end
  end

  test "family-json records earlier, any, and may redeliver" do
    src =
      kinds(~w(early wide)) <>
        @meet <>
        """
        family slots : deploy per key of Step may redeliver
          early held while earlier unresolved
          wide held while any unresolved
        """

    assert {:ok, json} = Muro.emit_family_json(write_book(src))
    assert json == @holds_json
    decoded = Jason.decode!(json)
    assert decoded["families"] |> hd() |> get_in(["marks", "redeliver"]) == true
    assert decoded["families"] |> hd() |> get_in(["marks", "revert"]) == false
  end

  test "json strings escape quotes, backslashes, newlines, tabs, and controls" do
    raw = @escape_raw

    book = [
      %{kind: :data, name: "Kind", ctors: [%{name: raw}]},
      %{
        kind: :family,
        name: raw,
        meeting: "deploy",
        key: "Kind",
        rules: [%{ctor: raw, hold: :never}]
      }
    ]

    assert {:ok, text} = Muro.Emit.FamilyOutline.json(book)
    assert text == @escape_json
    decoded = Jason.decode!(text)
    family = hd(decoded["families"])
    assert family["name"] == raw
    assert hd(family["constructors"]) == raw
    assert hd(family["rules"])["constructor"] == raw
  end

  test "gen writes the JSON and the Mermaid file and --check reports drift" do
    dir = tmp_dir()
    write_src(dir, "priv/muro/rollout.muro", @rollout)

    write_manifest(dir, [
      {"priv/muro/rollout.muro", "doc/rollout.json", [kind: :family_json]},
      {"priv/muro/rollout.muro", "doc/rollout.mmd", [kind: :mermaid]}
    ])

    first =
      in_dir(dir, fn ->
        capture(fn -> Mix.Tasks.Muro.Gen.run([]) end)
      end)

    assert first =~ "written doc/rollout.json\n"
    assert first =~ "written doc/rollout.mmd\n"

    json = File.read!(Path.join(dir, "doc/rollout.json"))
    mmd = File.read!(Path.join(dir, "doc/rollout.mmd"))
    refute String.starts_with?(json, "//")
    assert Muro.Gen.parse_header(json) == :error
    decoded = Jason.decode!(json)
    generated = decoded["generated_by"]
    assert generated["muro"] == Mix.Tasks.Muro.version()
    assert generated["book"] == "priv/muro/rollout.muro"
    assert generated["book_sha256"] == Muro.Gen.book_hash(dir, "priv/muro/rollout.muro")
    assert generated["body_sha256"] == Muro.Gen.body_hash(@rollout_json)
    assert generated["note"] == "Do not edit; change the .muro file and run mix muro.gen."
    refute Map.has_key?(generated, "conforms")
    assert decoded["families"] == Jason.decode!(@rollout_json)["families"]
    assert String.starts_with?(mmd, "%% Generated by Muro ")
    assert {:ok, mheader} = Muro.Gen.parse_header(mmd)
    assert mheader.body == @rollout_mmd

    check =
      in_dir(dir, fn ->
        capture(fn -> Mix.Tasks.Muro.Gen.run(["--check"]) end)
      end)

    assert check == "ok\n"

    target = Path.join(dir, "doc/rollout.json")
    drifted = String.replace(json, "rollout", "rolled", global: false)
    File.write!(target, drifted)
    message = check_error(dir)
    assert message =~ "doc/rollout.json: differs from what priv/muro/rollout.muro emits"
    assert File.read!(target) == drifted

    File.write!(target, json)
    mmd_path = Path.join(dir, "doc/rollout.mmd")
    drifted_mmd = String.replace(mmd, "flowchart", "flowgraph", global: false)
    File.write!(mmd_path, drifted_mmd)
    mmd_message = check_error(dir)

    assert mmd_message =~
             "doc/rollout.mmd: hand-edited target; priv/muro/rollout.muro is unchanged and the body no longer matches its recorded sha256"

    assert File.read!(mmd_path) == drifted_mmd
    assert File.read!(target) == json
  end

  defp drive(disp, trace) do
    Enum.reduce(trace, {Step.empty(), disp.new()}, fn act, {st, dst} ->
      {st2, s} = step_act(st, act, @rules)
      {dst2, d} = disp_act(disp, dst, act)
      assert s == d
      assert Step.snapshot(st2, @rules) == disp.snapshot(dst2)
      {st2, dst2}
    end)
  end

  defp snapshot_ids(state) do
    state
    |> Step.snapshot(@rules)
    |> Enum.map(& &1.id)
  end

  defp step_act(st, {:arrive, key, kind, index}, rules) do
    case Step.arrive(st, key, kind, index, rules) do
      {:ok, phase, id, st} -> {st, {phase, id}}
      {:error, reason} -> {st, {:error, reason}}
    end
  end

  defp step_act(st, {:resolved, id}, rules) do
    case Step.resolve(st, id, rules) do
      {:ok, rel, st} -> {st, {:ok, rel}}
      {:error, reason} -> {st, {:error, reason}}
    end
  end

  defp step_act(st, {:withdraw, id}, rules) do
    case Step.withdraw(st, id, rules) do
      {:ok, rel, st} -> {st, {:ok, rel}}
      {:error, reason} -> {st, {:error, reason}}
    end
  end

  defp disp_act(disp, dst, {:arrive, key, kind, index}) do
    case disp.arrive(dst, key, kind, index) do
      {phase, id, dst} when phase in [:open, :held] -> {dst, {phase, id}}
      {:error, reason} -> {dst, {:error, reason}}
    end
  end

  defp disp_act(disp, dst, {:resolved, id}) do
    case disp.resolved(dst, id) do
      {:ok, rel, dst} -> {dst, {:ok, rel}}
      {:error, reason} -> {dst, {:error, reason}}
    end
  end

  defp disp_act(disp, dst, {:withdraw, id}) do
    case disp.withdraw(dst, id) do
      {:ok, rel, dst} -> {dst, {:ok, rel}}
      {:error, reason} -> {dst, {:error, reason}}
    end
  end

  defp kinds(names) do
    ctors = Enum.map_join(names, "\n", &"  #{&1} : Step")

    """
    data Step : Type where
    #{ctors}
    """
  end

  defp parse!(src) do
    assert {:ok, book} = Parser.parse(src)
    book
  end

  defp write_book(src) do
    dir = Path.join(System.tmp_dir!(), "muro-snap-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    path = Path.join(dir, "book.muro")
    File.write!(path, src)
    path
  end

  defp compile!(src, family) do
    path = write_book(src)
    parent = Module.concat(["SnapFam#{System.unique_integer([:positive])}"])
    assert {:ok, emitted} = Muro.emit_file(path, parent)
    {mods, diags} = Code.with_diagnostics(fn -> Code.compile_string(emitted) end)

    warnings =
      Enum.filter(diags, &(match?(%{severity: :warning}, &1) or match?({:warning, _}, &1)))

    assert warnings == [], inspect(warnings, limit: 20)
    disp = Module.concat(parent, family)
    assert disp in Enum.map(mods, &elem(&1, 0))
    {disp, parent, emitted}
  end

  defp capture_emit(path, backend) do
    capture_io(fn -> Mix.Tasks.Muro.Emit.run([path, "--backend", backend]) end)
    |> Muro.Test.MixOutput.drop_project_headers()
  end

  defp write_manifest(dir, modules) do
    version = Mix.Tasks.Muro.version()

    entries =
      Enum.map_join(modules, "\n", fn {book, target, opts} ->
        "    {#{inspect(book)}, #{inspect(target)}, #{inspect(opts)}},"
      end)

    File.write!(Path.join(dir, "muro.exs"), """
    [
      muro: "#{version}",
      modules: [
    #{entries}
      ]
    ]
    """)
  end

  defp write_src(dir, rel, source) do
    path = Path.join(dir, rel)
    File.mkdir_p!(Path.dirname(path))
    File.write!(path, source)
  end

  defp in_dir(dir, fun), do: File.cd!(dir, fun)

  defp capture(fun) do
    fun
    |> capture_io()
    |> Muro.Test.MixOutput.drop_project_headers()
  end

  defp check_error(dir) do
    in_dir(dir, fn ->
      assert_raise Mix.Error, fn -> Mix.Tasks.Muro.Gen.run(["--check"]) end
    end).message
  end

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_snap_gen_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
