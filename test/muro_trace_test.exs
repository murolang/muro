defmodule Muro.TraceTest do
  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  @ping """
  session ping := recv Nat (send Nat end)
  """

  @pick """
  session pick := choose end (send Nat end)
  """

  @both """
  session both := branch end (send Nat end)
  """

  @lin """
  session %1 lin := recv Nat end
  """

  @chain """
  session chain := send Nat (send Nat (send Nat end))
  """

  @loop """
  session loop := rec X. send Nat X
  """

  @done """
  session done := end
  """

  @unit """
  session unit := send Unit end
  """

  @ask """
  data Answer : Type where
    yes : Answer
    no : Answer

  session ask := recv (a : Answer) (case a
    | yes => end
    | no => send Nat end)
  """

  @clash """
  choreography ping
    roles a, b
    a -> b : go

  session ping := recv Nat end
  """

  @run_only """
  def one : run Nat := 0
  """

  # Two leading `rec` binders of one name collapse to one guarded loop in
  # `Muro.Rec.elabC` and `Muro.DerivRec.loadS` (`[{:s_send, :nat, 0}]`).
  @nested_rec """
  session nest := rec X. rec X. send Nat X
  """

  @rebind """
  session s (k : Nat) := recv (n : Nat) (s n)
  session s0 := s 0
  """

  test "a session trace that reaches end conforms" do
    report = check!(@ping, ping_trace(), complete: true, require_all_actions: true)

    assert report.text == """
           protocol: ping (session)
           events: 2
           instances: 1
           actions: 2/2
           branches: 0/0
           finished: 1/1
           """

    assert report.stderr == ""
  end

  test "a nat payload may be omitted" do
    trace = """
    {"action":"recv","role":"ping"}
    {"action":"send","role":"ping"}
    """

    report = check!(@ping, trace, complete: true, require_all_actions: true)
    assert report.text =~ "actions: 2/2\n"
  end

  test "two ids are two instances and may interleave" do
    trace = """
    {"id":"a","action":"recv","payload":0,"role":"ping"}
    {"id":"b","action":"recv","payload":1,"role":"ping"}
    {"id":"a","action":"send","payload":0,"role":"ping"}
    {"id":"b","action":"send","payload":1,"role":"ping"}
    """

    report = check!(@ping, trace, complete: true, require_all_actions: true)
    assert report.text =~ "events: 4\n"
    assert report.text =~ "instances: 2\n"
    assert report.text =~ "finished: 2/2\n"
  end

  test "a send before the recv names the line, the event, the transitions, and the prefix" do
    {:error, report} = check(@ping, ~s|{"action":"send","payload":0,"role":"ping"}\n|)

    assert report.stderr ==
             String.trim_trailing("""
             line 1: observed {"action":"send","payload":0,"role":"ping"}
             observed: {"action":"send","payload":0,"role":"ping"}
             expected:
               recv Nat
               stop
             prefix:
               line 1: {"action":"send","payload":0,"role":"ping"}
             """)

    assert report.text =~ "events: 0\n"
  end

  test "a wrong role is reported at its line" do
    trace = """
    {"action":"recv","payload":0,"role":"ping"}
    {"action":"send","role":"bob"}
    """

    {:error, report} = check(@ping, trace)

    assert report.stderr ==
             String.trim_trailing("""
             line 2: wrong role bob
             observed: {"action":"send","role":"bob"}
             expected:
               send Nat
               stop
             prefix:
               line 1: {"action":"recv","payload":0,"role":"ping"}
               line 2: {"action":"send","role":"bob"}
             """)
  end

  test "an unknown action names the action and the legal transitions" do
    {:error, report} = check(@ping, ~s|{"action":"foo","role":"ping"}\n|)
    assert report.stderr =~ "line 1: unknown action foo\n"
    assert report.stderr =~ "  recv Nat\n"
    assert report.stderr =~ "  stop\n"
  end

  test "a missing action is a stepped refusal" do
    {:error, report} = check(@ping, ~s|{"role":"ping"}\n|)
    assert report.stderr =~ "line 1: missing action\n"
    assert report.stderr =~ "prefix:\n  line 1:"
  end

  test "an event after end expects end" do
    trace = """
    {"action":"recv","payload":0,"role":"ping"}
    {"action":"send","payload":0,"role":"ping"}
    {"action":"recv","payload":0,"role":"ping"}
    """

    {:error, report} = check(@ping, trace)

    assert report.stderr =~
             "line 3: observed {\"action\":\"recv\",\"payload\":0,\"role\":\"ping\"}\n"

    assert report.stderr =~ "expected:\n  end\n"
    assert report.stderr =~ "line 1:"
    assert report.stderr =~ "line 3:"
    assert report.text =~ "events: 2\n"
    assert report.text =~ "finished: 1/1\n"
  end

  test "a prefix is accepted, and --complete reports it without a line number" do
    trace = ~s|{"action":"recv","payload":0,"role":"ping"}\n|
    assert {:ok, _} = check(@ping, trace)

    {:error, report} = check(@ping, trace, complete: true)
    assert report.stderr =~ "incomplete: instance \"\"\n"
    refute report.stderr =~ "  recv Nat\n"
    assert report.stderr =~ "  send Nat\n"
    assert report.stderr =~ "prefix:\n  line 1:"
    refute report.stderr =~ "line 2:"
  end

  test "an affine stop is a prefix, and --complete still wants end" do
    trace = ~s|{"action":"stop","role":"ping"}\n|
    {:ok, open} = check(@ping, trace)
    assert open.text =~ "events: 1\n"
    assert open.text =~ "actions: 0/2\n"
    assert open.text =~ "finished: 0/1\n"

    {:error, closed} = check(@ping, trace, complete: true)
    assert closed.stderr =~ "incomplete: instance \"\"\n"
    assert closed.stderr =~ "expected:\n  end\n"

    more = """
    {"action":"stop","role":"ping"}
    {"action":"recv","payload":0,"role":"ping"}
    """

    {:error, again} = check(@ping, more)
    assert again.stderr =~ "line 2: observed"
    assert again.stderr =~ "expected:\n  end\n"
  end

  test "a linear stop is abandoned" do
    {:error, report} = check(@lin, ~s|{"action":"stop","role":"lin"}\n|)
    assert report.stderr =~ "line 1: linear channel abandoned\n"
    assert report.stderr =~ "  recv Nat\n"
    refute report.stderr =~ "\n  stop"
  end

  test "coverage counts static actions and branches" do
    {:ok, open} = check(@ping, ~s|{"action":"recv","payload":0,"role":"ping"}\n|)
    assert open.text =~ "actions: 1/2\n"

    {:error, missed} =
      check(@ping, ~s|{"action":"recv","payload":0,"role":"ping"}\n|, require_all_actions: true)

    assert missed.stderr ==
             String.trim_trailing("""
             actions not covered:
               send Nat
             """)

    {:ok, full} =
      check(@ping, ping_trace(), require_all_actions: true, require_all_branches: true)

    assert full.text =~ "actions: 2/2\n"
    assert full.text =~ "branches: 0/0\n"

    {:error, arm} =
      check(@pick, ~s|{"action":"choose","label":"0","role":"pick"}\n|,
        require_all_branches: true
      )

    assert arm.stderr =~ "branches not covered:\n  choose 1"
    refute arm.stderr =~ "actions not covered"

    {:error, both} = check(@pick, "", complete: true, require_all_actions: true)
    assert both.stderr =~ "incomplete: instance \"\"\n"
    assert both.stderr =~ "actions not covered:\n  send Nat"
    inc = :binary.match(both.stderr, "incomplete:") |> elem(0)
    cov = :binary.match(both.stderr, "actions not covered:") |> elem(0)
    assert inc < cov
  end

  test "a violation is not also a coverage failure" do
    {:error, report} =
      check(@ping, ~s|{"action":"foo","role":"ping"}\n|, require_all_actions: true)

    assert report.stderr =~ "unknown action foo"
    refute report.stderr =~ "actions not covered"
  end

  test "an integer label selects a choose arm" do
    report =
      check!(@pick, ~s|{"action":"choose","label":0,"role":"pick"}\n|, complete: true)

    assert report.text =~ "branches: 1/2\n"
    assert report.text =~ "finished: 1/1\n"
  end

  test "an omitted nat that a later evidence bound names is refused" do
    omitted = """
    {"action":"recv","role":"window"}
    {"action":"send","payload":9,"role":"window"}
    """

    {:error, report} =
      Muro.Trace.check("examples/meet.muro", {:text, omitted},
        protocol: "window",
        complete: true
      )

    assert report.stderr =~ "line 2: payload for w required by evidence bound\n"
    refute report.stderr =~ "the bound of d is not a number"
    refute report.text =~ "finished: 1/1\n"

    held = """
    {"action":"recv","payload":8,"role":"window"}
    {"action":"send","payload":8,"role":"window"}
    """

    assert check_path!("examples/meet.muro", held, protocol: "window", complete: true).text =~
             "finished: 1/1\n"

    {:error, over} =
      Muro.Trace.check(
        "examples/meet.muro",
        {:text,
         """
         {"action":"recv","payload":8,"role":"window"}
         {"action":"send","payload":9,"role":"window"}
         """},
        protocol: "window"
      )

    assert over.stderr =~ "line 2: payload 9 is above the bound 8\n"
    refute over.stderr =~ "the bound of d is not a number"

    known = """
    session known := recv (w : Nat) (send (d : Nat) {d ≤ 2} end)
    """

    assert {:ok, _} =
             check(
               known,
               """
               {"action":"recv","role":"known"}
               {"action":"send","payload":2,"role":"known"}
               """,
               complete: true
             )

    {:error, still} =
      check(
        known,
        """
        {"action":"recv","role":"known"}
        {"action":"send","payload":3,"role":"known"}
        """
      )

    assert still.stderr =~ "line 2: payload 3 is above the bound 2\n"

    assert {:ok, generated} =
             Muro.Trace.generate("examples/meet.muro", protocol: "window", limit: 4)

    assert {:ok, again} = Muro.Trace.generate("examples/meet.muro", protocol: "window", limit: 4)
    assert generated == again

    assert check_path!("examples/meet.muro", generated,
             protocol: "window",
             complete: true
           ).text =~ "finished:"
  end

  test "an evidence bound resolves against the outer binder, and nested drecv shadows" do
    # In `Muro.Prefix.subProto` and `Muro.Deriv.delta/3`, the bound `e` in
    # `esend y e S` refers to the outer `w` bound by `recv (w : Nat)`, not
    # to the value sent for `y`.
    shadow = """
    session shadow := recv (w : Nat) (send (w : Nat) {w ≤ w} end)
    """

    {:error, omitted} =
      check(
        shadow,
        """
        {"action":"recv","role":"shadow"}
        {"action":"send","payload":9,"role":"shadow"}
        """
      )

    assert omitted.stderr =~ "line 2: payload for w required by evidence bound\n"

    {:error, above} =
      check(
        shadow,
        """
        {"action":"recv","payload":1,"role":"shadow"}
        {"action":"send","payload":9,"role":"shadow"}
        """
      )

    assert above.stderr =~ "line 2: payload 9 is above the bound 1\n"

    assert {:ok, _} =
             check(
               shadow,
               """
               {"action":"recv","payload":1,"role":"shadow"}
               {"action":"send","payload":1,"role":"shadow"}
               """,
               complete: true
             )

    {:error, missing} =
      check(
        shadow,
        """
        {"action":"recv","payload":4,"role":"shadow"}
        {"action":"send","role":"shadow"}
        """
      )

    assert missing.stderr =~ "line 2: payload required\n"

    nest = """
    session nest := recv (w : Nat) (recv (w : Nat) (send (d : Nat) {d ≤ w} end))
    """

    assert {:ok, _} =
             check(
               nest,
               """
               {"action":"recv","role":"nest"}
               {"action":"recv","payload":2,"role":"nest"}
               {"action":"send","payload":2,"role":"nest"}
               """,
               complete: true
             )

    {:error, over} =
      check(
        nest,
        """
        {"action":"recv","role":"nest"}
        {"action":"recv","payload":2,"role":"nest"}
        {"action":"send","payload":3,"role":"nest"}
        """
      )

    assert over.stderr =~ "line 3: payload 3 is above the bound 2\n"
    refute over.stderr =~ "payload for w required"
  end

  test "an evidence bound followed by a case takes the payload or the arm label" do
    by_label = """
    {"action":"recv","label":"0","role":"direct"}
    {"action":"send","role":"direct"}
    """

    assert check_path!("examples/bounded-split.muro", by_label,
             protocol: "direct",
             complete: true
           ).text =~ "finished: 1/1\n"

    by_payload = """
    {"action":"recv","payload":1,"role":"direct"}
    {"action":"send","role":"direct"}
    """

    assert check_path!("examples/bounded-split.muro", by_payload,
             protocol: "direct",
             complete: true
           ).text =~ "finished: 1/1\n"

    at_end = ~s|{"action":"recv","label":"2","role":"direct"}\n|

    assert check_path!("examples/bounded-split.muro", at_end,
             protocol: "direct",
             complete: true
           ).text =~ "finished: 1/1\n"

    {:error, early} =
      Muro.Trace.check(
        "examples/bounded-split.muro",
        {:text, ~s|{"action":"recv","payload":1,"role":"direct"}\n|},
        protocol: "direct",
        complete: true
      )

    assert early.stderr =~ "send Nat\n"
    refute early.stderr =~ "the bound of d is not a number"
  end

  test "a nat above an evidence bound is refused" do
    {:error, report} =
      Muro.Trace.check(
        "examples/bounded-split.muro",
        {:text, ~s|{"action":"recv","label":"0","payload":3,"role":"direct"}\n|},
        protocol: "direct"
      )

    assert report.stderr =~ "line 1: payload 3 is above the bound 2\n"
    assert report.stderr =~ "recv (d : Nat) {d ≤ 2} 0\n"
    assert report.stderr =~ "  stop\n"
  end

  test "a label and a payload that select different arms disagree" do
    {:error, report} =
      Muro.Trace.check(
        "examples/bounded-split.muro",
        {:text, ~s|{"action":"recv","label":"0","payload":1,"role":"direct"}\n|},
        protocol: "direct"
      )

    assert report.stderr =~ "line 1: label and payload disagree\n"
  end

  test "unit payload is null or absent" do
    assert {:ok, _} = check(@unit, ~s|{"action":"send","role":"unit"}\n|, complete: true)

    assert {:ok, _} =
             check(@unit, ~s|{"action":"send","payload":null,"role":"unit"}\n|, complete: true)

    {:error, report} = check(@unit, ~s|{"action":"send","payload":0,"role":"unit"}\n|)
    assert report.stderr =~ "line 1: payload must be null\n"
  end

  test "a choreography steps the written order" do
    first = ~s|{"action":"prepare","from":"coordinator","to":"alice"}\n|

    {:ok, report} =
      Muro.Trace.check("examples/two-phase-commit.muro", {:text, first},
        protocol: "two-phase-commit"
      )

    assert report.text =~ "protocol: two-phase-commit (choreography)\n"
    assert report.text =~ "events: 1\n"
    assert report.text =~ "actions: 1/8\n"

    {:error, late} =
      Muro.Trace.check(
        "examples/two-phase-commit.muro",
        {:text, ~s|{"action":"vote","from":"bob","to":"coordinator"}\n|},
        protocol: "two-phase-commit"
      )

    assert late.stderr =~
             "line 1: observed {\"action\":\"vote\",\"from\":\"bob\",\"to\":\"coordinator\"}\n"

    assert late.stderr =~ "  coordinator -> alice : prepare\n"

    {:error, role} =
      Muro.Trace.check(
        "examples/two-phase-commit.muro",
        {:text, ~s|{"action":"prepare","from":"coordinator","to":"eve"}\n|},
        protocol: "two-phase-commit"
      )

    assert role.stderr =~ "line 1: unknown role eve\n"
    assert role.stderr =~ "  coordinator -> alice : prepare\n"

    {:error, disagree} =
      Muro.Trace.check(
        "examples/two-phase-commit.muro",
        {:text, ~s|{"action":"prepare","from":"coordinator","role":"alice","to":"alice"}\n|},
        protocol: "two-phase-commit"
      )

    assert disagree.stderr =~ "line 1: from and role disagree\n"
  end

  test "an integer label is a choreography choice" do
    prefix = """
    {"action":"prepare","from":"coordinator","to":"alice"}
    {"action":"prepare","from":"coordinator","to":"bob"}
    {"action":"vote","from":"alice","to":"coordinator"}
    {"action":"vote","from":"bob","to":"coordinator"}
    """

    {:error, numbered} =
      Muro.Trace.check(
        "examples/two-phase-commit.muro",
        {:text, prefix <> ~s|{"action":"choose","label":0,"role":"coordinator"}\n|},
        protocol: "two-phase-commit"
      )

    refute numbered.stderr =~ "label must be a string"
    assert numbered.stderr =~ "coordinator chooses commit\n"
    assert numbered.stderr =~ "coordinator chooses abort\n"

    {:error, negative} =
      Muro.Trace.check(
        "examples/two-phase-commit.muro",
        {:text, ~s|{"action":"choose","label":-1,"role":"coordinator"}\n|},
        protocol: "two-phase-commit"
      )

    assert negative.stderr =~ "line 1: label must be a string\n"

    assert {:ok, _} =
             Muro.Trace.check(
               "examples/two-phase-commit.muro",
               {:text, prefix <> ~s|{"action":"choose","label":"commit","role":"coordinator"}\n|},
               protocol: "two-phase-commit"
             )
  end

  test "a bit on step needs a label or a payload" do
    book = """
    session route := recv (b : Bit) on (send Nat end) (recv Nat end)
    session plain := recv Bit end
    """

    {:error, neither} =
      check(book, ~s|{"action":"recv","role":"route"}\n|, protocol: "route")

    assert neither.stderr =~ "recv (b : Bit) 0\n"
    assert neither.stderr =~ "recv (b : Bit) 1\n"

    assert {:ok, _} =
             check(
               book,
               """
               {"action":"recv","label":"0","role":"route"}
               {"action":"send","role":"route"}
               """,
               protocol: "route",
               complete: true
             )

    assert {:ok, _} =
             check(
               book,
               """
               {"action":"recv","payload":1,"role":"route"}
               {"action":"recv","role":"route"}
               """,
               protocol: "route",
               complete: true
             )

    assert {:ok, _} =
             check(book, ~s|{"action":"recv","role":"plain"}\n|,
               protocol: "plain",
               complete: true
             )
  end

  test "blank lines and comments keep the line number" do
    assert {:error, "line 3: malformed JSON"} =
             check(@ping, "\n# note\n{nope\n")

    assert {:error, "line 1: expected an object"} = check(@ping, "[1]\n")

    assert {:error, "line 1: id must be a string"} =
             check(@ping, ~s|{"id":1,"action":"recv","role":"ping"}\n|)
  end

  test "json reports a success and a refusal" do
    {:ok, ok} = check(@ping, ping_trace(), complete: true, require_all_actions: true)
    decoded = JSON.decode!(ok.json)
    assert decoded["ok"]
    assert decoded["protocol"] == "ping"
    assert decoded["kind"] == "session"
    assert decoded["events"] == 2
    assert decoded["actions"] == %{"covered" => 2, "total" => 2}
    assert decoded["finished"] == %{"done" => 1, "total" => 1}
    refute Map.has_key?(decoded, "reason")

    {:error, bad} = check(@ping, ~s|{"action":"foo","role":"ping"}\n|)
    refused = JSON.decode!(bad.json)
    refute refused["ok"]
    assert refused["line"] == 1
    assert refused["reason"] == "unknown action foo"
    assert refused["expected"] == ["recv Nat", "stop"]
    assert hd(refused["prefix"])["line"] == 1
  end

  test "generation is deterministic, bounded, and round-trips" do
    pick = write(@pick)
    assert {:ok, left} = Muro.Trace.generate(pick)
    assert {:ok, right} = Muro.Trace.generate(pick)
    assert left == right
    assert left =~ "# trace 1\n"
    assert left =~ "# trace 2\n"

    report =
      check_path!(pick, left,
        complete: true,
        require_all_actions: true,
        require_all_branches: true
      )

    assert report.text =~ "events: 3\n"
    assert report.text =~ "instances: 2\n"
    assert report.text =~ "actions: 1/1\n"
    assert report.text =~ "branches: 2/2\n"
    assert report.text =~ "finished: 2/2\n"

    assert {:ok, one} = Muro.Trace.generate(pick, limit: 1)
    assert one =~ "# trace 1\n"
    refute one =~ "# trace 2\n"

    {:error, missed} = Muro.Trace.check(pick, {:text, one}, require_all_branches: true)
    assert missed.stderr =~ "choose 1"

    chain = write(@chain)
    assert {:ok, short} = Muro.Trace.generate(chain, max_steps: 2)
    assert event_count(short) == 2
    assert {:ok, _} = Muro.Trace.check(chain, {:text, short})
    assert {:error, _} = Muro.Trace.check(chain, {:text, short}, complete: true)

    loop = write(@loop)
    assert {:ok, once} = Muro.Trace.generate(loop, max_steps: 8)
    assert {:ok, again} = Muro.Trace.generate(loop, max_steps: 8)
    assert once == again
    assert event_count(once) == 1

    both = write(@both)

    assert {:ok, branches} = Muro.Trace.generate(both)

    assert check_path!(both, branches,
             complete: true,
             require_all_branches: true
           ).text =~ "branches: 2/2\n"

    ask = write(@ask)
    assert {:ok, arms} = Muro.Trace.generate(ask)
    assert arms =~ "\"label\":\"yes\""
    assert arms =~ "\"label\":\"no\""

    assert check_path!(ask, arms, complete: true, require_all_branches: true).text =~
             "branches: 2/2\n"
  end

  test "generated session, choreography, and case traces satisfy the flags" do
    assert {:ok, ping} =
             Muro.Trace.generate("examples/ping.muro", protocol: "ping", limit: 4, max_steps: 8)

    assert check_path!("examples/ping.muro", ping,
             protocol: "ping",
             complete: true,
             require_all_actions: true
           ).text =~ "actions: 2/2\n"

    assert {:ok, echo} =
             Muro.Trace.generate("examples/recursive.muro",
               protocol: "echo",
               limit: 4,
               max_steps: 8
             )

    assert check_path!("examples/recursive.muro", echo,
             protocol: "echo",
             complete: true,
             require_all_actions: true,
             require_all_branches: true
           ).text =~ "branches: 2/2\n"

    assert {:ok, direct} =
             Muro.Trace.generate("examples/bounded-split.muro",
               protocol: "direct",
               limit: 8,
               max_steps: 8
             )

    assert check_path!("examples/bounded-split.muro", direct,
             protocol: "direct",
             complete: true,
             require_all_actions: true,
             require_all_branches: true
           ).text =~ "branches: 3/3\n"

    assert {:ok, server} =
             Muro.Trace.generate("examples/value-protocols.muro",
               protocol: "server",
               limit: 8,
               max_steps: 8
             )

    for label <- ["bytes", "trailers", "headers"] do
      assert server =~ "\"label\":\"#{label}\""
    end

    assert check_path!("examples/value-protocols.muro", server,
             protocol: "server",
             complete: true,
             require_all_branches: true
           ).text =~ "branches: 3/3\n"

    assert {:ok, talk} =
             Muro.Trace.generate("examples/two-phase-commit.muro",
               protocol: "two-phase-commit",
               limit: 4,
               max_steps: 16
             )

    assert talk =~ "\"label\":\"commit\""
    assert talk =~ "\"label\":\"abort\""

    assert check_path!("examples/two-phase-commit.muro", talk,
             protocol: "two-phase-commit",
             complete: true,
             require_all_actions: true,
             require_all_branches: true
           ).text =~ "actions: 8/8\n"
  end

  test "an ended protocol generates one comment" do
    path = write(@done)
    assert {:ok, "# trace 1\n"} = Muro.Trace.generate(path)

    assert check_path!(path, "# trace 1\n", complete: true).text =~ """
           events: 0
           instances: 1
           actions: 0/0
           branches: 0/0
           finished: 1/1
           """
  end

  test "protocol selection" do
    assert {:error, msg} = Muro.Trace.generate("examples/ping.muro")
    assert msg =~ "--protocol is required\n"
    assert msg =~ "  ping (session)\n"
    assert msg =~ "  pick (session)\n"

    assert {:error, msg} = Muro.Trace.generate("examples/ping.muro", protocol: "nope")
    assert msg =~ "unknown protocol nope\n"
    assert msg =~ "candidates:\n"

    assert {:error, "no session or choreography"} = Muro.Trace.generate(write(@run_only))

    assert {:error, msg} =
             Muro.Trace.generate("examples/keyed-slots.muro", protocol: "slots")

    assert msg =~ "slots is a family\n"
    assert msg =~ "  task-work (session)\n"
    assert msg =~ "  server-wait (session)"

    assert {:error, "session flag takes parameters"} =
             Muro.Trace.generate("examples/session-calls.muro", protocol: "flag")

    assert {:error, "session gate: a case on a run is not a trace event"} =
             Muro.Trace.generate("examples/value-protocols.muro", protocol: "gate")

    assert {:error, msg} = Muro.Trace.generate(write(@clash))
    assert msg =~ "duplicate name ping"

    assert {:error, "missing file gone.muro"} = Muro.Trace.generate("gone.muro")
    assert {:error, "missing file gone.ndjson"} = Muro.Trace.check(write(@ping), "gone.ndjson")
  end

  test "stdin is a trace" do
    path = write(@ping)
    parent = self()

    capture_io(ping_trace(), fn ->
      send(parent, Muro.Trace.check(path, "-"))
    end)

    assert_received {:ok, report}
    assert report.text =~ "finished: 1/1\n"
  end

  test "the cli matches the mix task" do
    book = write(@ping)
    trace = write_text("ping.ndjson", ping_trace())
    ok = compare(["trace", book, trace, "--complete", "--require-all-actions"])
    assert ok.code == 0
    assert ok.stderr == ""
    assert ok.stdout =~ "actions: 2/2\n"

    bad = write_text("bad.ndjson", ~s|{"action":"foo","role":"ping"}\n|)
    refused = compare(["trace", book, bad])
    assert refused.code == 1
    assert refused.stdout =~ "events: 0\n"
    assert refused.stderr =~ "unknown action foo"

    generated = compare(["trace", "--generate", book, "--limit", "1"])
    assert generated.code == 0
    assert generated.stdout =~ "# trace 1\n"
  end

  test "cli flags, help, and json" do
    book = write(@ping)
    trace = write_text("ping.ndjson", ping_trace())

    {out, err, code} = cli(["help", "trace"])
    {out2, err2, code2} = cli(["trace", "--help"])
    {out3, err3, code3} = cli(["trace", "-h"])
    assert code == 0 and code2 == 0 and code3 == 0
    assert err == "" and err2 == "" and err3 == ""
    assert out == out2 and out == out3
    assert out =~ "USAGE\n"
    assert out =~ "EXAMPLES\n"
    assert out =~ "EXIT CODES\n"
    assert out =~ "https://muro-lang.dev/docs/trace"
    assert out =~ "--limit"
    assert out =~ "--max-steps"
    refute out =~ "\u{2014}"

    {json, jerr, 0} = cli(["trace", book, trace, "--json", "--complete"])
    assert jerr == ""
    assert JSON.decode!(json)["ok"]

    {body, jerr, 1} =
      cli([
        "trace",
        book,
        write_text("bad.ndjson", ~s|{"action":"foo","role":"ping"}\n|),
        "--json"
      ])

    assert jerr == ""
    assert JSON.decode!(body)["ok"] == false

    {plain, err, 1} = cli(["trace", book, write_text("malformed.ndjson", "{\n"), "--json"])
    assert plain == ""
    assert err =~ "line 1: malformed JSON\n"

    assert {_, err, 1} = cli(["trace", "--generate", book, "--json"])
    assert err =~ "--json does not apply to --generate\n"

    assert {_, err, 1} = cli(["trace", "--generate", book, "--complete"])
    assert err =~ "--complete does not apply to --generate\n"

    assert {_, err, 1} = cli(["trace", "--generate", book, "--require-all-actions"])
    assert err =~ "--require-all-actions does not apply to --generate\n"

    assert {_, err, 1} = cli(["trace", "--generate", book, "--require-all-branches"])
    assert err =~ "--require-all-branches does not apply to --generate\n"

    assert {_, err, 1} = cli(["trace", "--generate", book, "--live"])
    assert err =~ "--live does not apply to --generate\n"

    assert {_, err, 1} = cli(["trace", "--generate", book, "--save-state", "s.json"])
    assert err =~ "--save-state does not apply to --generate\n"

    assert {_, err, 1} = cli(["trace", "--generate", book, "--load-state", "s.json"])
    assert err =~ "--load-state does not apply to --generate\n"

    assert {_, err, 1} = cli(["trace", book, trace, "--live"])
    assert err =~ "--live reads standard input; do not pass a trace file\n"

    assert {_, err, 1} = cli(["trace", book, "--live", "--limit", "1"])
    assert err =~ "--limit does not apply without --generate\n"

    assert {_, err, 1} = cli(["trace", book, "--live", "--max-steps", "1"])
    assert err =~ "--max-steps does not apply without --generate\n"

    assert {_, err, 1} = cli(["trace", book, trace, "--limit", "1"])
    assert err =~ "--limit does not apply without --generate\n"

    assert {_, err, 1} = cli(["trace", book, trace, "--max-steps", "1"])
    assert err =~ "--max-steps does not apply without --generate\n"

    assert {_, err, 1} = cli(["trace", "--generate", book, "--limit", "0"])
    assert err =~ "--limit must be a positive integer\n"

    assert {_, err, 1} = cli(["trace", "--generate", book, "--max-steps", "0"])
    assert err =~ "--max-steps must be a positive integer\n"

    assert {_, err, 1} = cli(["trace", "--generate", book, "--fuel", "0"])
    assert err =~ "--fuel must be a positive integer\n"

    assert {_, err, 1} = cli(["trace", book])
    assert err =~ "expected a book and a trace\n"

    assert {_, err, 1} = cli(["trace", "--generate"])
    assert err =~ "expected one book\n"

    assert {_, err, 1} = cli(["trace", "gone.muro", trace])
    assert err =~ "missing file gone.muro\n"

    {usage, uerr, 0} = cli([])
    assert uerr == ""
    assert usage =~ "trace SPEC.muro TRACE.ndjson"
    lines = usage |> String.trim_trailing("\n") |> String.split("\n")
    assert length(lines) in 50..100
  end

  test "a dual session jump steps the dual, and the primal still sends" do
    dual = """
    {"action":"recv","payload":0,"role":"stream-back"}
    {"action":"recv","payload":1,"role":"stream-back"}
    {"action":"recv","payload":0,"role":"stream-back"}
    {"action":"recv","payload":2,"role":"stream-back"}
    """

    report =
      check_path!("examples/session-calls.muro", dual, protocol: "stream-back")

    assert report.stderr == ""
    assert report.text =~ "events: 4\n"

    over = """
    {"action":"recv","payload":0,"role":"stream-back"}
    {"action":"recv","payload":2,"role":"stream-back"}
    """

    assert {:error, refused} =
             Muro.Trace.check("examples/session-calls.muro", {:text, over},
               protocol: "stream-back"
             )

    assert refused.stderr =~ "line 2: payload 2 is above the bound 1\n"

    primal_shaped = """
    {"action":"recv","payload":0,"role":"stream-back"}
    {"action":"send","payload":0,"role":"stream-back"}
    """

    assert {:error, wrong} =
             Muro.Trace.check("examples/session-calls.muro", {:text, primal_shaped},
               protocol: "stream-back"
             )

    assert wrong.stderr =~ "line 2:"
    assert wrong.stderr =~ "recv (d : Nat)"
    refute wrong.stderr =~ "send (d : Nat)"
    assert wrong.text =~ "events: 1\n"

    assert {:ok, generated} =
             Muro.Trace.generate("examples/session-calls.muro",
               protocol: "stream-back",
               limit: 4,
               max_steps: 8
             )

    assert generated_actions(generated) == ["recv"]

    assert {:ok, _} =
             Muro.Trace.check("examples/session-calls.muro", {:text, generated},
               protocol: "stream-back"
             )

    wide = """
    {"action":"recv","payload":1,"role":"wide-back"}
    {"action":"recv","payload":2,"role":"wide-back"}
    {"action":"recv","payload":0,"role":"wide-back"}
    """

    assert check_path!("examples/session-calls.muro", wide, protocol: "wide-back").text =~
             "events: 3\n"

    primal = """
    {"action":"send","payload":0,"role":"stream0"}
    {"action":"send","payload":1,"role":"stream0"}
    {"action":"send","payload":0,"role":"stream0"}
    {"action":"send","payload":2,"role":"stream0"}
    """

    assert check_path!("examples/session-calls.muro", primal, protocol: "stream0").text =~
             "events: 4\n"

    swapped = """
    {"action":"send","payload":0,"role":"stream0"}
    {"action":"recv","payload":0,"role":"stream0"}
    """

    assert {:error, back} =
             Muro.Trace.check("examples/session-calls.muro", {:text, swapped},
               protocol: "stream0"
             )

    assert back.stderr =~ "send (d : Nat)"
    refute back.stderr =~ "recv (d : Nat)"

    assert {:ok, sends} =
             Muro.Trace.generate("examples/session-calls.muro",
               protocol: "stream0",
               limit: 4,
               max_steps: 8
             )

    assert generated_actions(sends) == ["send"]

    assert {:ok, _} =
             Muro.Trace.check("examples/session-calls.muro", {:text, sends}, protocol: "stream0")
  end

  test "leading rec binders conform to Muro.DerivRec, and expose failures are structured errors" do
    # `rec X. rec X. send Nat X` is a valid guarded loop in `Muro.DerivRec`.
    path = write(@nested_rec)
    event = ~s|{"action":"send","payload":0,"role":"nest"}\n|

    assert {:ok, report} = Muro.Trace.check(path, {:text, event}, require_all_actions: true)
    assert report.text =~ "events: 1\n"
    assert report.text =~ "actions: 1/1\n"

    assert {:ok, gen_nest} = Muro.Trace.generate(path, max_steps: 4)
    assert event_count(gen_nest) == 1
    assert {:ok, _} = Muro.Trace.check(path, {:text, gen_nest})

    # An uninstantiated jump argument produces a structured expose error on
    # the step that attempts to open the jump, never a CaseClauseError.
    rebound = write(@rebind)

    omitted = """
    {"action":"recv","role":"s0"}
    {"action":"recv","payload":0,"role":"s0"}
    """

    omitted_file = write_text("rebind_omitted.ndjson", omitted)

    assert {:error, open} =
             Muro.Trace.check(rebound, {:text, omitted}, protocol: "s0")

    assert is_map(open)
    assert open.stderr =~ "line 2: argument n is not a nat\n"
    assert JSON.decode!(open.json)["reason"] == "argument n is not a nat"

    refused = compare(["trace", rebound, omitted_file, "--protocol", "s0"])
    assert refused.code == 1
    assert refused.stderr =~ "argument n is not a nat"
    refute refused.stdout =~ "CaseClauseError"
    refute refused.stderr =~ "CaseClauseError"

    {body, err, 1} = cli(["trace", rebound, omitted_file, "--protocol", "s0", "--json"])
    assert err == ""
    assert JSON.decode!(body)["reason"] == "argument n is not a nat"
    refute body =~ "CaseClauseError"

    kept = """
    {"action":"recv","payload":4,"role":"s0"}
    {"action":"recv","payload":4,"role":"s0"}
    """

    assert {:ok, _} = Muro.Trace.check(rebound, {:text, kept}, protocol: "s0")

    assert {:ok, again} = Muro.Trace.generate(rebound, protocol: "s0", max_steps: 4)
    assert {:ok, _} = Muro.Trace.check(rebound, {:text, again}, protocol: "s0")
  end

  defp ping_trace do
    """
    {"action":"recv","payload":0,"role":"ping"}
    {"action":"send","payload":0,"role":"ping"}
    """
  end

  defp generated_actions(text) do
    text
    |> String.split("\n")
    |> Enum.flat_map(fn line ->
      case JSON.decode(line) do
        {:ok, %{"action" => action}} -> [action]
        _ -> []
      end
    end)
  end

  defp check(book, trace, opts \\ [])

  defp check(book, trace, opts) when is_binary(book) do
    Muro.Trace.check(write(book), {:text, trace}, opts)
  end

  defp check!(book, trace, opts) do
    assert {:ok, report} = check(book, trace, opts)
    report
  end

  defp check_path!(path, trace, opts) do
    assert {:ok, report} = Muro.Trace.check(path, {:text, trace}, opts)
    report
  end

  defp event_count(text) do
    text
    |> String.split("\n")
    |> Enum.count(&String.starts_with?(&1, "{"))
  end

  defp write(body) do
    dir = Path.join(System.tmp_dir!(), "muro_trace_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, "book.muro")
    File.write!(path, body)
    path
  end

  defp write_text(name, body) do
    dir = Path.join(System.tmp_dir!(), "muro_trace_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, name)
    File.write!(path, body)
    path
  end

  defp compare(["trace" | args] = argv) do
    mix = capture_task(fn -> Mix.Tasks.Muro.Trace.run(args) end)
    cli = capture_cli(argv)
    assert cli.stdout == mix.stdout
    assert cli.code == mix.code

    if mix.message do
      assert mix.stderr == ""
      assert cli.stderr == Muro.CLI.ensure_nl(mix.message)
    else
      assert cli.stderr == Regex.replace(~r/\e\[[0-9;]*m/, mix.stderr, "")
    end

    cli
  end

  defp capture_task(fun) do
    parent = self()

    stdout =
      capture_io(fn ->
        stderr =
          capture_io(:stderr, fn ->
            result =
              try do
                fun.()
                {:ok, 0, nil}
              rescue
                error in Mix.Error -> {:raise, 1, error.message}
              catch
                :exit, {:shutdown, code} -> {:exit, code, nil}
              end

            send(parent, {:result, result})
          end)

        send(parent, {:stderr, stderr})
      end)

    assert_received {:stderr, stderr}
    assert_received {:result, {_kind, code, message}}
    %{stdout: strip(stdout), stderr: stderr, code: code, message: message}
  end

  defp capture_cli(argv) do
    parent = self()

    stdout =
      capture_io(fn ->
        stderr =
          capture_io(:stderr, fn ->
            send(parent, {:code, Muro.CLI.main(argv)})
          end)

        send(parent, {:stderr, stderr})
      end)

    assert_received {:stderr, stderr}
    assert_received {:code, code}
    %{stdout: stdout, stderr: stderr, code: code}
  end

  defp cli(argv) do
    got = capture_cli(argv)
    {got.stdout, got.stderr, got.code}
  end

  defp strip(text), do: Muro.Test.MixOutput.drop_project_headers(text)

  test "generation follows finite session-call chains to end" do
    book = "examples/session-calls.muro"

    for {protocol, actions} <- [
          {"req", ["send", "send"]},
          {"req-back", ["recv", "recv"]},
          {"sized", ["recv", "send"]},
          {"sized-back", ["send", "recv"]}
        ] do
      assert {:ok, generated} =
               Muro.Trace.generate(book, protocol: protocol, limit: 4, max_steps: 16)

      assert generated_actions(generated) == actions

      report = check_path!(book, generated, protocol: protocol, complete: true)
      assert report.stderr == ""
      assert report.text =~ "finished: 1/1\n"
    end
  end

  test "generation stops self-recursive session jumps after one pass" do
    book = "examples/session-calls.muro"

    for {protocol, action} <- [
          {"stream0", "send"},
          {"stream-back", "recv"},
          {"wide", "send"},
          {"wide-back", "recv"}
        ] do
      assert {:ok, generated} =
               Muro.Trace.generate(book, protocol: protocol, limit: 4, max_steps: 64)

      assert generated_actions(generated) == [action]
      assert {:ok, _} = Muro.Trace.check(book, {:text, generated}, protocol: protocol)
    end
  end
end
