defmodule Muro.TraceDerivTest do
  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  @shadow_rec """
  session shadow := rec Z. rec Y. choose (recv Bit Y) (rec Y. send Nat Z)
  """

  @win_loop """
  session win-loop :=
    rec Loop.
      recv (n : Nat)
        (choose (send (d : Nat) {d ≤ n} Loop) end)
  """

  @sized """
  session sized := recv (n : Nat) (send (Vec Nat n) end)
  """

  @bounded_field """
  data Req : Type where
    req : (slot : Nat) {slot ≤ 1} → Req

  session ask := send Req end
  """

  test "worked example examples/window-trace.muro checks and matches manual/trace.md" do
    assert Muro.check_file("examples/window-trace.muro") == :ok

    # Verify doc links stay intact.
    trace_doc = File.read!("manual/trace.md")
    sessions_doc = File.read!("manual/sessions.md")
    examples_doc = File.read!("manual/examples.md")
    assert trace_doc =~ "examples/window-trace.muro"
    assert trace_doc =~ "muro.trace.state/v1"
    assert sessions_doc =~ "trace.md#worked-example-a-dependent-window-step-by-step"
    assert examples_doc =~ "## window-trace.muro"

    # Elixir incremental snippet from manual/trace.md.
    {:ok, s0} = Muro.Trace.start("examples/window-trace.muro")
    assert {:ok, ["recv (w : Nat)", "stop"]} = Muro.Trace.expected(s0)
    refute Muro.Trace.done?(s0)

    {:ok, rem0} = Muro.Trace.remaining(s0)
    assert rem0.engine == :finite

    assert rem0.text ==
             "recv (w : Nat) (send (d1 : Nat) {d1 ≤ w} (send (d2 : Nat) {d2 ≤ w} (recv Bit end)))"

    {:ok, s1, i1} =
      Muro.Trace.step(s0, %{"action" => "recv", "role" => "window", "payload" => 8})

    assert i1.engine == :finite
    assert i1.remaining == "send (d1 : Nat) {d1 ≤ 8} (send (d2 : Nat) {d2 ≤ 8} (recv Bit end))"
    assert i1.expected == ["send (d1 : Nat) {d1 ≤ 8}", "stop"]
    refute i1.done

    {:ok, s2, i2} =
      Muro.Trace.step(s1, %{"action" => "send", "role" => "window", "payload" => 5})

    assert i2.remaining == "send (d2 : Nat) {d2 ≤ 8} (recv Bit end)"
    assert i2.expected == ["send (d2 : Nat) {d2 ≤ 8}", "stop"]

    # Refusal leaves s2 unchanged.
    {:error, refusal} =
      Muro.Trace.step(s2, %{"action" => "send", "role" => "window", "payload" => 9})

    assert refusal.reason == "payload 9 is above the bound 8"
    assert refusal.expected == ["send (d2 : Nat) {d2 ≤ 8}", "stop"]
    assert refusal.remaining == "send (d2 : Nat) {d2 ≤ 8} (recv Bit end)"
    assert length(refusal.prefix) == 3

    {:ok, rem2} = Muro.Trace.remaining(s2)
    assert rem2.text == "send (d2 : Nat) {d2 ≤ 8} (recv Bit end)"

    # Save and restore mid-protocol.
    {:ok, saved} = Muro.Trace.save(s2)
    assert saved["schema"] == "muro.trace.state/v1"
    assert saved["protocol"] == "window"
    assert saved["kind"] == "session"
    assert saved["line"] == 2
    assert hd(saved["instances"])["remaining"] == "send (d2 : Nat) {d2 ≤ 8} (recv Bit end)"

    {:ok, s2_resumed} = Muro.Trace.restore("examples/window-trace.muro", saved)

    {:ok, s3, i3} =
      Muro.Trace.step(s2_resumed, %{"action" => "send", "role" => "window", "payload" => 8})

    assert i3.remaining == "recv Bit end"
    assert i3.line == 3

    {:ok, s4, i4} =
      Muro.Trace.step(s3, %{"action" => "recv", "role" => "window", "payload" => 0})

    assert i4.remaining == "end"
    assert i4.done
    assert Muro.Trace.done?(s4)

    # CLI legal live run from manual/trace.md.
    legal_in = """
    {"action":"recv","role":"window","payload":8}
    {"action":"send","role":"window","payload":5}
    {"action":"send","role":"window","payload":8}
    {"action":"recv","role":"window","payload":0}
    """

    {out, err, 0} =
      cli_with_stdin(["trace", "examples/window-trace.muro", "--live", "--complete"], legal_in)

    assert err == ""

    assert out =~
             "line 1: ok | remaining: send (d1 : Nat) {d1 ≤ 8} (send (d2 : Nat) {d2 ≤ 8} (recv Bit end))"

    assert out =~ "line 2: ok | remaining: send (d2 : Nat) {d2 ≤ 8} (recv Bit end)"
    assert out =~ "line 3: ok | remaining: recv Bit end"
    assert out =~ "line 4: ok | remaining: end | done"
    assert out =~ "events: 4\n"
    assert out =~ "actions: 4/4\n"
    assert out =~ "finished: 1/1\n"

    # CLI refusal then recovery from manual/trace.md.
    refuse_in = """
    {"action":"recv","role":"window","payload":8}
    {"action":"send","role":"window","payload":5}
    {"action":"send","role":"window","payload":9}
    {"action":"send","role":"window","payload":8}
    {"action":"recv","role":"window","payload":0}
    """

    {out2, err2, 1} =
      cli_with_stdin(["trace", "examples/window-trace.muro", "--live"], refuse_in)

    assert err2 =~
             "line 3: refused: payload 9 is above the bound 8 | remaining: send (d2 : Nat) {d2 ≤ 8} (recv Bit end)"

    assert out2 =~ "line 4: ok | remaining: recv Bit end"
    assert out2 =~ "line 5: ok | remaining: end | done"
    assert out2 =~ "events: 4\n"
    assert out2 =~ "finished: 1/1\n"

    # CLI save and resume from manual/trace.md.
    state_path = Path.join(tmp_dir(), "window.state.json")

    part1 = """
    {"action":"recv","role":"window","payload":8}
    {"action":"send","role":"window","payload":5}
    """

    part2 = """
    {"action":"send","role":"window","payload":8}
    {"action":"recv","role":"window","payload":0}
    """

    {p1_out, p1_err, 0} =
      cli_with_stdin(
        ["trace", "examples/window-trace.muro", "--live", "--save-state", state_path],
        part1
      )

    assert p1_err == ""
    assert p1_out =~ "events: 2\n"
    assert File.regular?(state_path)

    {p2_out, p2_err, 0} =
      cli_with_stdin(
        [
          "trace",
          "examples/window-trace.muro",
          "--live",
          "--load-state",
          state_path,
          "--complete"
        ],
        part2
      )

    assert p2_err == ""
    assert p2_out =~ "line 3: ok | remaining: recv Bit end"
    assert p2_out =~ "line 4: ok | remaining: end | done"
    assert p2_out =~ "events: 4\n"
    assert p2_out =~ "actions: 4/4\n"
    assert p2_out =~ "finished: 1/1\n"
  end

  test "dispatches across finite, rec_table, ext, and explicit choreography and stop engines" do
    # 1. Finite vector length and bounded constructor fields decided by Muro.Deriv.delta/3.
    sized_path = write(@sized)
    {:ok, sz0} = Muro.Trace.start(sized_path)

    {:ok, sz1, i1} =
      Muro.Trace.step(sz0, %{"action" => "recv", "role" => "sized", "payload" => 2})

    assert i1.engine == :finite
    assert i1.remaining == "send (Vec Nat 2) end"

    {:error, wrong_len} =
      Muro.Trace.step(sz1, %{"action" => "send", "role" => "sized", "payload" => [10]})

    assert wrong_len.reason == "vector length 1 does not match expected length 2"

    {:ok, _sz2, i2} =
      Muro.Trace.step(sz1, %{"action" => "send", "role" => "sized", "payload" => [10, 20]})

    assert i2.done

    # Omitted dependent Nat refuses a concrete vector whose length is unknown.
    {:ok, sz_omit, _} = Muro.Trace.step(sz0, %{"action" => "recv", "role" => "sized"})

    {:error, unknown_len} =
      Muro.Trace.step(sz_omit, %{"action" => "send", "role" => "sized", "payload" => [10, 20]})

    assert unknown_len.reason == "payload for n required by vector length"

    # Bounded constructor field checked by Muro.Deriv.fits?/3.
    bf_path = write(@bounded_field)
    {:ok, bf0} = Muro.Trace.start(bf_path)

    {:error, _over_slot} =
      Muro.Trace.step(bf0, %{"action" => "send", "role" => "ask", "payload" => ["req", 2]})

    {:ok, _bf1, bf_info} =
      Muro.Trace.step(bf0, %{"action" => "send", "role" => "ask", "payload" => ["req", 1]})

    assert bf_info.engine == :finite
    assert bf_info.done

    # 2. Guarded recursive table (`Muro.DerivRec`) restores lexical outer binder on shadowS.
    shadow_path = write(@shadow_rec)
    {:ok, sh0} = Muro.Trace.start(shadow_path)

    {:ok, sh1, sh_i1} =
      Muro.Trace.step(sh0, %{"action" => "choose", "role" => "shadow", "label" => "1"})

    assert sh_i1.engine == :rec_table

    {:ok, sh2, _} =
      Muro.Trace.step(sh1, %{"action" => "send", "role" => "shadow", "payload" => 0})

    # Jumped to Z: back at outer choose, NOT inner send!
    assert {:ok, ["choose 0", "choose 1", "stop"]} = Muro.Trace.expected(sh2)

    {:error, _wrong} =
      Muro.Trace.step(sh2, %{"action" => "send", "role" => "shadow", "payload" => 1})

    {:ok, sh3, _} =
      Muro.Trace.step(sh2, %{"action" => "choose", "role" => "shadow", "label" => "0"})

    {:ok, sh4, _} =
      Muro.Trace.step(sh3, %{"action" => "recv", "role" => "shadow", "payload" => 0})

    # Jumping to Y restores the outer choose, not the inner `rec Y. send Nat Z`.
    assert {:ok, ["choose 0", "choose 1", "stop"]} = Muro.Trace.expected(sh4)

    {:error, _leaked} =
      Muro.Trace.step(sh4, %{"action" => "send", "role" => "shadow", "payload" => 1})

    # 3. Extended engine (`expose_ext` + `delta_ext`): guarded rec with dependent Nat + evidence.
    wl_path = write(@win_loop)
    {:ok, wl0} = Muro.Trace.start(wl_path)

    {:ok, wl1, wl_i1} =
      Muro.Trace.step(wl0, %{"action" => "recv", "role" => "win-loop", "payload" => 2})

    assert wl_i1.engine == :ext

    {:ok, wl2, _} =
      Muro.Trace.step(wl1, %{"action" => "choose", "role" => "win-loop", "label" => "0"})

    {:ok, wl3, _} =
      Muro.Trace.step(wl2, %{"action" => "send", "role" => "win-loop", "payload" => 2})

    {:ok, wl4, _} =
      Muro.Trace.step(wl3, %{"action" => "recv", "role" => "win-loop", "payload" => 1})

    {:ok, wl5, _} =
      Muro.Trace.step(wl4, %{"action" => "choose", "role" => "win-loop", "label" => "0"})

    {:error, round2_over} =
      Muro.Trace.step(wl5, %{"action" => "send", "role" => "win-loop", "payload" => 2})

    assert round2_over.reason == "payload 2 is above the bound 1"

    {:ok, wl6, _} =
      Muro.Trace.step(wl5, %{"action" => "send", "role" => "win-loop", "payload" => 1})

    {:ok, wl7, _} =
      Muro.Trace.step(wl6, %{"action" => "recv", "role" => "win-loop", "payload" => 0})

    {:ok, wl8, wl_end} =
      Muro.Trace.step(wl7, %{"action" => "choose", "role" => "win-loop", "label" => "1"})

    assert wl_end.done
    assert Muro.Trace.done?(wl8)

    # 4. Explicit affine stop outside Muro.Deriv.
    {:ok, st_stop, stop_info} =
      Muro.Trace.step(wl0, %{"action" => "stop", "role" => "win-loop"})

    assert stop_info.engine == :stop
    assert stop_info.stopped
    assert stop_info.remaining == "stopped"
    refute stop_info.done
    assert {:ok, ["end"]} = Muro.Trace.expected(st_stop)

    # 5. Explicit choreography engine (`Muro.Choreo.advance/2`) works incrementally and saves/restores.
    {:ok, c0} = Muro.Trace.start("examples/two-phase-commit.muro", protocol: "two-phase-commit")

    {:ok, c1, ci1} =
      Muro.Trace.step(c0, %{"action" => "prepare", "from" => "coordinator", "to" => "alice"})

    assert ci1.engine == :choreography
    assert {:ok, ["coordinator -> bob : prepare"]} = Muro.Trace.expected(c1)

    {:ok, saved_c} = Muro.Trace.save(c1)
    assert saved_c["kind"] == "choreography"

    {:ok, c1_resumed} =
      Muro.Trace.restore("examples/two-phase-commit.muro", saved_c, protocol: "two-phase-commit")

    assert {:ok, ["coordinator -> bob : prepare"]} = Muro.Trace.expected(c1_resumed)
  end

  test "restore validates schema, protocol fingerprint, snapshots, and replayed legality" do
    {:ok, s0} = Muro.Trace.start("examples/window-trace.muro")
    {:ok, s1, _} = Muro.Trace.step(s0, %{"action" => "recv", "role" => "window", "payload" => 4})
    {:ok, saved} = Muro.Trace.save(s1)

    # Round-trip from JSON binary works.
    assert {:ok, _} = Muro.Trace.restore("examples/window-trace.muro", JSON.encode!(saved))

    # Malformed JSON and non-object JSON.
    assert {:error, "invalid state: malformed JSON"} =
             Muro.Trace.restore("examples/window-trace.muro", "{bad")

    assert {:error, "invalid state: expected an object"} =
             Muro.Trace.restore("examples/window-trace.muro", "[1,2]")

    # Unsupported schema.
    assert {:error, msg} =
             Muro.Trace.restore("examples/window-trace.muro", Map.put(saved, "schema", "v99"))

    assert msg =~ "unsupported schema"

    # Missing or extra keys.
    assert {:error, msg} =
             Muro.Trace.restore("examples/window-trace.muro", Map.delete(saved, "line"))

    assert msg =~ "missing line"

    assert {:error, msg} =
             Muro.Trace.restore("examples/window-trace.muro", Map.put(saved, "extra", 1))

    assert msg =~ "unexpected extra"

    # Wrong protocol name (different session name).
    other_name = write("session ping := recv Nat end\n")

    assert {:error, msg} = Muro.Trace.restore(other_name, saved)
    assert msg =~ "state protocol mismatch"

    # Same protocol name, different protocol body (fingerprint mismatch!).
    same_name_diff_body = write("session window := recv (w : Nat) (send Nat end)\n")

    assert {:error, msg} = Muro.Trace.restore(same_name_diff_body, saved)
    assert msg =~ "fingerprint mismatch"

    # Same protocol name, linear instead of affine (fingerprint mismatch!).
    linear_window =
      write("""
      session %1 window :=
        recv (w : Nat)
          (send (d1 : Nat) {d1 ≤ w}
            (send (d2 : Nat) {d2 ≤ w}
              (recv Bit end)))
      """)

    assert {:error, msg} = Muro.Trace.restore(linear_window, saved)
    assert msg =~ "fingerprint mismatch"

    # Modified helper session called via sjump invalidates saved state.
    jump_v1 =
      write("""
      session s (n : Nat) := send (d : Nat) {d ≤ n} (s (suc n))
      session s0 := s 0
      """)

    jump_v2 =
      write("""
      session s (n : Nat) := send (d : Nat) {d ≤ n} (s n)
      session s0 := s 0
      """)

    {:ok, j0} = Muro.Trace.start(jump_v1, protocol: "s0")
    {:ok, j1, _} = Muro.Trace.step(j0, %{"action" => "send", "role" => "s0", "payload" => 0})
    {:ok, j_saved} = Muro.Trace.save(j1)
    assert {:error, msg} = Muro.Trace.restore(jump_v2, j_saved, protocol: "s0")
    assert msg =~ "fingerprint mismatch"

    # Tampered remaining protocol in snapshot is rejected.
    tampered_rem =
      update_in(saved, ["instances", Access.at(0), "remaining"], fn _ -> "end" end)

    assert {:error, msg} = Muro.Trace.restore("examples/window-trace.muro", tampered_rem)
    assert msg =~ "snapshot disagrees"

    # Tampered done flag in snapshot is rejected.
    tampered_done =
      update_in(saved, ["instances", Access.at(0), "done"], fn _ -> true end)

    assert {:error, msg} = Muro.Trace.restore("examples/window-trace.muro", tampered_done)
    assert msg =~ "snapshot disagrees"

    # Illegal event injected into saved events is rejected on replay.
    bad_ev = %{"line" => 2, "event" => %{"action" => "send", "role" => "window", "payload" => 9}}

    tampered_events =
      saved
      |> Map.put("line", 2)
      |> update_in(["instances", Access.at(0), "events"], &(&1 ++ [bad_ev]))

    assert {:error, msg} = Muro.Trace.restore("examples/window-trace.muro", tampered_events)
    assert msg =~ "is not legal"
    assert msg =~ "payload 9 is above the bound 4"

    # Duplicate instance ids rejected.
    dup_inst = Map.update!(saved, "instances", fn [one] -> [one, one] end)
    assert {:error, msg} = Muro.Trace.restore("examples/window-trace.muro", dup_inst)
    assert msg =~ "duplicate instance id"

    # Missing state file rejected cleanly.
    assert {:error, "missing state file no_such_state.json"} =
             Muro.Trace.restore_file("examples/window-trace.muro", "no_such_state.json")
  end

  test "splitting a trace at every point, saving, and restoring equals checking at once" do
    # 1. Interleaved multi-instance dependent window trace with comments and blank lines.
    window_lines = [
      "# interleaved two-instance window trace",
      ~s|{"id":"a","action":"recv","role":"window","payload":8}|,
      "",
      ~s|{"id":"b","action":"recv","role":"window","payload":2}|,
      ~s|{"id":"a","action":"send","role":"window","payload":7}|,
      ~s|{"id":"b","action":"send","role":"window","payload":2}|,
      "# second chunk",
      ~s|{"id":"a","action":"send","role":"window","payload":8}|,
      ~s|{"id":"b","action":"send","role":"window","payload":1}|,
      ~s|{"id":"a","action":"recv","role":"window","payload":0}|,
      ~s|{"id":"b","action":"recv","role":"window","payload":1}|
    ]

    assert_all_splits_agree(
      "examples/window-trace.muro",
      window_lines,
      complete: true,
      require_all_actions: true
    )

    # 2. A trace ending in a violation: split anywhere before the violation yields identical
    # refusal line, expected list, and full prefix.
    refusing_lines = [
      "# start",
      ~s|{"id":"a","action":"recv","role":"window","payload":3}|,
      ~s|{"id":"b","action":"recv","role":"window","payload":10}|,
      ~s|{"id":"a","action":"send","role":"window","payload":2}|,
      ~s|{"id":"a","action":"send","role":"window","payload":5}|
    ]

    assert_all_splits_agree("examples/window-trace.muro", refusing_lines, [])

    # 3. Guarded recursive table (`shadowS`).
    shadow_path = write(@shadow_rec)

    shadow_lines = [
      ~s|{"action":"choose","role":"shadow","label":"1"}|,
      ~s|{"action":"send","role":"shadow","payload":0}|,
      ~s|{"action":"choose","role":"shadow","label":"0"}|,
      ~s|{"action":"recv","role":"shadow","payload":1}|,
      ~s|{"action":"choose","role":"shadow","label":"1"}|
    ]

    assert_all_splits_agree(shadow_path, shadow_lines,
      require_all_actions: true,
      require_all_branches: true
    )

    # 4. Extended session jump (`stream-back` in examples/session-calls.muro).
    stream_lines = [
      ~s|{"action":"recv","role":"stream-back","payload":0}|,
      ~s|{"action":"recv","role":"stream-back","payload":1}|,
      ~s|{"action":"recv","role":"stream-back","payload":0}|,
      ~s|{"action":"recv","role":"stream-back","payload":2}|
    ]

    assert_all_splits_agree("examples/session-calls.muro", stream_lines, protocol: "stream-back")

    # 5. Choreography trace.
    choreo_lines = [
      ~s|{"action":"prepare","from":"coordinator","to":"alice"}|,
      ~s|{"action":"prepare","from":"coordinator","to":"bob"}|,
      ~s|{"action":"vote","from":"alice","to":"coordinator"}|,
      ~s|{"action":"vote","from":"bob","to":"coordinator"}|,
      ~s|{"action":"choose","role":"coordinator","label":"commit"}|,
      ~s|{"action":"commit","from":"coordinator","to":"alice"}|,
      ~s|{"action":"commit","from":"coordinator","to":"bob"}|
    ]

    assert_all_splits_agree(
      "examples/two-phase-commit.muro",
      choreo_lines,
      protocol: "two-phase-commit",
      complete: true
    )
  end

  test "live mode reports and flushes each message while the input stream is still open" do
    # 1. Process-synchronized streaming test via `Muro.Trace.live/2` callbacks:
    # proves output for line K arrives BEFORE line K+1 is supplied and BEFORE EOF.
    parent = self()

    worker =
      Task.async(fn ->
        reader = fn ->
          send(parent, :ready_for_line)

          receive do
            {:line, line} -> line
            :eof -> :eof
          end
        end

        writer = fn text -> send(parent, {:stdout, text}) end
        err_writer = fn text -> send(parent, {:stderr, text}) end

        Muro.Trace.live("examples/window-trace.muro",
          json: true,
          complete: true,
          input: reader,
          output: writer,
          err_output: err_writer
        )
      end)

    assert_receive :ready_for_line
    send(worker.pid, {:line, ~s|{"id":"x","action":"recv","role":"window","payload":4}\n|})
    assert_receive {:stdout, line1}, 1_000
    msg1 = JSON.decode!(line1)
    assert msg1["type"] == "step"
    assert msg1["ok"] == true
    assert msg1["id"] == "x"
    assert msg1["line"] == 1

    assert msg1["remaining"] ==
             "send (d1 : Nat) {d1 ≤ 4} (send (d2 : Nat) {d2 ≤ 4} (recv Bit end))"

    # Send a malformed line while stream stays open: reported immediately, state unchanged.
    assert_receive :ready_for_line
    send(worker.pid, {:line, "{not json\n"})
    assert_receive {:stdout, line2}, 1_000
    msg2 = JSON.decode!(line2)
    assert msg2["type"] == "error"
    assert msg2["ok"] == false
    assert msg2["line"] == 2
    assert msg2["reason"] == "malformed JSON"

    # Send a refused message while stream stays open: reported immediately, state unchanged.
    assert_receive :ready_for_line
    send(worker.pid, {:line, ~s|{"id":"x","action":"send","role":"window","payload":5}\n|})
    assert_receive {:stdout, line3}, 1_000
    msg3 = JSON.decode!(line3)
    assert msg3["type"] == "step"
    assert msg3["ok"] == false
    assert msg3["line"] == 3
    assert msg3["reason"] == "payload 5 is above the bound 4"

    assert msg3["remaining"] ==
             "send (d1 : Nat) {d1 ≤ 4} (send (d2 : Nat) {d2 ≤ 4} (recv Bit end))"

    # Interleave a second instance id "y" and finish "x" while stream stays open.
    assert_receive :ready_for_line
    send(worker.pid, {:line, ~s|{"id":"y","action":"recv","role":"window","payload":1}\n|})
    assert_receive {:stdout, line4}, 1_000
    msg4 = JSON.decode!(line4)
    assert msg4["ok"] == true and msg4["id"] == "y"

    assert_receive :ready_for_line
    send(worker.pid, {:line, ~s|{"id":"x","action":"send","role":"window","payload":4}\n|})
    assert_receive {:stdout, line5}, 1_000
    assert JSON.decode!(line5)["remaining"] == "send (d2 : Nat) {d2 ≤ 4} (recv Bit end)"

    # Close stdin: summary reports "y" and "x" incomplete, ok: false, stderr stayed empty.
    assert_receive :ready_for_line
    send(worker.pid, :eof)
    assert_receive {:stdout, summary_line}, 1_000
    summary = JSON.decode!(summary_line)
    assert summary["type"] == "summary"
    assert summary["ok"] == false
    assert summary["events"] == 3
    assert summary["instances"] == 2
    assert length(summary["incomplete"]) == 2
    refute_received {:stderr, _}

    assert {:error, _rep} = Task.await(worker, 5_000)
  end

  test "live mode flushes over a real OS pipe while stdin stays open" do
    # Spawn an actual child `elixir` process running `Muro.CLI.main` behind a
    # tiny python3 pipe driver so we can write one line, wait for the flushed
    # stdout response while stdin is still open, and then close stdin cleanly.
    ebins =
      Mix.Project.build_path()
      |> Path.join("lib/*/ebin")
      |> Path.wildcard()
      |> Enum.map(&Path.expand/1)

    elixir = System.find_executable("elixir")
    python = System.find_executable("python3")
    assert elixir != nil and python != nil

    script = """
    import json, subprocess, sys

    elixir = sys.argv[1]
    spec = sys.argv[2]
    ebins = sys.argv[3:]
    cmd = [elixir]
    for e in ebins:
        cmd.extend(["-pa", e])
    cmd.extend([
        "-e",
        ":application.load(:muro); code = Muro.CLI.main([\\"trace\\", System.argv() |> hd(), \\"--live\\", \\"--json\\", \\"--complete\\"]); System.halt(code)",
        "--",
        spec,
    ])

    proc = subprocess.Popen(
        cmd,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        bufsize=1,
    )

    steps = [
        {"action": "recv", "role": "window", "payload": 8},
        {"action": "send", "role": "window", "payload": 5},
        {"action": "send", "role": "window", "payload": 8},
        {"action": "recv", "role": "window", "payload": 0},
    ]

    responses = []
    for step in steps:
        proc.stdin.write(json.dumps(step) + "\\n")
        proc.stdin.flush()
        # Must receive this line BEFORE writing the next line or closing stdin!
        line = proc.stdout.readline()
        assert line, "EOF before live response"
        responses.append(json.loads(line))

    proc.stdin.close()
    summary_line = proc.stdout.readline()
    assert summary_line, "missing summary line on EOF"
    summary = json.loads(summary_line)
    rest_out = proc.stdout.read()
    stderr = proc.stderr.read()
    code = proc.wait(timeout=10)

    print(json.dumps({
        "code": code,
        "stderr": stderr,
        "rest_out": rest_out,
        "responses": responses,
        "summary": summary,
    }))
    """

    {out, 0} =
      System.cmd(
        python,
        ["-c", script, elixir, Path.expand("examples/window-trace.muro") | ebins],
        stderr_to_stdout: true
      )

    result = JSON.decode!(out)
    assert result["code"] == 0
    assert result["stderr"] == ""
    assert result["rest_out"] == ""

    [r1, r2, r3, r4] = result["responses"]
    assert r1["ok"] == true and r1["line"] == 1
    assert r1["remaining"] == "send (d1 : Nat) {d1 ≤ 8} (send (d2 : Nat) {d2 ≤ 8} (recv Bit end))"
    assert r2["ok"] == true and r2["line"] == 2
    assert r2["remaining"] == "send (d2 : Nat) {d2 ≤ 8} (recv Bit end)"
    assert r3["ok"] == true and r3["line"] == 3
    assert r3["remaining"] == "recv Bit end"
    assert r4["ok"] == true and r4["line"] == 4 and r4["done"] == true
    assert result["summary"]["type"] == "summary"
    assert result["summary"]["ok"] == true
    assert result["summary"]["events"] == 4
    assert result["summary"]["finished"] == %{"done" => 1, "total" => 1}
  end

  test "live mode handles empty stdin, --complete, malformed input, and multiple ids in CLI" do
    # Empty stdin on unfinished protocol: ok without --complete, exit 1 with --complete.
    {out0, err0, 0} = cli_with_stdin(["trace", "examples/window-trace.muro", "--live"], "")
    assert err0 == ""
    assert out0 =~ "events: 0\n"
    assert out0 =~ "finished: 0/1\n"

    {out1, err1, 1} =
      cli_with_stdin(["trace", "examples/window-trace.muro", "--live", "--complete"], "")

    assert out1 =~ "finished: 0/1\n"
    assert err1 =~ "incomplete: instance \"\"\n"

    # Passing `-` explicitly with `--live` is accepted.
    {out_dash, err_dash, 0} =
      cli_with_stdin(
        ["trace", "examples/window-trace.muro", "-", "--live"],
        ~s|{"action":"recv","role":"window","payload":2}\n|
      )

    assert err_dash == ""
    assert out_dash =~ "line 1: ok | remaining: send (d1 : Nat) {d1 ≤ 2}"

    # Malformed input + bad id + multi-instance ids in text live mode.
    mixed = """
    # comment line
    {"id":"a","action":"recv","role":"window","payload":2}
    [1,2,3]
    {"id":99,"action":"recv","role":"window","payload":2}
    {"id":"b","action":"recv","role":"window","payload":1}
    {"id":"a","action":"send","role":"window","payload":2}
    """

    {mout, merr, 1} = cli_with_stdin(["trace", "examples/window-trace.muro", "--live"], mixed)
    assert mout =~ "line 2 [a]: ok | remaining: send (d1 : Nat) {d1 ≤ 2}"
    assert mout =~ "line 5 [b]: ok | remaining: send (d1 : Nat) {d1 ≤ 1}"
    assert mout =~ "line 6 [a]: ok | remaining: send (d2 : Nat) {d2 ≤ 2}"
    assert mout =~ "events: 3\n"
    assert mout =~ "instances: 2\n"
    assert merr =~ "line 3: expected an object\n"
    assert merr =~ "line 4: id must be a string\n"

    # Invalid loaded state exits 1 with a clear error message.
    bad_state = Path.join(tmp_dir(), "bad.state.json")
    File.write!(bad_state, "{broken\n")

    {bout, berr, 1} =
      cli_with_stdin(
        ["trace", "examples/window-trace.muro", "--live", "--load-state", bad_state],
        ""
      )

    assert bout == ""
    assert berr =~ "invalid state: malformed JSON"

    # Mix task matches CLI in live mode.
    live_in = """
    {"action":"recv","role":"window","payload":8}
    {"action":"send","role":"window","payload":5}
    """

    {cli_out, cli_err, cli_code} =
      cli_with_stdin(["trace", "examples/window-trace.muro", "--live"], live_in)

    {mix_out, mix_err, mix_code} =
      mix_with_stdin(["examples/window-trace.muro", "--live"], live_in)

    assert cli_code == 0 and mix_code == 0
    assert cli_out == mix_out
    assert cli_err == mix_err

    # Splitting a live run at every point with --save-state / --load-state yields the
    # same final summary as running live all at once.
    live_lines = [
      ~s|{"id":"a","action":"recv","role":"window","payload":6}|,
      ~s|{"id":"b","action":"recv","role":"window","payload":3}|,
      ~s|{"id":"a","action":"send","role":"window","payload":6}|,
      ~s|{"id":"b","action":"send","role":"window","payload":1}|,
      ~s|{"id":"a","action":"send","role":"window","payload":4}|,
      ~s|{"id":"b","action":"send","role":"window","payload":3}|,
      ~s|{"id":"a","action":"recv","role":"window","payload":0}|,
      ~s|{"id":"b","action":"recv","role":"window","payload":1}|
    ]

    {full_out, full_err, 0} =
      cli_with_stdin(
        ["trace", "examples/window-trace.muro", "--live", "--json", "--complete"],
        join_lines(live_lines)
      )

    assert full_err == ""

    full_summary =
      full_out |> String.trim() |> String.split("\n") |> List.last() |> JSON.decode!()

    for k <- 0..length(live_lines) do
      sf = Path.join(tmp_dir(), "live_split_#{k}.state.json")

      {_o1, e1, 0} =
        cli_with_stdin(
          ["trace", "examples/window-trace.muro", "--live", "--json", "--save-state", sf],
          live_lines |> Enum.take(k) |> join_lines()
        )

      assert e1 == ""

      {o2, e2, 0} =
        cli_with_stdin(
          [
            "trace",
            "examples/window-trace.muro",
            "--live",
            "--json",
            "--load-state",
            sf,
            "--complete"
          ],
          live_lines |> Enum.drop(k) |> join_lines()
        )

      assert e2 == ""
      split_summary = o2 |> String.trim() |> String.split("\n") |> List.last() |> JSON.decode!()
      assert split_summary == full_summary
    end
  end

  defp mix_with_stdin(args, stdin) do
    parent = self()

    stdout =
      capture_io(stdin, fn ->
        stderr =
          capture_io(:stderr, fn ->
            code =
              try do
                Mix.Tasks.Muro.Trace.run(args)
                0
              catch
                :exit, {:shutdown, c} -> c
              end

            send(parent, {:code, code})
          end)

        send(parent, {:stderr, stderr})
      end)

    assert_received {:stderr, stderr}
    assert_received {:code, code}
    {Muro.Test.MixOutput.drop_project_headers(stdout), stderr, code}
  end

  defp assert_all_splits_agree(spec_path, lines, opts) do
    full_text = Enum.join(lines, "\n") <> "\n"
    {full_status, full_report} = Muro.Trace.check(spec_path, {:text, full_text}, opts)

    for k <- 0..length(lines) do
      part1 = lines |> Enum.take(k) |> join_lines()
      part2 = lines |> Enum.drop(k) |> join_lines()
      state_file = Path.join(tmp_dir(), "split_#{k}.state.json")

      # Check part 1 with save_state (without --complete or coverage flags, since part 1 is a prefix).
      part1_opts =
        opts
        |> Keyword.drop([:complete, :require_all_actions, :require_all_branches])
        |> Keyword.put(:save_state, state_file)

      {p1_status, p1_report} = Muro.Trace.check(spec_path, {:text, part1}, part1_opts)

      if p1_status == :ok do
        assert File.regular?(state_file)

        {p2_status, p2_report} =
          Muro.Trace.check(spec_path, {:text, part2}, Keyword.put(opts, :load_state, state_file))

        assert p2_status == full_status, "split #{k} status mismatch"
        assert p2_report.text == full_report.text, "split #{k} text mismatch"
        assert p2_report.stderr == full_report.stderr, "split #{k} stderr mismatch"
        assert p2_report.json == full_report.json, "split #{k} json mismatch"
      else
        # If the violation already happened inside part 1, part 1 itself must match full.
        assert full_status == :error
        assert p1_report.text == full_report.text
        assert p1_report.stderr == full_report.stderr
        assert p1_report.json == full_report.json
      end
    end
  end

  defp join_lines([]), do: ""
  defp join_lines(lines), do: Enum.join(lines, "\n") <> "\n"

  defp cli_with_stdin(argv, stdin) do
    parent = self()

    stdout =
      capture_io(stdin, fn ->
        stderr =
          capture_io(:stderr, fn ->
            send(parent, {:code, Muro.CLI.main(argv)})
          end)

        send(parent, {:stderr, stderr})
      end)

    assert_received {:stderr, stderr}
    assert_received {:code, code}
    {stdout, stderr, code}
  end

  defp write(body) do
    dir = tmp_dir()
    path = Path.join(dir, "book.muro")
    File.write!(path, body)
    path
  end

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_trace_deriv_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
