defmodule Muro.EmitLeanSessionTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 600_000

  @lean System.find_executable("lean")
  @lean_skip if(@lean, do: false, else: "lean is not available")

  alias Muro.Emit.Lean
  alias Muro.Family.Step

  @go_ok [
    "examples/computed.muro",
    "examples/dual.muro",
    "examples/field-bindings.muro",
    "examples/indexed.muro",
    "examples/keyed-commands.muro",
    "examples/keyed-publish.muro",
    "examples/keyed-release.muro",
    "examples/keyed-rollback.muro",
    "examples/keyed-slots.muro",
    "examples/linear.muro",
    "examples/located.muro",
    "examples/may-fail-control.muro",
    "examples/may-fail-free.muro",
    "examples/may-fail-send.muro",
    "examples/meet.muro",
    "examples/pair-bindings.muro",
    "examples/ping.muro",
    "examples/prefix.muro",
    "examples/recursive.muro",
    "examples/release-plan.muro",
    "examples/release-rollout.muro",
    "examples/temporal.muro",
    "examples/two-phase-commit.muro"
  ]

  @banned ~r/\b(sorry|partial|unsafe|native_decide|axiom|implemented_by)\b|panic!/

  defp render!(path, opts \\ []) do
    {:ok, book} = Muro.Load.file(path)
    {:ok, src} = Lean.render(book, path, opts)
    src
  end

  defp outline!(path) do
    {:ok, book} = Muro.Load.file(path)
    {:ok, outline} = Lean.outline(book, path)
    {book, outline}
  end

  defp write_book!(name, text) do
    dir = Path.join(System.tmp_dir!(), "muro-lean-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, name)
    File.write!(path, text)
    path
  end

  # `System.cmd/3` needs a binary. `@lean` is `nil` when `lean` is not on
  # PATH, so pass `"lean"` then. Those tests are skipped; without this
  # Elixir 1.20 warns `System.cmd(nil, …)` and `--warnings-as-errors`
  # aborts a green run, as CI does.
  defp lean!(src) do
    dir = Path.join(System.tmp_dir!(), "muro-lean-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    file = Path.join(dir, "Book.lean")
    File.write!(file, src)
    {out, code} = System.cmd(@lean || "lean", [file], stderr_to_stdout: true)
    File.rm_rf!(dir)
    {out, code}
  end

  defp with_guards(src, guards) do
    [_, close] = Regex.run(~r/\n(end [A-Za-z.]+\n)\z/, src)
    String.replace_suffix(src, close, guards <> "\n\n" <> close)
  end

  defp refused(path) do
    case Muro.Load.file(path) do
      {:error, msg} -> {:error, msg}
      {:ok, book} -> Lean.render(book, path)
    end
  end

  defp refused_text(name, text), do: name |> write_book!(text) |> refused()

  test "a book the Go backend accepts is a Lean file with no banned construct" do
    for path <- @go_ok do
      src = render!(path)
      assert src =~ "namespace "
      assert src =~ "Except "
      refute src =~ @banned, path
      assert String.ends_with?(src, "\n")
    end
  end

  test "a session step is the label, and a small machine has a decide theorem" do
    src = render!("examples/ping.muro")
    assert src =~ "The step is the label: a payload value is not an argument."
    assert src =~ "def pingStep (s : PingState) (l : PingLabel) : Except PingErr PingState :="
    assert src =~ "theorem pingStepSpec :"
    assert src =~ ":= by decide"
    assert src =~ "theorem pingDoneExact :"
  end

  test "a monitor past the decide cap keeps one rfl example per accepted step" do
    src = render!("examples/release-plan.muro")
    assert src =~ "pairs, so the full matrix is not a decide theorem."
    assert src =~ "example : planStep "
    assert src =~ ":= by rfl"
    refute src =~ "theorem planStepSpec :"
  end

  test "a keyed family is a dispatcher and has no decide theorem over keys" do
    src = render!("examples/keyed-release.muro")
    assert src =~ "namespace Rollout"
    assert src =~ "def arrive (st : muroFamState)"
    assert src =~ "muroFamErr"
    assert src =~ "theorem newFloor : new.floor = -1 := by rfl"
    assert src =~ "theorem newNext : new.next = (0 : Int) := by rfl"
    assert src =~ "The key set is unbounded, so rollout has no decide theorem over keys."
    assert src =~ "untilKind"
    assert src =~ "-- temporal front-before-worker: not emitted"
    assert src =~ "The key set is unbounded, so front-before-worker is not a decide theorem."
    refute src =~ "inductive muroFamDep where"
  end

  test "a family of a choreography reuses the monitor and does not include the row engine" do
    src = render!("examples/release-rollout.muro")
    assert src =~ "namespace Rollout"
    assert src =~ "def stepShared"
    assert src =~ "theorem newShared : new.shared = .Msg1 := by rfl"
    assert src =~ "-- temporal front-first: not emitted"
    refute src =~ "def muroFamArrive"
  end

  test "a data type and a run keep their names when a session would take them" do
    data =
      write_book!("clash-data.muro", """
      data Ping : Type where
        wrap : Nat → Ping

      def kept : run Nat := 0

      session ping := recv Nat end
      """)

    src = render!(data)
    assert src =~ "inductive Ping : Type where"
    assert src =~ "inductive Ping_2State where"
    assert src =~ "def ping_2Step"
    refute src =~ "inductive PingState where"

    run =
      write_book!("clash-run.muro", """
      def pingStep : run Nat := 0

      session ping := recv Nat end
      """)

    src = render!(run)
    assert src =~ "def pingStep : Nat :="
    assert src =~ "def pingStep_2 (s : PingState)"
    refute src =~ @banned
  end

  test "a kind named arrive claims the dispatcher function" do
    path =
      write_book!("arrive.muro", """
      data Step : Type where
        arrive : Step

      data Report : Type where
        ok : Report

      session task-work := send Report end
      session server-wait := recv Report end

      conform task : task-work := put ok done

      conform server : server-wait :=
        get (r : Report) done

      meet slot : server with task buffer 1

      family box : slot per key of Step
        arrive never held
      """)

    src = render!(path)
    # The data constructor already claimed `arrive`, so the kind index
    # and the dispatcher take the next free names.
    assert src =~ "| arrive : Step"
    assert src =~ "def arrive_2 : Nat := 0"
    assert src =~ "def arrive_3 (st : muroFamState)"
    refute src =~ "def arrive : Nat :="
  end

  test "a session named nat is claimed against the Lean core name Nat" do
    path =
      write_book!("core-session.muro", """
      session nat := recv Nat end
      """)

    src = render!(path)
    # Name.camel already maps a core name to `NatBook`, so the type is
    # not claimed as `Nat` / `Nat_2`.
    assert src =~ "inductive NatBookState where"
    assert src =~ "def natBookStep"
    refute src =~ "inductive Nat_2State where"
    refute src =~ "inductive NatState where"
    refute src =~ "inductive Nat where"
  end

  test "a run named done and a session done constructor stay distinct" do
    path =
      write_book!("done-run.muro", """
      def done : run Nat := 0

      session ping := recv Nat end
      """)

    src = render!(path)
    assert src =~ "def done : Nat :="
    assert src =~ "| done_2"
    refute src =~ "| done\n"
  end

  test "a constructor named pingStep claims the session step" do
    path =
      write_book!("ctor-step.muro", """
      data T : Type where
        pingStep : T

      session ping := recv Nat end
      """)

    src = render!(path)
    assert src =~ "pingStep : T"
    assert src =~ "def pingStep_2"
    refute src =~ "def pingStep ("
  end

  test "a family kind does not take a runtime helper name" do
    path =
      write_book!("helper-kind.muro", """
      data Step : Type where
        muroBLen : Step

      data Report : Type where
        ok : Report

      session task-work := send Report end
      session server-wait := recv Report end

      conform task : task-work := put ok done

      conform server : server-wait :=
        get (r : Report) done

      meet slot : server with task buffer 1

      family box : slot per key of Step
        muroBLen never held
      """)

    src = render!(path)
    # The runtime helper keeps `muroBLen`. The constructor and the kind
    # index are claimed against that reserved name.
    assert src =~ "def muroBLen ("
    assert src =~ "| muroBLen_2 :"
    assert src =~ "def muroBLen_3 : Nat := 0"
    refute src =~ "| muroBLen :"
    refute src =~ "def muroBLen : Nat :="
  end

  test "a session, monitor, or family named rfl, not, or min is claimed" do
    for name <- ~w(rfl not min) do
      src = render!(session_named(name))
      refute_bare_def(src, name)
      assert_closed_src(src)

      src = render!(monitor_named(name))
      refute_bare_def(src, name)
      assert_closed_src(src)

      src = render!(family_named(name))
      refute_bare_def(src, name)
      assert_closed_src(src)
    end
  end

  test "books the machine image cannot represent are refused by name" do
    assert {:error, msg} = refused("examples/async-meetings.muro")
    assert msg =~ "lean: unsupported protocol"

    assert {:error, msg} = refused("examples/session-calls.muro")
    assert msg =~ "lean: unsupported protocol"

    assert {:error, msg} = refused("examples/field-choice.muro")
    assert msg =~ "lean: run case"

    assert {:error, msg} = refused("examples/value-protocols.muro")
    assert msg =~ "lean: run case"

    assert {:error, msg} = refused("examples/bounded-fields.muro")
    assert msg =~ "cannot call run"

    assert {:error, msg} = refused("examples/bounded-split.muro")
    assert msg =~ "cannot call run"

    assert {:error, msg} = refused("examples/seated.muro")
    assert msg =~ "seen is not a state machine"

    assert {:error, msg} = refused("examples/talk.muro")
    assert msg =~ "seen is not a state machine"
  end

  test "a meeting that does not check is not emitted" do
    assert {:error, _} = refused("examples/may-fail-hold.muro")
    assert {:error, _} = refused("examples/may-fail-missing.muro")
  end

  test "a jump that carries a value is refused by name" do
    path =
      write_book!("stream.muro", """
      session stream (n : Nat) := send (d : Nat) {d ≤ n} (stream (suc n))
      """)

    assert {:error, "lean: unsupported session stream"} = refused(path)
  end

  test "a machine past the state cap is refused with the count" do
    assert {:error, "lean: unsupported session (257)"} =
             refused_text("sends.muro", Muro.GoNameBooks.send_chain(254))

    assert {:error, "lean: unsupported choreography (257)"} =
             refused_text("talk.muro", Muro.GoNameBooks.message_chain(255))

    assert {:error, "lean: unsupported family"} =
             refused_text("wide.muro", Muro.GoNameBooks.wide_family())

    assert {:error, "lean: failure arm continues the protocol"} =
             refused_text("fail.muro", Muro.GoNameBooks.continuing_fail())

    assert {:error, "lean: dual jump"} = refused_text("dual.muro", Muro.GoNameBooks.dual_jump())
  end

  describe "lean" do
    @describetag :lean
    @describetag skip: @lean_skip

    test "every accepted example elaborates" do
      for path <- @go_ok do
        assert {"", 0} == lean!(render!(path)), path
      end
    end

    test "session traces agree with the fsm dispatcher" do
      assert {"", 0} == lean!(session_file("examples/ping.muro"))
      assert {"", 0} == lean!(session_file("examples/meet.muro"))
      assert {"", 0} == lean!(session_file("examples/indexed.muro"))
      assert {"", 0} == lean!(session_file("examples/may-fail-send.muro"))
      assert {"", 0} == lean!(session_file("examples/two-phase-commit.muro"))
    end

    test "a choreography monitor agrees with the fsm dispatcher" do
      assert {"", 0} == lean!(monitor_file("examples/release-plan.muro", "plan"))
      assert {"", 0} == lean!(monitor_file("examples/two-phase-commit.muro", "two-phase-commit"))
    end

    test "a family of a choreography agrees with the fsm dispatcher" do
      assert {"", 0} == lean!(cfam_file("examples/release-rollout.muro"))
    end

    test "keyed families agree with Family.Step" do
      for path <- [
            "examples/keyed-release.muro",
            "examples/keyed-publish.muro",
            "examples/keyed-rollback.muro",
            "examples/keyed-slots.muro",
            "examples/keyed-commands.muro"
          ] do
        assert {"", 0} == lean!(family_file(path, &generic_script/1)), path
      end
    end

    test "once-step scripts agree with Family.Step" do
      for {file, ops} <- once_scripts() do
        text = Map.fetch!(once_books(), file)
        path = write_book!(file, text)
        assert {"", 0} == lean!(family_file(path, fn _fam -> ops end)), file
      end
    end

    test "a colliding session name elaborates" do
      data =
        write_book!("clash-data.muro", """
        data Ping : Type where
          wrap : Nat → Ping

        def kept : run Nat := 0

        session ping := recv Nat end
        """)

      run =
        write_book!("clash-run.muro", """
        def pingStep : run Nat := 0

        session ping := recv Nat end
        """)

      assert {"", 0} == lean!(render!(data))
      assert {"", 0} == lean!(render!(run))
    end

    test "a session, constructor, or family name collision elaborates" do
      nat =
        write_book!("core-session.muro", """
        session nat := recv Nat end
        """)

      done =
        write_book!("done-run.muro", """
        def done : run Nat := 0

        session ping := recv Nat end
        """)

      step =
        write_book!("ctor-step.muro", """
        data T : Type where
          pingStep : T

        session ping := recv Nat end
        """)

      arrive =
        write_book!("arrive.muro", """
        data Step : Type where
          arrive : Step

        data Report : Type where
          ok : Report

        session task-work := send Report end
        session server-wait := recv Report end

        conform task : task-work := put ok done

        conform server : server-wait :=
          get (r : Report) done

        meet slot : server with task buffer 1

        family box : slot per key of Step
          arrive never held
        """)

      helper =
        write_book!("helper-kind.muro", """
        data Step : Type where
          muroBLen : Step

        data Report : Type where
          ok : Report

        session task-work := send Report end
        session server-wait := recv Report end

        conform task : task-work := put ok done

        conform server : server-wait :=
          get (r : Report) done

        meet slot : server with task buffer 1

        family box : slot per key of Step
          muroBLen never held
        """)

      assert {"", 0} == lean!(render!(nat))
      assert {"", 0} == lean!(render!(done))
      assert {"", 0} == lean!(render!(step))
      assert {"", 0} == lean!(render!(arrive))
      assert {"", 0} == lean!(render!(helper))

      for name <- ~w(rfl not min) do
        assert {"", 0} == lean!(render!(session_named(name))), name
        assert {"", 0} == lean!(render!(monitor_named(name))), name
        assert {"", 0} == lean!(render!(family_named(name))), name
      end
    end
  end

  defp session_named(name) do
    write_book!("session-#{name}.muro", """
    session #{name} := recv Nat end
    """)
  end

  defp monitor_named(name) do
    write_book!("monitor-#{name}.muro", """
    data Report : Type where
      ok : Report

    session task-work := send Report end
    session server-wait := recv Report end

    conform task : task-work := put ok done

    conform server : server-wait :=
      get (r : Report) done

    meet #{name} : server with task buffer 1
    """)
  end

  defp family_named(name) do
    write_book!("family-#{name}.muro", """
    data Step : Type where
      go : Step

    data Report : Type where
      ok : Report

    session task-work := send Report end
    session server-wait := recv Report end

    conform task : task-work := put ok done

    conform server : server-wait :=
      get (r : Report) done

    meet slot : server with task buffer 1

    family #{name} : slot per key of Step
      go never held
    """)
  end

  defp refute_bare_def(src, name) do
    refute src =~
             ~r/^(def|inductive|theorem|abbreviation|structure|class|example) #{Regex.escape(name)}(\s|:)/m,
           "reserved #{name} was emitted unqualified"
  end

  defp assert_closed_src(src) do
    allowed =
      Lean.Pure.reserved()
      |> MapSet.union(MapSet.new(Lean.Idents.bound(src)))
      |> MapSet.union(MapSet.new(Lean.Name.keywords()))

    stray = Enum.reject(Lean.Idents.bare(src), &MapSet.member?(allowed, &1))
    assert stray == [], "unreserved bare identifiers: #{inspect(stray)}"
  end

  defp session_file(path) do
    {_book, outline} = outline!(path)
    {parent, _src} = fsm!(path)
    guards = Enum.map_join(session_scripts(path), "\n", &session_guard(outline, parent, &1))
    with_guards(render!(path), guards)
  end

  defp session_scripts("examples/ping.muro") do
    [
      {"ping", [{:send, 0}, {:recv, 0}, {:recv, 0}, {:send, 0}, {:send, 0}]},
      {"pick", [{:send, {:pick, :b0}}, {:send, 0}]},
      {"pick", [{:send, {:pick, :b1}}, {:send, 0}, {:send, 0}]},
      {"both-arms", [{:recv, {:pick, :b0}}]},
      {"both-arms", [{:recv, {:pick, :b1}}, {:send, 0}]},
      {"open", [{:send, 0}]}
    ]
  end

  defp session_scripts("examples/meet.muro") do
    [
      {"ping", [{:recv, 0}, {:send, 0}]},
      {"choice", [{:send, {:pick, :b0}}]},
      {"choice", [{:send, {:pick, :b1}}, {:send, 0}]},
      {"offered", [{:recv, {:pick, :b1}}, {:recv, 0}]}
    ]
  end

  defp session_scripts("examples/indexed.muro") do
    [
      {"route", [{:recv, :b0}, {:send, 0}, {:send, 0}]},
      {"route", [{:recv, :b1}, {:recv, 0}, {:recv, :b0}]},
      {"echo-bit", [{:recv, :b0}, {:send, :b0}, {:send, :b1}]}
    ]
  end

  defp session_scripts("examples/may-fail-send.muro") do
    [
      {"server-work", [{:down, nil}, {:send, 0}, {:down, nil}, {:recv, :ok}]},
      {"task-work", [{:down, nil}, {:recv, 0}, {:send, :ok}]}
    ]
  end

  defp session_scripts("examples/two-phase-commit.muro") do
    [
      {"ca", [{:send, :tt}, {:recv, :tt}, {:send, {:pick, :b0}}, {:send, :tt}]},
      {"ca", [{:send, :tt}, {:recv, :tt}, {:send, {:pick, :b1}}, {:send, :tt}]},
      {"ab", [{:idle, :tt}]}
    ]
  end

  defp session_guard(outline, parent, {name, events}) do
    sess = Enum.find(outline.sessions, &(&1.name == name))
    mod = child(parent, name)
    st = mod.init()
    dot = sess.start

    frames = [
      %{call: "#{sess.done} #{dot}", pat: bool(dot == sess.done_dot)},
      %{
        call: "#{sess.step} .#{sess.states |> hd()} .#{hd(sess.labels)}",
        pat: ".error .badState"
      }
    ]

    frames =
      Enum.reduce(events, {frames, st, dot}, fn ev, {frames, st, dot} ->
        label = label_of(sess, dot, ev)
        arm = Enum.find(sess.arms, &(&1.from == dot and &1.label == label))

        case fsm_step(mod, st, ev) do
          {:ok, st2} ->
            assert arm != nil, "#{name} fsm accepted #{inspect(ev)} at #{dot}"
            assert mod.done?(st2) == (arm.dest == sess.done_dot)

            frames = frames ++ [%{call: "#{sess.step} #{dot} #{label}", pat: ".ok #{arm.dest}"}]

            frames =
              frames ++
                [%{call: "#{sess.done} #{arm.dest}", pat: bool(arm.dest == sess.done_dot)}]

            {frames, st2, arm.dest}

          {:error, reason} ->
            assert arm == nil,
                   "#{name} fsm refused #{inspect(reason)} but the image accepts #{dot} #{label}"

            frames = frames ++ [%{call: "#{sess.step} #{dot} #{label}", pat: ".error .illegal"}]
            {frames, st, dot}
        end
      end)
      |> elem(0)

    nest_guard(frames)
  end

  # A bit payload is the label only where that bit chooses the next state.
  # On a plain send or receive the label is the direction.
  defp label_of(_sess, _dot, {:down, _}), do: ".down"
  defp label_of(_sess, _dot, {:idle, _}), do: ".idle"
  defp label_of(_sess, _dot, {_dir, {:pick, :b0}}), do: ".pick0"
  defp label_of(_sess, _dot, {_dir, {:pick, :b1}}), do: ".pick1"

  defp label_of(sess, dot, {dir, bit}) when bit in [:b0, :b1] do
    preferred = if(bit == :b0, do: ".bit0", else: ".bit1")
    fallback = if(dir == :send, do: ".send", else: ".recv")

    if Enum.any?(sess.arms, &(&1.from == dot and &1.label == preferred)),
      do: preferred,
      else: fallback
  end

  defp label_of(_sess, _dot, {:send, _}), do: ".send"
  defp label_of(_sess, _dot, {:recv, _}), do: ".recv"

  defp fsm_step(mod, st, {:idle, v}), do: mod.send(st, v)
  defp fsm_step(mod, st, {:send, v}), do: mod.send(st, v)
  defp fsm_step(mod, st, {:recv, v}), do: mod.recv(st, v)
  defp fsm_step(mod, st, {:down, nil}), do: mod.down(st)
  defp fsm_step(mod, st, {:down, reason}), do: mod.down(st, reason)

  defp monitor_file(path, name) do
    {_book, outline} = outline!(path)
    mon = Enum.find(outline.monitors, &(&1.name == name))
    {parent, _} = fsm!(path)
    mod = child(parent, name)
    with_guards(render!(path), monitor_guard(mon, mod))
  end

  defp monitor_guard(mon, mod) do
    st = mod.init()
    assert mod.done?(st) == (mon.start == mon.done_dot)
    {frames, _st, dot} = follow_monitor(mon, mod, st, mon.start, [])
    illegal = Enum.find(mon.arms, &(&1.from != dot)) || hd(mon.arms)

    frames =
      frames ++
        [
          %{
            call: "#{mon.step} #{dot} #{illegal.event}",
            pat: ".error .illegal"
          }
        ]

    _ = fsm_monitor(mod, st, illegal)
    nest_guard(frames)
  end

  defp follow_monitor(mon, mod, st, dot, frames) do
    case Enum.filter(mon.arms, &(&1.from == dot)) do
      [arm] ->
        case fsm_monitor(mod, st, arm) do
          {:ok, st2} ->
            assert mod.done?(st2) == (arm.dest == mon.done_dot)

            frames =
              frames ++ [%{call: "#{mon.step} #{dot} #{arm.event}", pat: ".ok #{arm.dest}"}]

            frames =
              frames ++ [%{call: "#{mon.done} #{arm.dest}", pat: bool(arm.dest == mon.done_dot)}]

            follow_monitor(mon, mod, st2, arm.dest, frames)

          {:error, reason} ->
            flunk("monitor #{mon.name} refused #{inspect(arm.raw)}: #{inspect(reason)}")
        end

      [] ->
        {frames, st, dot}

      arms ->
        arm = hd(arms)

        case fsm_monitor(mod, st, arm) do
          {:ok, st2} ->
            frames =
              frames ++ [%{call: "#{mon.step} #{dot} #{arm.event}", pat: ".ok #{arm.dest}"}]

            {frames, st2, arm.dest}

          {:error, reason} ->
            flunk("monitor #{mon.name} refused #{inspect(arm.raw)}: #{inspect(reason)}")
        end
    end
  end

  defp fsm_monitor(mod, st, %{raw: {:msg, from, to, label}}) do
    mod.step(st, atom(from), atom(to), atom(label))
  end

  defp fsm_monitor(mod, st, %{raw: {:choose, role, label}}) do
    mod.choose(st, atom(role), atom(label))
  end

  defp cfam_file(path) do
    {_book, outline} = outline!(path)
    mon = hd(outline.monitors)
    cfam = hd(outline.cfams)
    {parent, _} = fsm!(path)
    mod = child(parent, cfam.name)
    with_guards(render!(path), cfam_guard(cfam, mon, mod))
  end

  defp cfam_guard(cfam, mon, mod) do
    assert mon.pre_states != []
    st = mod.init()
    refute mod.shared_done?(st)
    expr = "#{cfam.ns}.#{cfam.fns["new"]}"
    {frames, st, dot, expr, n} = walk_pre(mon, mod, st, mon.start, expr, cfam, [], 0)
    [arm] = Enum.filter(mon.arms, &(&1.from == dot))
    step = "#{cfam.ns}.#{cfam.fns["step"]}"
    step_shared = "#{cfam.ns}.#{cfam.fns["stepShared"]}"

    case fsm_key(mod, st, "a", arm) do
      {:ok, st2} ->
        frames = frames ++ [%{call: "#{step} #{expr} \"a\" #{arm.event}", pat: ".ok st#{n}"}]

        case fsm_shared(mod, st2, arm) do
          {:error, _} ->
            frames =
              frames ++
                [%{call: "#{step_shared} st#{n} #{arm.event}", pat: ".error .illegal"}]

            nest_guard(frames)

          other ->
            flunk("step_shared after the preamble: #{inspect(other)}")
        end

      other ->
        flunk("per-key step #{inspect(arm.raw)}: #{inspect(other)}")
    end
  end

  defp walk_pre(mon, mod, st, dot, expr, cfam, frames, n) do
    if dot not in mon.pre_states do
      {frames, st, dot, expr, n}
    else
      [arm] = Enum.filter(mon.arms, &(&1.from == dot))

      case fsm_shared(mod, st, arm) do
        {:ok, st2} ->
          step_shared = "#{cfam.ns}.#{cfam.fns["stepShared"]}"

          pat = ".ok (st#{n}@{ shared := #{arm.dest}, keys := [] })"

          frames =
            frames ++ [%{call: "#{step_shared} #{expr} #{arm.event}", pat: pat}]

          walk_pre(mon, mod, st2, arm.dest, "st#{n}", cfam, frames, n + 1)

        {:error, reason} ->
          flunk("preamble #{inspect(arm.raw)}: #{inspect(reason)}")
      end
    end
  end

  defp fsm_shared(mod, st, %{raw: {:msg, from, to, label}}) do
    mod.step_shared(st, atom(from), atom(to), atom(label))
  end

  defp fsm_shared(mod, st, %{raw: {:choose, role, label}}) do
    mod.choose_shared(st, atom(role), atom(label))
  end

  defp fsm_key(mod, st, key, %{raw: {:msg, from, to, label}}) do
    mod.step(st, key, atom(from), atom(to), atom(label))
  end

  defp fsm_key(mod, st, key, %{raw: {:choose, role, label}}) do
    mod.choose(st, key, atom(role), atom(label))
  end

  defp family_file(path, script_fun) do
    {book, outline} = outline!(path)

    guards =
      Enum.map_join(outline.families, "\n", fn fam ->
        decl = Enum.find(book, &(&1.kind == :family and &1.name == fam.name and &1.key != nil))
        family_guard(fam, decl, script_fun.(fam))
      end)

    with_guards(render!(path), guards)
  end

  defp generic_script(fam) do
    kind = hd(fam.kinds).name

    ops = [
      {:arrive, "k", kind, 0},
      {:arrive, "k", kind, 0},
      {:waiting, 0},
      {:resolve, 0},
      {:withdraw, 0},
      {:revert, 0},
      {:skip, "k", 1},
      {:below, 0},
      {:drop, "z"},
      {:close},
      {:arrive, "k", "nope", 0},
      {:arrive, "k", kind, -1}
    ]

    ops =
      if fam.once == [] do
        ops
      else
        ops ++ [{:resolve_once, 0}, {:waiting, 0}, {:wait_once, 0}]
      end

    if fam.held_once, do: ops, else: Enum.reject(ops, &match?({:wait_once, _}, &1))
  end

  defp family_guard(fam, decl, ops) do
    rules = Muro.Family.run_rules(decl)

    once =
      for %{hold: {:once, %{until: until}}, ctor: name} <- decl.rules do
        %{name: atom(name), until: until && atom(until)}
      end

    st = if once == [], do: Step.empty(), else: Step.boot(once)
    expr = "#{fam.ns}.#{fam.fns["new"]}"

    {frames, _st, _expr, _n} =
      Enum.reduce(ops, {[], st, expr, 0}, &family_frame(fam, rules, &1, &2))

    nest_guard(frames)
  end

  defp fam_call(fam, {:arrive, key, kind, index}, expr) do
    "#{q(fam, "arrive")} #{expr} #{str(key)} #{kind_term(fam, kind)} #{int(index)}"
  end

  defp fam_call(fam, {tag, id}, expr) when tag in [:resolve, :resolve_once] do
    "#{q(fam, "resolved")} #{expr} #{int(id)}"
  end

  defp fam_call(fam, {:withdraw, id}, expr), do: "#{q(fam, "withdraw")} #{expr} #{int(id)}"
  defp fam_call(fam, {:waiting, id}, expr), do: "#{q(fam, "waiting_on")} #{expr} #{int(id)}"

  defp fam_call(fam, {:wait_once, id}, expr) do
    "#{q(fam, "waiting_once")} #{expr} #{int(id)}"
  end

  defp fam_call(fam, {:skip, key, index}, expr) do
    "#{q(fam, "skip")} #{expr} #{str(key)} #{int(index)}"
  end

  defp fam_call(fam, {:drop, key}, expr), do: "#{q(fam, "drop_key")} #{expr} #{str(key)}"
  defp fam_call(fam, {:below, index}, expr), do: "#{q(fam, "skip_below")} #{expr} #{int(index)}"
  defp fam_call(fam, {:revert, id}, expr), do: "#{q(fam, "revert")} #{expr} #{int(id)}"
  defp fam_call(fam, {:close}, expr), do: "#{q(fam, "close_keys")} #{expr}"

  defp q(fam, base), do: "#{fam.ns}.#{Map.fetch!(fam.fns, base)}"

  defp kind_term(fam, kind) do
    case Enum.find(fam.kinds, &(&1.name == kind)) do
      nil -> "99"
      %{def: d} -> "#{fam.ns}.#{d}"
    end
  end

  defp family_frame(fam, rules, op, {frames, st, expr, n}) do
    {st2, outcome} = on_step(op, st, rules)

    case fam_view(fam, op, outcome, n) do
      {:bind, pat, expr2, n2} ->
        {frames ++ [%{call: fam_call(fam, op, expr), pat: pat}], st2, expr2, n2}

      {:keep, pat} ->
        {frames ++ [%{call: fam_call(fam, op, expr), pat: pat}], st2, expr, n}
    end
  end

  defp fam_view(_fam, _op, {:error, reason}, _n), do: {:keep, ".error (#{err(reason)})"}

  defp fam_view(_fam, {:arrive, _, _, _}, {:arrive, phase, id}, n) do
    {:bind, ".ok (st#{n}, #{phase_dot(phase)}, #{int(id)})", "st#{n}", n + 1}
  end

  defp fam_view(_fam, {tag, _}, {:rel, _}, n) when tag in [:resolve, :resolve_once, :withdraw] do
    {:bind, ".ok (st#{n}, _)", "st#{n}", n + 1}
  end

  defp fam_view(_fam, {:close}, {:rel, _}, n), do: {:bind, ".ok (st#{n}, _)", "st#{n}", n + 1}

  defp fam_view(fam, {:drop, _}, {:rel, _}, n) do
    if fam.drop_rel do
      {:bind, ".ok (st#{n}, _)", "st#{n}", n + 1}
    else
      {:bind, ".ok st#{n}", "st#{n}", n + 1}
    end
  end

  defp fam_view(fam, {:drop, _}, :ok, n) do
    if fam.drop_rel do
      {:bind, ".ok (st#{n}, _)", "st#{n}", n + 1}
    else
      {:bind, ".ok st#{n}", "st#{n}", n + 1}
    end
  end

  defp fam_view(_fam, {:waiting, _}, {:wait, kinds, ids}, _n) do
    {:keep, ".ok (#{str_list(kinds)}, #{int_list(ids)})"}
  end

  defp fam_view(_fam, {:wait_once, _}, {:wait_once, closed, keys}, _n) do
    {:keep, ".ok (#{bool(closed)}, #{str_list(keys)})"}
  end

  defp fam_view(_fam, _op, :ok, n), do: {:bind, ".ok st#{n}", "st#{n}", n + 1}

  defp on_step({:arrive, key, kind, index}, st, rules) do
    case Step.arrive(st, key, atom(kind), index, rules) do
      {:ok, phase, id, st} -> {st, {:arrive, phase, id}}
      {:error, reason} -> {st, {:error, reason}}
    end
  end

  defp on_step({tag, id}, st, rules) when tag in [:resolve, :resolve_once] do
    rel(st, Step.resolve(st, id, rules))
  end

  defp on_step({:withdraw, id}, st, rules), do: rel(st, Step.withdraw(st, id, rules))

  defp on_step({:waiting, id}, st, rules) do
    case Step.waiting_on(st, id, rules) do
      {:ok, %{kinds: kinds, ids: ids}} ->
        {st, {:wait, Enum.map(kinds, &to_string/1), ids}}

      {:ok, %{closed: _closed, keys: _keys}} ->
        label =
          case st.once[id] do
            %{until: nil} -> ""
            %{until: kind} -> to_string(kind)
          end

        {st, {:wait, [label], []}}

      {:error, reason} ->
        {st, {:error, reason}}
    end
  end

  defp on_step({:wait_once, id}, st, rules) do
    case Step.waiting_on(st, id, rules) do
      {:ok, %{closed: closed, keys: keys}} -> {st, {:wait_once, closed, keys}}
      {:error, reason} -> {st, {:error, reason}}
    end
  end

  defp on_step({:skip, key, index}, st, _rules), do: ok(st, Step.skip(st, key, index))
  defp on_step({:drop, key}, st, _rules), do: drop_out(st, Step.drop_key(st, key))
  defp on_step({:below, index}, st, _rules), do: ok(st, Step.skip_below(st, index))
  defp on_step({:revert, id}, st, rules), do: ok(st, Step.revert(st, id, rules))
  defp on_step({:close}, st, rules), do: rel(st, Step.close_keys(st, rules))

  defp rel(_st, {:ok, st2}), do: {st2, {:rel, []}}
  defp rel(_st, {:ok, rel, st2}), do: {st2, {:rel, rel}}
  defp rel(st, {:error, reason}), do: {st, {:error, reason}}

  defp ok(_st, {:ok, st2}), do: {st2, :ok}
  defp ok(st, {:error, reason}), do: {st, {:error, reason}}

  defp drop_out(_st, {:ok, st2}), do: {st2, :ok}
  defp drop_out(_st, {:ok, rel, st2}), do: {st2, {:rel, rel}}
  defp drop_out(st, {:error, reason}), do: {st, {:error, reason}}

  defp err({:duplicate, key, index}), do: ".duplicate #{str(key)} #{int(index)}"
  defp err({:departed, key, index}), do: ".departed #{str(key)} #{int(index)}"
  defp err({:unknown, id}), do: ".unknown #{int(id)}"
  defp err({:held, id}), do: ".held #{int(id)}"
  defp err({:opened, id}), do: ".opened #{int(id)}"
  defp err({:resolved, id}), do: ".resolved #{int(id)}"
  defp err({:withdrawn, id}), do: ".withdrawn #{int(id)}"
  defp err({:held_by, ids}), do: ".heldBy #{int_list(ids)}"
  defp err({:live, key}), do: ".live #{str(key)}"
  defp err({:kind, _}), do: ".kind _"
  defp err({:index, index}), do: ".index #{int(index)}"
  defp err({:state, _}), do: ".badState"
  defp err({:unmarked, :revert}), do: ".unmarked .revert"
  defp err({:unmarked, :once}), do: ".unmarked .once"
  defp err({:closed, key}), do: ".closed #{str(key)}"
  defp err({:one_way, id}), do: ".oneWay #{int(id)}"

  defp phase_dot(:open), do: ".opened"
  defp phase_dot(:held), do: ".held"
  defp phase_dot(:resolved), do: ".resolved"

  defp once_books do
    Map.new(Muro.GoOnceBooks.books())
  end

  defp once_scripts do
    alias Muro.GoOnceBooks, as: Books

    [
      {"unheld.muro", Books.unheld_script()},
      {"unheld_one_way.muro", Books.one_way_script()},
      {"unheld_plain.muro", Books.unheld_script()},
      {"held.muro", Books.held_script()},
      {"held_revert.muro", Books.held_script()},
      {"held.muro", Books.drop_opens_script()},
      {"mixed.muro", Books.mixed_script()},
      {"mixed_one_way.muro", Books.mixed_script()}
    ]
  end

  defp fsm!(path) do
    parent = Module.concat(["LeanFsm#{System.unique_integer([:positive])}"])
    {:ok, src} = Muro.emit_file(path, parent)
    Code.compile_string(src)
    {parent, src}
  end

  defp child(parent, name) do
    aliases = Muro.Emit.elixir_modules([name])
    Module.concat(parent, Map.fetch!(aliases, name))
  end

  defp nest_guard(frames) do
    body =
      Enum.reduce(Enum.reverse(frames), "true", fn %{call: call, pat: pat}, acc ->
        """
        match #{call} with
        | #{pat} =>
        #{indent(acc)}
        | _ => false\
        """
      end)

    "#guard (#{body})"
  end

  defp indent(text) do
    text
    |> String.split("\n", trim: false)
    |> Enum.map_join("\n", &("  " <> &1))
  end

  defp atom(name) when is_atom(name), do: name
  defp atom(name) when is_binary(name), do: String.to_atom(name)

  defp str(text), do: inspect(to_string(text))
  defp int(n) when is_integer(n) and n < 0, do: "(#{n})"
  defp int(n) when is_integer(n), do: Integer.to_string(n)
  defp bool(true), do: "true"
  defp bool(false), do: "false"
  defp str_list(items), do: "[" <> Enum.map_join(items, ", ", &str/1) <> "]"
  defp int_list(items), do: "[" <> Enum.map_join(items, ", ", &int/1) <> "]"
end
