defmodule Muro.TemporalTest do
  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  alias Muro.{Ast, Check, Explore, Parser}

  @echo """
  session echo := rec X. send Nat (recv Nat X)
  session echo-back := rec Y. recv Nat (send Nat Y)
  conform echo-a : echo := rec X. put 0 (get (m : Nat) X)
  conform echo-b : echo-back := rec Y. get (n : Nat) (put n Y)
  meet echo-wire : echo-a with echo-b buffer 1
  temporal echo-returns-zero : echo-wire :=
    always (echo-b at first put implies echo-b has n = 0)
  temporal echo-answers : echo-wire := eventually (echo-a has m = 0)
  temporal echo-answered : echo-wire :=
    (inbox echo-b head 0) leads_to (inbox echo-a head 0)
  """

  @spin """
  data Frame : Type where
    bytes : Frame
    trailers : Frame
    headers : Frame

  session spin := rec X. send Frame X
  session hear :=
    rec Y. recv (f : Frame) (case f
      | bytes => Y
      | trailers => end
      | headers => end)
  conform spin-client : spin := rec X. put bytes X
  conform hear-server : hear := rec Y. get (f : Frame) (match f Y done done)
  meet spin-wire : spin-client with hear-server buffer 1
  temporal drained : spin-wire := always (inbox hear-server is empty)
  temporal ends : spin-wire := eventually (hear-server done)
  """

  test "echo declarations hold in 8 reachable states" do
    assert check(@echo) == :ok

    assert Check.temporal_lines() == [
             "temporal echo-returns-zero: holds in 8 reachable states, 8 transitions",
             "temporal echo-answers: holds in 8 reachable states, 8 transitions",
             "temporal echo-answered: holds in 8 reachable states, 8 transitions"
           ]
  end

  test "the leads_to sugar is the same verdict" do
    src = """
    session echo := rec X. send Nat (recv Nat X)
    session echo-back := rec Y. recv Nat (send Nat Y)
    conform echo-a : echo := rec X. put 0 (get (m : Nat) X)
    conform echo-b : echo-back := rec Y. get (n : Nat) (put n Y)
    meet echo-wire : echo-a with echo-b buffer 1
    temporal echo-answered : echo-wire :=
      always ((inbox echo-b head 0) implies eventually (inbox echo-a head 0))
    """

    assert check(src) == :ok

    assert Check.temporal_lines() == [
             "temporal echo-answered: holds in 8 reachable states, 8 transitions"
           ]
  end

  test "spin refusals name the trace" do
    assert {:error, msg} = check(@spin)

    assert msg =~
             "drained: always (inbox hear-server is empty) fails in spin-wire (spin-client : spin, hear-server : hear) after spin-client put bytes: spin-client: put bytes; hear-server: get (f : Frame); l2r: [bytes]; r2l: []"

    assert msg =~
             "ends: eventually (hear-server done) fails in spin-wire (spin-client : spin, hear-server : hear) after spin-client put bytes, hear-server arm bytes; then forever: spin-client put bytes, hear-server arm bytes"
  end

  test "spin reaches 4 states" do
    src = """
    data Frame : Type where
      bytes : Frame
      trailers : Frame
      headers : Frame
    session spin := rec X. send Frame X
    session hear :=
      rec Y. recv (f : Frame) (case f
        | bytes => Y
        | trailers => end
        | headers => end)
    conform spin-client : spin := rec X. put bytes X
    conform hear-server : hear := rec Y. get (f : Frame) (match f Y done done)
    meet spin-wire : spin-client with hear-server buffer 1
    temporal counted : spin-wire := always true
    """

    assert check(src) == :ok

    assert Check.temporal_lines() == [
             "temporal counted: holds in 4 reachable states, 4 transitions"
           ]
  end

  test "inflight constructor case holds" do
    src =
      File.read!("examples/async-meetings.muro") <>
        """
        temporal ctl-seen : inflight :=
          always (client done implies client has c is rst)
        """

    assert check(src) == :ok

    assert Check.temporal_lines() == [
             "temporal ctl-seen: holds in 9 reachable states, 11 transitions"
           ]
  end

  test "fuel does not change a temporal verdict" do
    assert check(@echo, fuel: 1) == :ok
    low = Check.temporal_lines()
    assert check(@echo, fuel: 50) == :ok
    assert Check.temporal_lines() == low
  end

  test "a book with no temporal declaration leaves the success lines empty" do
    assert check("def z : run Nat := 0\n") == :ok
    assert Check.temporal_lines() == []
  end

  test "contextual keywords stay names outside an entry" do
    assert check("""
           def always : run Nat := 0
           def eventually : run Nat := 0
           data Box : Type where
             temporal : Box
             leads_to : Box
             inbox : Box
           """) == :ok
  end

  test "a rendezvous meeting is out of scope" do
    events =
      explorations(fn ->
        assert {:error, msg} =
                 check("""
                 session ping := recv Nat (send Nat end)
                 session back := dual ping
                 conform pong : ping := get (k : Nat) (put 1 done)
                 conform peer : back := put 1 (get (m : Nat) done)
                 meet wire : pong with peer
                 temporal late : wire := always true
                 """)

        assert msg =~ "late: temporal needs a buffered meeting"
      end)

    assert events == [meeting: "wire"]
  end

  test "a meeting that does not check is skipped" do
    events =
      explorations(fn ->
        assert {:error, msg} =
                 check("""
                 session ping := send Nat end
                 conform a : ping := put 0 done
                 conform b : ping := put 0 done
                 meet bad : a with b
                 temporal t1 : bad := always true
                 temporal t2 : bad := eventually true
                 """)

        assert msg =~ "t1: skipped because bad does not check"
        assert msg =~ "t2: skipped because bad does not check"
        refute msg =~ "temporal needs a buffered meeting"
      end)

    assert events == [meeting: "bad"]
  end

  test "each meeting and its configuration graph are explored once" do
    events =
      explorations(fn ->
        assert check(@echo) == :ok
        assert length(Check.temporal_lines()) == 3
      end)

    assert events == [meeting: "echo-wire", graph: "echo-wire"]

    refused =
      explorations(fn ->
        assert {:error, msg} = check(@spin)
        assert msg =~ "drained:"
        assert msg =~ "ends:"
      end)

    assert refused == [meeting: "spin-wire", graph: "spin-wire"]

    bare =
      explorations(fn ->
        src = @echo |> String.split(~r/\ntemporal /) |> hd()
        assert check(src) == :ok
        assert Check.temporal_lines() == []
      end)

    assert bare == [meeting: "echo-wire"]

    both =
      explorations(fn ->
        assert {:error, _} = check(@echo <> "\n" <> @spin)
      end)

    assert both |> Enum.filter(&match?({:meeting, _}, &1)) |> Enum.sort() == [
             meeting: "echo-wire",
             meeting: "spin-wire"
           ]

    assert both |> Enum.filter(&match?({:graph, _}, &1)) |> Enum.sort() == [
             graph: "echo-wire",
             graph: "spin-wire"
           ]
  end

  test "the explorer draws the source graph recorded on the meeting check" do
    assert {:ok, parsed} = Parser.parse(@echo)
    assert {:ok, db} = Ast.book_to_db(parsed)

    events =
      explorations(fn ->
        assert Check.check_sig(parsed) == :ok
        assert length(Check.temporal_lines()) == 3
      end)

    assert events == [meeting: "echo-wire", graph: "echo-wire"]

    graphs = Check.take_meeting_graphs()
    assert {session, recorded} = Map.fetch!(graphs, "echo-wire")
    assert is_binary(session)
    assert recorded.states != []

    sentinel = %{id: -1, left: "sentinel", right: "sentinel", loc: %{left: nil, right: nil}}
    forged = %{recorded | states: [sentinel | recorded.states]}
    stamped = Check.stamp_meeting_graphs(db, %{"echo-wire" => {session, forged}})
    node = Enum.find(Explore.graph(stamped).nodes, &(&1.name == session))
    assert Enum.any?(node.children, &(&1.left == "sentinel"))
  end

  test "a vector payload is outside the fragment" do
    assert {:error, msg} =
             check("""
             session out (k : Nat) := send (Vec Nat k) (recv (Vec Nat k) end)
             session out1 := out 1
             conform vec-a : out1 := put (rep 1 0) (get (v : Vec Nat 1) done)
             conform vec-b : out1 := put (rep 1 0) (get (v : Vec Nat 1) done)
             meet vec-wire : vec-a with vec-b buffer 1
             temporal t : vec-wire := always true
             """)

    assert msg =~ "t: payload outside the temporal fragment"
  end

  test "an echo of a repeated binder is refused" do
    assert {:error, msg} =
             check("""
             session dup := rec X. recv Nat (recv Nat (send Nat X))
             session back := rec Y. send Nat (send Nat (recv Nat Y))
             conform dup-a : dup := rec X. get (n : Nat) (get (n : Nat) (put n X))
             conform dup-b : back := rec Y. put 0 (put 1 (get (m : Nat) Y))
             meet dup-wire : dup-a with dup-b buffer 1
             temporal t : dup-wire := always true
             """)

    assert msg =~ "t: echo of a repeated binder"
  end

  test "a mu of a repeated binder is refused" do
    assert {:error, msg} =
             check("""
             session nest := rec X. send Nat (rec X. send Nat X)
             session nest-back := rec Y. recv Nat (rec Z. recv Nat Y)
             conform nest-a : nest := rec X. put 0 (rec X. put 1 X)
             conform nest-b : nest-back := rec Y. get (n : Nat) (rec Z. get (m : Nat) Y)
             meet nest-wire : nest-a with nest-b buffer 1
             temporal t : nest-wire := always true
             """)

    assert msg =~ "t: mu of a repeated binder"
  end

  test "refusals name the offending formula" do
    nested = """
    session echo := rec X. send Nat (recv Nat X)
    session echo-back := rec Y. recv Nat (send Nat Y)
    conform echo-a : echo := rec X. put 0 (get (m : Nat) X)
    conform echo-b : echo-back := rec Y. get (n : Nat) (put n Y)
    meet echo-wire : echo-a with echo-b buffer 1
    temporal t : echo-wire := always (always true)
    """

    assert {:ok, _} = Parser.parse(nested)
    assert {:error, msg} = check(nested)
    assert msg =~ "t:"
    assert msg =~ "nested temporal operator"

    assert {:error, msg} = Parser.parse("temporal t : wire := always (eventually true)\n")
    assert msg =~ "nested temporal operator"

    implies_always = """
    session echo := rec X. send Nat (recv Nat X)
    session echo-back := rec Y. recv Nat (send Nat Y)
    conform echo-a : echo := rec X. put 0 (get (m : Nat) X)
    conform echo-b : echo-back := rec Y. get (n : Nat) (put n Y)
    meet echo-wire : echo-a with echo-b buffer 1
    temporal t : echo-wire := always (true implies always true)
    """

    assert {:ok, _} = Parser.parse(implies_always)
    assert {:error, msg} = check(implies_always)
    assert msg =~ "t:"
    assert msg =~ "nested temporal operator"

    assert {:error, msg} = Parser.parse("temporal t : wire := under fair always true\n")
    assert msg =~ "expected done, stopped, dead, at, or has"

    src = """
    session echo := rec X. send Nat (recv Nat X)
    session echo-back := rec Y. recv Nat (send Nat Y)
    conform echo-a : echo := rec X. put 0 (get (m : Nat) X)
    conform echo-b : echo-back := rec Y. get (n : Nat) (put n Y)
    meet echo-wire : echo-a with echo-b buffer 1
    def steps : run Nat := 0
    temporal open : echo-wire := forall (n : Nat). always true
    temporal role : echo-wire := always (steps done)
    temporal missing : echo-wire := always (echo-a has z = 0)
    temporal step : echo-wire := always (echo-a at 9th put)
    """

    assert {:error, msg} = check(src)
    assert msg =~ "forall over Nat ranges over an open type"
    assert msg =~ "temporal formulas do not mention run definitions"
    assert msg =~ "unknown binder z in echo-a"
    assert msg =~ "unknown step"
  end

  test "refusals name the role, the binder, the literal, and the meeting" do
    assert {:error, msg} =
             check("""
             session echo := rec X. send Nat (recv Nat X)
             session echo-back := rec Y. recv Nat (send Nat Y)
             conform echo-a : echo := rec X. put 0 (get (m : Nat) X)
             conform echo-b : echo-back := rec Y. get (n : Nat) (put n Y)
             meet echo-wire : echo-a with echo-b buffer 1
             data Box : Type where
               wrap : Nat -> Box
             data Note : Type where
               none : Note
             temporal gone : missing := always true
             temporal who : echo-wire := always (nobody done)
             temporal bit : echo-wire := always (echo-a has m = b0)
             temporal ctor : echo-wire := always (echo-a has m is nope)
             temporal openbox : echo-wire := forall (x : Box). always true
             temporal pairs : echo-wire := forall (x : Nat * Nat). always true
             temporal rows : echo-wire := forall (x : { n : Nat }). always true
             temporal vecs : echo-wire := forall (x : Vec Nat 1). always true
             temporal bits : echo-wire := forall (b : Bit). always (inbox echo-a head nope)
             temporal tagged : echo-wire := forall (c : Note). always true
             """)

    assert msg =~ ~r/\d+:\d+: gone: unknown meeting missing/
    assert msg =~ ~r/\d+:\d+: who: unknown role nobody/
    assert msg =~ ~r/\d+:\d+: bit: ill-typed literal/
    assert msg =~ ~r/\d+:\d+: ctor: ill-typed literal/
    assert msg =~ ~r/\d+:\d+: openbox: forall over Box ranges over an open type/
    assert msg =~ ~r/\d+:\d+: pairs: forall over a pair ranges over an open type/
    assert msg =~ ~r/\d+:\d+: rows: forall over a record ranges over an open type/
    assert msg =~ ~r/\d+:\d+: vecs: forall over Vec ranges over an open type/
    assert msg =~ ~r/\d+:\d+: bits: unknown constructor nope/
    refute msg =~ "tagged:"
  end

  test "a repeated binder is ambiguous and a foreign constructor is ill-typed" do
    src =
      File.read!("examples/async-meetings.muro") <>
        """
        temporal amb : inflight := always (server has g)
        temporal foreign : inflight := always (client has c is bytes)
        temporal missing-ctor : inflight := always (client has c is nope)
        """

    assert {:error, msg} = check(src)
    assert msg =~ ~r/\d+:\d+: amb: ambiguous binder g in server/
    assert msg =~ ~r/\d+:\d+: foreign: ill-typed literal/
    assert msg =~ ~r/\d+:\d+: missing-ctor: unknown constructor nope/
  end

  test "a closed quantifier is one check per constructor" do
    src = """
    data Note : Type where
      none : Note
      some : Note
    session echo := rec X. send Nat (recv Nat X)
    session echo-back := rec Y. recv Nat (send Nat Y)
    conform echo-a : echo := rec X. put 0 (get (m : Nat) X)
    conform echo-b : echo-back := rec Y. get (n : Nat) (put n Y)
    meet echo-wire : echo-a with echo-b buffer 1
    temporal tagged : echo-wire := forall (c : Note). always true
    """

    assert check(src) == :ok

    assert Check.temporal_lines() == [
             "temporal tagged: holds in 8 reachable states, 8 transitions"
           ]
  end

  test "emit is unchanged when a temporal declaration is appended" do
    books =
      "examples/**/*.muro"
      |> Path.wildcard()
      |> Enum.filter(fn path -> File.read!(path) =~ ~r/\bbuffer\s+\d+/ end)
      |> Enum.sort()

    assert "examples/async-meetings.muro" in books
    assert "examples/field-choice.muro" in books
    assert "examples/pair-bindings.muro" in books

    for path <- books do
      src = File.read!(path)
      [_, name] = Regex.run(~r/^meet\s+(\S+)\s*:.*\bbuffer\s+\d+/m, src)

      dir =
        System.tmp_dir!()
        |> Path.join("muro-temporal-emit-#{System.unique_integer([:positive])}")

      File.mkdir_p!(dir)
      dest = Path.join(dir, Path.basename(path))
      extra = "\ntemporal hold : #{name} := always true\n"
      File.write!(dest, src)

      case Muro.check_file(dest) do
        :ok ->
          File.write!(dest, src <> extra)

          case Muro.check_file(dest) do
            :ok ->
              File.write!(dest, src)
              before = emit_image(dest)
              File.write!(dest, src <> extra)
              assert image_key(before) == image_key(emit_image(dest))

            {:error, msg} ->
              assert msg =~ "payload outside the temporal fragment"
              assert {:error, emitted} = Muro.emit_file(dest, :Hold)
              assert emitted =~ "payload outside the temporal fragment"
          end

        {:error, msg} ->
          assert msg =~ "does not handle failure of" or msg =~ "task died", path
      end
    end
  end

  test "a book with no temporal declaration prints the two success lines" do
    dir = System.tmp_dir!() |> Path.join("muro-temporal-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    path = Path.join(dir, "plain.muro")
    File.write!(path, "def z : run Nat := 0\n")
    version = Mix.Tasks.Muro.version()
    out = check_out(path)

    assert out ==
             """
             Muro v#{version}
             All terms check. Evidence never becomes a run.
             """
  end

  test "mix muro.check prints a temporal line before the success sentence" do
    dir = System.tmp_dir!() |> Path.join("muro-temporal-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    path = Path.join(dir, "echo.muro")
    File.write!(path, @echo)

    version = Mix.Tasks.Muro.version()

    out = check_out(path)

    assert out ==
             """
             Muro v#{version}
             temporal echo-returns-zero: holds in 8 reachable states, 8 transitions
             temporal echo-answers: holds in 8 reachable states, 8 transitions
             temporal echo-answered: holds in 8 reachable states, 8 transitions
             All terms check. Evidence never becomes a run.
             """
  end

  test "a spinning leads_to keeps the prefix and the cycle" do
    src = """
    data Frame : Type where
      bytes : Frame
      trailers : Frame
      headers : Frame
    session spin := rec X. send Frame X
    session hear :=
      rec Y. recv (f : Frame) (case f
        | bytes => Y
        | trailers => end
        | headers => end)
    conform spin-client : spin := rec X. put bytes X
    conform hear-server : hear := rec Y. get (f : Frame) (match f Y done done)
    meet spin-wire : spin-client with hear-server buffer 1
    temporal answered : spin-wire :=
      (inbox hear-server head bytes) leads_to (hear-server done)
    """

    assert {:error, msg} = check(src)

    assert msg =~
             "answered: (inbox hear-server head bytes) leads_to (hear-server done) fails in spin-wire (spin-client : spin, hear-server : hear) after spin-client put bytes, hear-server arm bytes; then forever: spin-client put bytes, hear-server arm bytes"
  end

  test "a finished meeting refuses eventually and leads_to on the finish loop" do
    src =
      File.read!("examples/async-meetings.muro") <>
        """
        temporal never : inflight := eventually false
        temporal stays : inflight := (client done) leads_to (client stopped)
        """

    assert {:error, msg} = check(src)

    finished =
      "after client put headers, server arm headers, client put trailers, server put rst, client get (c : Ctl), server arm trailers; then forever: the meeting has finished"

    assert msg =~
             "never: eventually (false) fails in inflight (client : out-frames, server : tolerate) #{finished}"

    assert msg =~
             "stays: (client done) leads_to (client stopped) fails in inflight (client : out-frames, server : tolerate) #{finished}"

    refute msg =~ "then forever: the meeting has finished; then forever"
  end

  test "an empty stem prints the cycle once" do
    src = """
    session ping := rec X. choose X end
    session pong := dual ping
    conform a : ping := rec X. pick0 X
    conform b : pong := rec Y. cover Y done
    meet wire : a with b buffer 1
    """

    assert check(src <> "temporal quiet : wire := always true\n") == :ok

    assert Check.temporal_lines() == [
             "temporal quiet: holds in 2 reachable states, 2 transitions"
           ]

    assert {:error, msg} =
             check("""
             #{src}
             temporal loops : wire := eventually (b done)
             temporal waits : wire := (inbox b head pick0) leads_to (b done)
             """)

    assert msg =~
             "loops: eventually (b done) fails in wire (a : ping, b : pong); then forever: a pick0, b cover"

    assert msg =~
             "waits: (inbox b head pick0) leads_to (b done) fails in wire (a : ping, b : pong) after a pick0; then forever: b cover, a pick0"

    refute msg =~ "after a pick0, b cover; then forever: a pick0, b cover"
    refute msg =~ "quiet:"
  end

  test "a deadlock is the meeting refusal and the temporal declaration is skipped" do
    events =
      explorations(fn ->
        assert {:error, msg} =
                 check("""
                 data Frame : Type where
                   bytes : Frame
                   trailers : Frame
                   headers : Frame
                 session once := send Frame (send Frame end)
                 session forever :=
                   rec Y. recv (f : Frame) (case f
                     | bytes => Y
                     | trailers => Y
                     | headers => Y)
                 conform client : once := put bytes (put trailers done)
                 conform server : forever := rec Y. get (f : Frame) (match f Y Y Y)
                 meet stuck : client with server buffer 1
                 temporal late : stuck := always true
                 temporal later : stuck := eventually (client done)
                 """)

        assert msg =~
                 "deadlock after client put bytes, server arm bytes, client put trailers, server arm trailers: client: done; server: get (f : Frame); l2r: []; r2l: []"

        assert msg =~ "late: skipped because stuck does not check"
        assert msg =~ "later: skipped because stuck does not check"
        refute msg =~ "fails in"
        refute msg =~ "then forever"
      end)

    assert events == [meeting: "stuck"]
  end

  test "implies always is the same proposition as the parenthesised form" do
    bare = "temporal t : wire := always (true implies always true)\n"
    paren = "temporal t : wire := always (true implies (always true))\n"
    assert formula_of(bare) == {:always, {:imp, true, {:always, true}}}
    assert formula_of(bare) == formula_of(paren)

    assert formula_of("temporal t : wire := always (true and always true)\n") ==
             formula_of("temporal t : wire := always (true and (always true))\n")

    assert formula_of("temporal t : wire := always (true or always false)\n") ==
             formula_of("temporal t : wire := always (true or (always false))\n")

    assert formula_of("temporal t : wire := always (true implies eventually false)\n") ==
             {:leads_to, true, false}

    for src <- [
          "temporal t : wire := always (true implies leads_to true)\n",
          "temporal t : wire := always (true implies forall (n : Nat). always true)\n",
          "temporal t : wire := true implies eventually true\n",
          "temporal t : wire := always (true and (true implies eventually true))\n",
          "temporal t : wire := always (eventually true)\n"
        ] do
      assert {:error, msg} = Parser.parse(src)
      assert msg =~ "nested temporal operator"
    end

    bare_fam = stay_book("always (some_resolved k worker)")
    paren_fam = stay_book("(always (some_resolved k worker))")
    assert formula_of(bare_fam) == formula_of(paren_fam)

    assert check(bare_fam) == :ok
    lines = Check.temporal_lines()
    assert check(paren_fam) == :ok
    assert Check.temporal_lines() == lines
    assert ["family rollout: wire per key of Step may revert", line] = lines
    assert line =~ ~r/^temporal worker-stays: holds in \d+ reachable states, \d+ transitions$/
  end

  test "always binds like not" do
    tight_and = "temporal t : wire := always (always true and false)\n"
    wide_and = "temporal t : wire := always (always (true and false))\n"
    paren_and = "temporal t : wire := always ((always true) and false)\n"
    assert formula_of(tight_and) == {:always, {:and, {:always, true}, false}}
    assert formula_of(tight_and) == formula_of(paren_and)
    assert formula_of(wide_and) == {:always, {:always, {:and, true, false}}}
    refute formula_of(tight_and) == formula_of(wide_and)

    tight_imp = "temporal t : wire := always (always true implies false)\n"
    wide_imp = "temporal t : wire := always (always (true implies false))\n"
    paren_imp = "temporal t : wire := always ((always true) implies false)\n"
    assert formula_of(tight_imp) == {:always, {:imp, {:always, true}, false}}
    assert formula_of(tight_imp) == formula_of(paren_imp)
    assert formula_of(wide_imp) == {:always, {:always, {:imp, true, false}}}
    refute formula_of(tight_imp) == formula_of(wide_imp)

    assert formula_of("temporal t : wire := always (always not true)\n") ==
             {:always, {:always, {:not, true}}}
  end

  defp stay_book(consequent) do
    """
    data Step : Type where
      front : Step
      worker : Step
    session ping := send Nat end
    session pong := recv Nat end
    conform a : ping := put 0 done
    conform b : pong := get (n : Nat) done
    meet wire : a with b buffer 1
    family rollout : wire per key of Step may revert
      front never held
      worker held until front resolved, never reverted
    temporal worker-stays : rollout :=
      forall (k : key). always ((some_resolved k worker) implies #{consequent})
    """
  end

  defp formula_of(src) do
    assert {:ok, book} = Parser.parse(src)
    book |> Enum.find(&(&1.kind == :temporal)) |> Map.fetch!(:formula)
  end

  defp check(src, opts \\ []) do
    assert {:ok, book} = Parser.parse(src)
    Check.check_sig(book, opts)
  end

  defp explorations(fun) do
    Muro.Explore.listen(self())

    try do
      fun.()
      collect_explores([])
    after
      Muro.Explore.silence()
    end
  end

  defp collect_explores(acc) do
    receive do
      {:muro_explore, kind, meeting} -> collect_explores([{kind, meeting} | acc])
    after
      0 -> Enum.reverse(acc)
    end
  end

  @mayfail "c:mayfail\nmay fail is checked and not emitted"

  # A book that marks a party keeps the refusal when a declaration is
  # appended. Every other buffered example keeps the emitted image.
  defp emit_image(path) do
    case Muro.emit_file(path, :Book) do
      {:error, @mayfail} = err ->
        assert Muro.emit_exunit(path, :BookTest) == err
        assert {:ok, _fsm} = Muro.emit_fsm(path, :BookFsm)
        assert Muro.emit_c(path) == err
        assert Muro.emit_rust(path) == err
        assert Muro.emit_zig(path) == err
        assert Muro.emit_asm(path) == err
        err

      {:ok, _} ->
        emit_all(path)
    end
  end

  defp image_key({:error, _} = err), do: err
  defp image_key(emitted), do: comparable(emitted)

  defp emit_all(path) do
    assert {:ok, elixir} = Muro.emit_file(path, :Book)
    assert {:ok, %{source: suite}} = Muro.emit_exunit(path, :BookTest)
    assert {:ok, fsm} = Muro.emit_fsm(path, :BookFsm)
    assert {:ok, c_paths} = Muro.emit_c(path)
    assert {:ok, rust_paths} = Muro.emit_rust(path)
    assert {:ok, zig_paths} = Muro.emit_zig(path)
    assert {:ok, asm_paths} = Muro.emit_asm(path)

    %{
      elixir: elixir,
      exunit: suite,
      fsm: fsm,
      c: bodies(c_paths),
      rust: bodies(rust_paths),
      zig: bodies(zig_paths),
      asm: bodies(asm_paths)
    }
  end

  defp bodies(paths) do
    Map.new(paths, fn path -> {Path.basename(path), File.read!(path)} end)
  end

  # The ExUnit header records the book hash. The module body does not.
  defp comparable(%{exunit: source} = emitted) do
    %{emitted | exunit: String.replace(source, ~r/@muro_book ".*"/, ~s(@muro_book "HASH"))}
  end

  # Mix.Shell.IO.info prints "==> muro" the first time the shell is used
  # after another project has taken it. Which test runs first decides
  # whether this capture sees the line, so it is dropped here.
  defp check_out(path) do
    fn -> assert Mix.Tasks.Muro.Check.run([path]) == :ok end
    |> capture_io()
    |> Muro.Test.MixOutput.drop_project_headers()
  end
end
