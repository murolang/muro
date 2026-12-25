defmodule Muro.CheckJsonTest do
  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  @dir "test/fixtures/check-json"

  test "byte positions keep an exclusive end on the following line" do
    src = "ab\n"
    assert Muro.Print.offset_to_loc(src, 3) == {1, 3}
    assert Muro.Print.byte_to_pos(src, 3) == {2, 1}
    assert Muro.Print.byte_to_pos(src, 2) == {1, 3}
    assert Muro.Print.pos_to_byte(src, 2, 1) == 3
    assert Muro.Check.Report.schema() == "muro.check/v1"
  end

  test "proved.muro is one proved definition and the plain report is unchanged" do
    path = fixture("proved.muro")
    version = version()

    assert Muro.CLI.Check.run([path]) ==
             {:ok,
              "Muro v#{version}\nAll terms check. Design rule: evidence never becomes a run.\n",
              ""}

    {0, text, doc} = check(["--json", path])
    assert one_line(text)
    file = file!(doc, path)
    assert file["status"] == "proved"
    assert file["diagnostics"] == []
    assert file["docs"] == []
    assert file["version"] == version

    ok = defn!(file, "ok")

    assert ok == %{
             "kind" => "run",
             "messages" => [],
             "name" => "ok",
             "parties" => nil,
             "range" => span(1, 1, 1, 22),
             "reason" => nil,
             "status" => "proved"
           }

    assert slice(path, ok["range"]) == "def ok : run Nat := 0"
  end

  test "failed.muro names the conversion and leaves the message end unset" do
    path = fixture("failed.muro")
    version = version()

    assert Muro.CLI.Check.run([path]) ==
             {:raise, "Muro v#{version}\n", "#{path}:1:1: bad body: cannot convert Unit ≁ Nat"}

    {1, _text, doc} = check(["--json", path])
    file = file!(doc, path)
    assert file["status"] == "failed"
    bad = defn!(file, "bad")
    assert bad["status"] == "failed"
    assert bad["reason"] == nil
    assert bad["range"] == span(1, 1, 1, 24)
    assert slice(path, bad["range"]) == "def bad : run Nat := tt"

    assert bad["messages"] == [
             %{
               "range" => point(1, 1),
               "severity" => "error",
               "text" => "bad body: cannot convert Unit ≁ Nat"
             }
           ]
  end

  test "a hole is unknown and the message range is the question mark" do
    path = fixture("hole.muro")
    version = version()

    assert Muro.CLI.Check.run([path]) ==
             {:raise, "Muro v#{version}\n",
              """
              #{path}:1:1: goal body: 1:40: unsolved hole
              expected: {0 ≡ 0 : Nat}
              context: (empty)\
              """}

    {1, _text, doc} = check(["--json", path])
    file = file!(doc, path)
    assert file["status"] == "unknown"
    goal = defn!(file, "goal")
    assert goal["kind"] == "evidence"
    assert goal["status"] == "unknown"
    assert goal["reason"] == "unsolved hole"
    assert goal["range"] == span(1, 1, 1, 41)
    [message] = goal["messages"]
    assert message["range"] == span(1, 40, 1, 41)
    assert slice(path, message["range"]) == "?"
    assert message["text"] =~ "unsolved hole"
  end

  test "fuel.muro proves at the default fuel and is unknown at fuel 1" do
    path = fixture("fuel.muro")
    version = version()

    assert Muro.CLI.Check.run([path]) ==
             {:ok,
              "Muro v#{version}\nAll terms check. Design rule: evidence never becomes a run.\n",
              ""}

    {0, _text, doc} = check(["--json", path])
    file = file!(doc, path)
    assert file["status"] == "proved"
    assert file["diagnostics"] == []
    assert defn!(file, "id")["status"] == "proved"
    assert defn!(file, "three")["status"] == "proved"

    assert Muro.CLI.Check.run(["--fuel", "1", path]) ==
             {:raise, "Muro v#{version}\n", fuel_plain(path)}

    {1, _text, low} = check(["--json", "--fuel", "1", path])
    low_file = file!(low, path)
    assert low_file["status"] == "unknown"

    id = defn!(low_file, "id")
    three = defn!(low_file, "three")
    assert id["status"] == "unknown"
    assert three["status"] == "unknown"
    assert id["reason"] =~ "out of fuel"
    assert three["reason"] =~ "out of fuel"
    assert id["range"] == span(1, 1, 5, 28)
    assert three["range"] == span(7, 1, 7, 28)
    assert slice(path, three["range"]) == "def three : run Nat := id 3"
    assert hd(id["messages"])["range"] == point(1, 1)

    pred = Enum.find(low_file["diagnostics"], &(&1["text"] =~ "pred type:"))
    assert pred["path"] == "prelude"
    assert pred["severity"] == "error"
    assert pred["range"] == span(5, 1, 9, 19)
    assert Enum.all?(low_file["diagnostics"], &(&1["path"] == "prelude"))

    assert Enum.map(low_file["diagnostics"], &name_of/1) == [
             "pred",
             "inj-suc",
             "plus",
             "plus_suc",
             "sym",
             "cong"
           ]
  end

  test "mismatch.muro carries both process declarations and both role names" do
    path = fixture("mismatch.muro")
    version = version()

    assert Muro.CLI.Check.run([path]) ==
             {:raise, "Muro v#{version}\n",
              """
              #{path}:9:1: wire: diverged after put 0: left: stop; right: done; protocol: end

              #{path}:11:1: untold: alice: branches commit and abort disagree; bob: branches commit and abort disagree\
              """}

    {1, _text, doc} = check(["--json", path])
    file = file!(doc, path)
    assert file["status"] == "failed"
    assert file["diagnostics"] == []

    closed = defn!(file, "closed")
    assert closed["kind"] == "session"
    assert closed["status"] == "proved"
    assert closed["range"] == span(3, 1, 5, 1)
    assert slice(path, closed["range"]) == "session closed := dual open\n\n"

    wire = defn!(file, "wire")
    assert wire["kind"] == "meet"
    assert wire["status"] == "failed"
    assert wire["range"] == span(9, 1, 11, 1)
    [message] = wire["messages"]
    assert message["text"] == "wire: diverged after put 0: left: stop; right: done; protocol: end"
    assert message["range"] == point(9, 1)

    assert wire["parties"] == [
             %{"name" => "left", "range" => span(5, 1, 5, 34), "side" => "left"},
             %{"name" => "right", "range" => span(7, 1, 7, 39), "side" => "right"}
           ]

    assert slice(path, hd(wire["parties"])["range"]) == "conform left : open := put 0 stop"

    untold = defn!(file, "untold")
    assert untold["kind"] == "choreography"
    assert untold["status"] == "failed"
    assert untold["range"] == span(11, 1, 16, 1)
    [branches] = untold["messages"]
    assert branches["range"] == point(11, 1)

    assert branches["text"] ==
             "untold: alice: branches commit and abort disagree; bob: branches commit and abort disagree"

    assert untold["parties"] == [
             %{"name" => "alice", "range" => span(12, 22, 12, 27), "side" => nil},
             %{"name" => "bob", "range" => span(12, 29, 12, 32), "side" => nil}
           ]

    assert slice(path, hd(untold["parties"])["range"]) == "alice"
    assert slice(path, List.last(untold["parties"])["range"]) == "bob"
  end

  test "parse.muro is a file diagnostic and lists no definitions" do
    path = fixture("parse.muro")
    version = version()

    assert Muro.CLI.Check.run([path]) ==
             {:raise, "Muro v#{version}\n", "#{path}:1:21: unexpected end of file, expected term"}

    {1, _text, doc} = check(["--json", path])
    file = file!(doc, path)
    assert file["status"] == "failed"
    assert file["definitions"] == []

    assert file["diagnostics"] == [
             %{
               "path" => nil,
               "range" => point(1, 21),
               "severity" => "error",
               "text" => "unexpected end of file, expected term"
             }
           ]
  end

  test "slow.muro spends the default fuel on the equality and fuel 1 stops earlier" do
    path = fixture("slow.muro")
    version = version()

    assert Muro.CLI.Check.run([path]) ==
             {:raise, "Muro v#{version}\n",
              "#{path}:18:1: slow body: out of fuel (the checker gave up reducing; raise the fuel)"}

    {1, _text, doc} = check(["--json", path])
    file = file!(doc, path)
    assert file["status"] == "unknown"
    assert file["diagnostics"] == []
    assert defn!(file, "T")["status"] == "proved"
    assert defn!(file, "T")["kind"] == "data"
    assert defn!(file, "T")["range"] == span(1, 1, 5, 1)
    assert defn!(file, "nest")["status"] == "proved"
    assert defn!(file, "nest")["range"] == span(5, 1, 10, 52)
    assert defn!(file, "size")["status"] == "proved"
    assert defn!(file, "size")["range"] == span(12, 1, 16, 46)
    slow = defn!(file, "slow")
    assert slow["kind"] == "evidence"
    assert slow["status"] == "unknown"
    assert slow["reason"] =~ "out of fuel"
    assert slow["range"] == span(18, 1, 19, 7)
    assert hd(slow["messages"])["range"] == point(18, 1)

    {1, _text, low} = check(["--json", "--fuel", "1", path])
    low_file = file!(low, path)
    assert low_file["status"] == "unknown"

    for name <- ["T", "nest", "size", "slow"] do
      defn = defn!(low_file, name)
      assert defn["status"] == "unknown"
      assert defn["reason"] =~ "out of fuel"
    end

    assert Enum.all?(low_file["diagnostics"], &(&1["path"] == "prelude"))
  end

  test "a missing file is a file diagnostic with no range" do
    path = fixture("no-such.muro")
    {1, _text, doc} = check(["--json", path])
    file = file!(doc, path)
    assert file["status"] == "failed"
    assert file["definitions"] == []

    assert file["diagnostics"] == [
             %{
               "path" => nil,
               "range" => nil,
               "severity" => "error",
               "text" => "missing file #{path}"
             }
           ]
  end

  test "the built-in book has null ranges" do
    version = version()
    {0, _text, doc} = check(["--json"])
    assert doc["schema"] == "muro.check/v1"
    assert doc["version"] == version
    [file] = doc["files"]
    assert file["path"] == nil
    assert file["status"] == "proved"
    assert file["diagnostics"] == []

    assert Enum.map(file["definitions"], & &1["name"]) == [
             "plus",
             "IsEven",
             "half",
             "plus_suc",
             "half_ok"
           ]

    assert Enum.all?(file["definitions"], &(&1["range"] == nil and &1["status"] == "proved"))
  end

  test "several files are one document in the order given" do
    proved = fixture("proved.muro")
    failed = fixture("failed.muro")
    {1, text, doc} = check(["--json", proved, failed])
    assert one_line(text)

    assert Enum.map(doc["files"], &{&1["path"], &1["status"]}) == [
             {proved, "proved"},
             {failed, "failed"}
           ]
  end

  test "--json rejects --expect-refused and --against, and keeps the fuel error" do
    version = "Muro v#{version()}\n"
    message = "--json does not combine with --expect-refused or --against"

    assert Muro.CLI.Check.run(["--json", "--expect-refused", "bad", fixture("failed.muro")]) ==
             {:raise, version, message}

    assert Muro.CLI.Check.run(["--json", "--against", "a.muro", fixture("failed.muro")]) ==
             {:raise, version, message}

    assert Muro.CLI.Check.run(["--json", "--fuel", "0", fixture("proved.muro")]) ==
             {:raise, version, "--fuel must be a positive integer"}

    assert Muro.CLI.Check.run(["--against", "a.muro", fixture("failed.muro")]) ==
             {:raise, version, "--against needs --expect-refused"}
  end

  test "an axiom is unknown and a run that reaches one is failed" do
    accepted =
      write!("accepted.muro", """
      axiom lem : evidence Nat

      def via : evidence Nat := lem
      """)

    {0, _text, doc} = check(["--json", accepted])
    file = file!(doc, accepted)
    assert file["status"] == "unknown"
    lem = defn!(file, "lem")
    via = defn!(file, "via")
    assert lem["kind"] == "axiom"
    assert lem["status"] == "unknown"
    assert lem["reason"] == "axiom"
    assert via["status"] == "unknown"
    assert via["reason"] =~ "depends on "
    assert via["reason"] =~ ".lem"
    assert [%{"severity" => "info", "text" => text, "range" => range}] = via["messages"]
    assert text == via["reason"]
    assert range == via["range"]

    refused =
      write!("refused.muro", """
      axiom lem : evidence Nat

      def bad : run Nat := lem
      """)

    {1, _text, refused_doc} = check(["--json", refused])
    refused_file = file!(refused_doc, refused)
    assert refused_file["status"] == "failed"
    bad = defn!(refused_file, "bad")
    assert bad["kind"] == "run"
    assert bad["status"] == "failed"
    assert Enum.any?(bad["messages"], &String.contains?(&1["text"], "a run depends on"))
  end

  test "a declaration name with a quote or a trailing hyphen stays with that declaration" do
    path =
      write!("names.muro", """
      axiom lem : evidence Nat

      def step : run Nat := lem
      def n' : run Nat := step
      def ok : run Nat := 0
      def n : run Nat := 0
      def step- : run Nat := 0
      def n'- : run Nat := lem
      """)

    {1, _text, doc} = check(["--json", path])
    file = file!(doc, path)
    assert file["status"] == "failed"
    assert file["diagnostics"] == []

    assert Enum.map(file["definitions"], & &1["name"]) == [
             "lem",
             "step",
             "n'",
             "ok",
             "n",
             "step-",
             "n'-"
           ]

    assert defn!(file, "lem")["status"] == "unknown"
    assert defn!(file, "lem")["reason"] == "axiom"

    for name <- ["step", "n'", "n'-"] do
      defn = defn!(file, name)
      assert defn["status"] == "failed", name

      assert Enum.all?(defn["messages"], fn message ->
               String.starts_with?(message["text"], name <> " ") or
                 String.starts_with?(message["text"], name <> ":")
             end)

      assert Enum.any?(
               defn["messages"],
               &String.contains?(&1["text"], "#{name}: a run depends on")
             )
    end

    for name <- ["ok", "n", "step-"] do
      defn = defn!(file, name)
      assert defn["status"] == "proved", name
      assert defn["messages"] == []
    end
  end

  test "an accepted declaration that depends on an axiom is unknown when another declaration fails" do
    path =
      write!("mixed.muro", """
      axiom lem : evidence Nat

      def via : evidence Nat := lem
      def go : run Nat := lem
      def bad : run Nat := tt
      """)

    version = version()
    {1, _text, doc} = check(["--json", path])
    file = file!(doc, path)
    assert file["status"] == "failed"
    assert file["diagnostics"] == []

    via = defn!(file, "via")
    assert via["status"] == "unknown"
    assert via["reason"] =~ "depends on "
    assert via["reason"] =~ ".lem"
    assert [%{"severity" => "info", "text" => text}] = via["messages"]
    assert text == via["reason"]

    go = defn!(file, "go")
    assert go["status"] == "failed"
    assert Enum.any?(go["messages"], &String.contains?(&1["text"], "a run depends on"))

    bad = defn!(file, "bad")
    assert bad["status"] == "failed"
    assert Enum.any?(bad["messages"], &String.contains?(&1["text"], "cannot convert"))

    assert defn!(file, "lem")["status"] == "unknown"
    assert defn!(file, "lem")["reason"] == "axiom"

    assert {:raise, stdout, msg} = Muro.CLI.Check.run([path])
    assert stdout == "Muro v#{version}\n"
    assert msg =~ "go: a run depends on "
    assert msg =~ "bad body: cannot convert Unit ≁ Nat"
    refute msg =~ "via: depends on"
    refute msg =~ "All terms check"
    assert Muro.Check.axiom_lines() == []

    beside =
      write!("beside.muro", """
      axiom lem : evidence Nat

      def via : evidence Nat := lem
      def bad : run Nat := tt
      """)

    {1, _text, beside_doc} = check(["--json", beside])
    beside_file = file!(beside_doc, beside)
    assert beside_file["status"] == "failed"
    assert beside_file["diagnostics"] == []
    beside_via = defn!(beside_file, "via")
    assert beside_via["status"] == "unknown"
    assert beside_via["reason"] =~ "depends on "
    assert beside_via["reason"] =~ ".lem"
    assert defn!(beside_file, "bad")["status"] == "failed"
    assert defn!(beside_file, "lem")["reason"] == "axiom"
  end

  test "a choreography role that contains a quote is a party, and a prefix role is not" do
    path =
      write!("roles.muro", """
      choreography named
        roles al, coordinator, al'ice, bob
        coordinator chooses
          commit: al'ice -> bob : go
          abort: bob -> al'ice : stop
      """)

    {1, _text, doc} = check(["--json", path])
    file = file!(doc, path)
    assert file["status"] == "failed"
    assert file["diagnostics"] == []

    named = defn!(file, "named")
    assert named["kind"] == "choreography"
    assert named["status"] == "failed"
    [message] = named["messages"]
    assert message["text"] =~ "al'ice: branches"
    assert message["text"] =~ "bob: branches"
    refute message["text"] =~ "al: branches"

    assert Enum.map(named["parties"], & &1["name"]) == ["al'ice", "bob"]
    assert Enum.all?(named["parties"], &(&1["side"] == nil))
    assert Enum.map(named["parties"], &slice(path, &1["range"])) == ["al'ice", "bob"]
  end

  # `--family-search` and `--max-states` are application values, so these run alone.
  test "--json with --family-search cone reports the same statuses as the full search" do
    on_exit(fn ->
      Application.delete_env(:muro, :family_search)
      Application.delete_env(:muro, :family_max_states)
    end)

    path = "examples/keyed-publish.muro"
    {0, _, full} = check(["--json", "--family-search", "full", path])
    {0, _, cone} = check(["--json", path])

    statuses = fn doc ->
      Enum.map(file!(doc, path)["definitions"], &{&1["name"], &1["status"]})
    end

    assert statuses.(cone) == statuses.(full)
    assert defn!(file!(cone, path), "rollout")["status"] == "proved"
    assert defn!(file!(cone, path), "publish-after-drain")["status"] == "proved"

    assert elem(check(["--json", "--family-search", "cone", "examples/keyed-release.muro"]), 0) ==
             0
  end

  test "--json with --max-states reports unknown for each declaration whose search hits the bound" do
    on_exit(fn ->
      Application.delete_env(:muro, :family_search)
      Application.delete_env(:muro, :family_max_states)
    end)

    cap =
      ": more than 5 reachable states; the search stopped before it ran out of memory. " <>
        "That is not acceptance. Split the family or raise --max-states"

    # Lemma-discharged books build no graph and succeed even at `--max-states 5`.
    for path <- ["examples/keyed-release.muro", "examples/keyed-publish.muro"] do
      {0, _, doc} = check(["--json", "--max-states", "5", path])
      assert file!(doc, path)["status"] == "proved"
    end

    # Non-lemma formulas hit the bound under full search and under cone when
    # their smaller models also exceed 5 states.
    commands = "examples/keyed-commands.muro"
    {1, _, doc} = check(["--json", "--max-states", "5", commands])
    file = file!(doc, commands)
    assert file["status"] == "unknown"
    assert defn!(file, "commands")["status"] == "proved"
    defn = defn!(file, "earlier-first")
    assert defn["status"] == "unknown"
    assert defn["reason"] == "earlier-first" <> cap
    assert Enum.map(defn["messages"], & &1["text"]) == ["earlier-first" <> cap]

    rollback = "examples/keyed-rollback.muro"

    for flags <- [[], ["--family-search", "full"]] do
      {1, _, doc} = check(["--json", "--max-states", "5"] ++ flags ++ [rollback])
      file = file!(doc, rollback)
      assert file["status"] == "unknown"
      assert defn!(file, "rollout")["status"] == "proved"
      assert defn!(file, "some-front-before-worker")["status"] == "proved"

      for name <- ~w(front-before-worker worker-stays) do
        defn = defn!(file, name)
        assert defn["status"] == "unknown"
        assert defn["reason"] == name <> cap
        assert Enum.map(defn["messages"], & &1["text"]) == [name <> cap]
      end
    end
  end

  test "--json preserves source order of param declarations" do
    path =
      write!("param_order.muro", """
      param p : run Nat
      param p-is : evidence {p ≡ 0 : Nat}
      def held : evidence {p ≡ 0 : Nat} := p-is
      param q : run Nat
      def after-q : run Nat := 0
      """)

    {1, _text, doc} = check(["--json", path])
    file = file!(doc, path)
    assert file["status"] == "failed"

    assert Enum.map(file["definitions"], & &1["name"]) == [
             "p",
             "p-is",
             "held",
             "q",
             "after-q"
           ]
  end

  test "update check is skipped for --json invocations and lsp" do
    assert Muro.CLI.skip_update_check?(["check", "--json", "a.muro"])
    assert Muro.CLI.skip_update_check?(["check", "a.muro", "--json"])
    assert Muro.CLI.skip_update_check?(["words", "--json"])
    assert Muro.CLI.skip_update_check?(["lsp"])
    refute Muro.CLI.skip_update_check?(["check", "a.muro"])
    refute Muro.CLI.skip_update_check?(["--version"])
  end

  test "mix muro.check --json and the executable print the same document" do
    path = fixture("proved.muro")
    mix = capture_task(fn -> Mix.Tasks.Muro.Check.run(["--json", path]) end)
    cli = capture_main(["check", "--json", path])
    assert mix.code == 0
    assert cli.code == 0
    assert mix.stderr == ""
    assert cli.stderr == ""
    assert Muro.Test.MixOutput.drop_project_headers(mix.stdout) == cli.stdout
    assert cli.stdout =~ "\"schema\":\"muro.check/v1\""
  end

  test "a doc on a local definition is that definition's doc" do
    path = fixture("doc_term.muro")
    version = version()

    assert Muro.CLI.Check.run([path]) ==
             {:ok,
              "Muro v#{version}\nAll terms check. Design rule: evidence never becomes a run.\n",
              ""}

    {0, _text, doc} = check(["--json", path])
    file = file!(doc, path)
    assert file["status"] == "proved"
    assert file["diagnostics"] == []
    assert file["docs"] == []

    unit = defn!(file, "unit")
    assert unit["status"] == "proved"
    assert unit["doc"] == "a local definition"
    refute Map.has_key?(unit, "equation")
    refute Map.has_key?(unit, "refutes")

    floor = defn!(file, "floor")
    assert floor["kind"] == "spec"
    assert floor["status"] == "proved"
    refute Map.has_key?(floor, "doc")
  end

  test "a doc on an imported definition is a file doc" do
    path = fixture("doc_catalogue.muro")
    version = version()

    assert Muro.CLI.Check.run([path]) ==
             {:ok,
              "Muro v#{version}\nAll terms check. Design rule: evidence never becomes a run.\n",
              ""}

    {0, _text, doc} = check(["--json", path])
    file = file!(doc, path)
    assert file["status"] == "proved"
    assert file["definitions"] == []

    assert file["docs"] == [
             %{
               "name" => "floor",
               "book" => "test/fixtures/check-json/doc_term.muro",
               "text" => "the imported floor"
             }
           ]
  end

  test "an unknown doc name is refused and is not a docs entry" do
    path = fixture("doc_unknown.muro")
    version = version()

    assert Muro.CLI.Check.run([path]) ==
             {:raise, "Muro v#{version}\n", "#{path}:1:1: doc missing: not a definition in scope"}

    {1, _text, doc} = check(["--json", path])
    file = file!(doc, path)
    assert file["status"] == "failed"
    assert file["definitions"] == []
    assert file["docs"] == []

    assert file["diagnostics"] == [
             %{
               "path" => nil,
               "range" => point(1, 1),
               "severity" => "error",
               "text" => "doc missing: not a definition in scope"
             }
           ]
  end

  test "a second doc for one name refuses the book and keeps the first text" do
    path = fixture("doc_twice.muro")
    version = version()

    assert Muro.CLI.Check.run([path]) ==
             {:raise, "Muro v#{version}\n",
              """
              #{path}:2:1: doc unit: this name already has a doc

              #{path}:3:1: doc unit: this name already has a doc\
              """}

    {1, _text, doc} = check(["--json", path])
    file = file!(doc, path)
    assert file["status"] == "failed"
    assert file["docs"] == []
    assert file["diagnostics"] == []

    unit = defn!(file, "unit")
    assert unit["status"] == "failed"
    assert unit["doc"] == "first"

    assert unit["messages"] == [
             %{
               "range" => point(2, 1),
               "severity" => "error",
               "text" => "doc unit: this name already has a doc"
             },
             %{
               "range" => point(3, 1),
               "severity" => "error",
               "text" => "doc unit: this name already has a doc"
             }
           ]
  end

  test "a doc that repeats one written in an import names both clauses" do
    path = fixture("doc_again.muro")
    version = version()
    term = "test/fixtures/check-json/doc_term.muro"

    assert Muro.CLI.Check.run([path]) ==
             {:raise, "Muro v#{version}\n",
              """
              #{path}:3:1: doc unit: this name already has a doc

              #{term}:5:1: doc unit: this name already has a doc\
              """}

    {1, _text, doc} = check(["--json", path])
    file = file!(doc, path)
    assert file["status"] == "failed"
    assert file["definitions"] == []

    assert file["docs"] == [
             %{"name" => "unit", "book" => term, "text" => "another sentence"}
           ]

    assert file["diagnostics"] == [
             %{
               "path" => nil,
               "range" => point(3, 1),
               "severity" => "error",
               "text" => "doc unit: this name already has a doc"
             },
             %{
               "path" => term,
               "range" => point(5, 1),
               "severity" => "error",
               "text" => "doc unit: this name already has a doc"
             }
           ]
  end

  test "a doc line break is a parse error" do
    path = fixture("doc_break.muro")
    version = version()

    assert Muro.CLI.Check.run([path]) ==
             {:raise, "Muro v#{version}\n", "#{path}:2:16: a doc is one line"}

    {1, _text, doc} = check(["--json", path])
    file = file!(doc, path)
    assert file["status"] == "failed"
    assert file["definitions"] == []
    assert file["docs"] == []

    assert file["diagnostics"] == [
             %{
               "path" => nil,
               "range" => point(2, 16),
               "severity" => "error",
               "text" => "a doc is one line"
             }
           ]
  end

  test "equation is a literal refl fact, and refutes is a proved arrow to Empty" do
    path = fixture("doc_eq.muro")
    version = version()

    assert Muro.CLI.Check.run([path]) ==
             {:ok,
              "Muro v#{version}\nAll terms check. Design rule: evidence never becomes a run.\n",
              ""}

    {0, _text, doc} = check(["--json", path])
    file = file!(doc, path)
    assert file["status"] == "proved"
    assert file["docs"] == []
    assert file["diagnostics"] == []

    small = defn!(file, "g-small")
    assert small["kind"] == "evidence"
    assert small["status"] == "proved"
    assert small["doc"] == "An order of 3 is refused"

    assert small["equation"] == %{
             "fn" => "verdict",
             "args" => [3],
             "is" => %{"con" => "refused", "args" => []}
           }

    refute Map.has_key?(small, "refutes")

    assert defn!(file, "g-lim")["equation"] == %{
             "fn" => "cap",
             "args" => [3],
             "is" => %{"con" => "limited", "args" => [3]}
           }

    assert defn!(file, "g-plus")["equation"] == %{"fn" => "plus", "args" => [1, 1], "is" => 2}

    assert defn!(file, "g-pred")["equation"] == %{
             "fn" => "pred",
             "args" => [%{"con" => "suc", "args" => [0]}],
             "is" => 0
           }

    assert defn!(file, "g-bool")["equation"] == %{
             "fn" => "not",
             "args" => [false],
             "is" => true
           }

    plain = defn!(file, "not-literal")
    assert plain["status"] == "proved"
    refute Map.has_key?(plain, "equation")
    refute Map.has_key?(plain, "doc")
    refute Map.has_key?(plain, "refutes")

    clash = defn!(file, "clash")
    assert clash["status"] == "proved"
    assert clash["refutes"] == true
    refute Map.has_key?(clash, "equation")
    refute Map.has_key?(clash, "doc")

    for name <- ~w(Verdict verdict cap) do
      defn = defn!(file, name)
      refute Map.has_key?(defn, "doc")
      refute Map.has_key?(defn, "equation")
      refute Map.has_key?(defn, "refutes")
    end
  end

  test "a refuted type that depends on an axiom has no refutes field" do
    path = fixture("doc_axiom.muro")
    version = version()

    assert Muro.CLI.Check.run([path]) ==
             {:ok,
              """
              Muro v#{version}
              via-axiom: depends on doc_axiom.gap
              All terms check. Design rule: evidence never becomes a run.
              """, ""}

    {0, _text, doc} = check(["--json", path])
    file = file!(doc, path)
    assert file["status"] == "unknown"
    assert file["docs"] == []

    gap = defn!(file, "gap")
    assert gap["status"] == "unknown"
    assert gap["reason"] == "axiom"
    refute Map.has_key?(gap, "refutes")

    via = defn!(file, "via-axiom")
    assert via["status"] == "unknown"
    assert via["reason"] == "via-axiom: depends on doc_axiom.gap"
    refute Map.has_key?(via, "refutes")
    refute Map.has_key?(via, "equation")

    assert defn!(file, "unit")["status"] == "proved"
  end

  test "a doc of a prelude name is listed on the file and does not hide that name" do
    path =
      write!("plus.muro", """
      def unit : run Nat := 0
      doc plus "addition on Nat"
      """)

    {0, _text, doc} = check(["--json", path])
    file = file!(doc, path)
    assert file["status"] == "proved"
    assert Enum.map(file["definitions"], & &1["name"]) == ["unit"]
    refute Map.has_key?(defn!(file, "unit"), "doc")

    assert file["docs"] == [
             %{"name" => "plus", "book" => "prelude", "text" => "addition on Nat"}
           ]

    again =
      write!("plus-twice.muro", """
      def unit : run Nat := 0
      doc plus "one"
      doc plus "two"
      """)

    {1, _text, refused} = check(["--json", again])
    refused_file = file!(refused, again)
    assert defn!(refused_file, "unit")["status"] == "proved"

    assert Enum.map(refused_file["diagnostics"], & &1["text"]) == [
             "doc plus: this name already has a doc",
             "doc plus: this name already has a doc"
           ]

    assert Enum.all?(refused_file["diagnostics"], &(&1["path"] == nil))
  end

  test "doc failures follow earlier type errors in plain and JSON reports" do
    path =
      write!(
        "doc-order.muro",
        "def bad : run Nat := tt\ndoc missing \"x\"\ndef bad2 : run Nat := tt\n"
      )

    assert {:raise, _, plain} = Muro.CLI.Check.run([path])
    assert plain_lines(plain) == [1, 2, 3]

    # JSON lists definitions in source order, each with its messages,
    # and the doc refusal among the diagnostics. Each carries its line.
    {1, _, json} = check(["--json", path])
    file = file!(json, path)
    assert Enum.map(file["definitions"], & &1["name"]) == ["bad", "bad2"]
    assert message_lines(defn!(file, "bad")) == [1]
    assert message_lines(defn!(file, "bad2")) == [3]
    assert diagnostic_lines(file) == [2]
  end

  test "duplicate docs of a prelude name print at their clauses, before a later error" do
    path =
      write!("doc-plus-twice.muro", "doc plus \"a\"\ndoc plus \"b\"\ndef bad : run Nat := tt\n")

    assert {:raise, _, plain} = Muro.CLI.Check.run([path])
    assert plain_lines(plain) == [1, 2, 3]

    {1, _, json} = check(["--json", path])
    file = file!(json, path)
    assert diagnostic_lines(file) == [1, 2]
    assert message_lines(defn!(file, "bad")) == [3]
  end

  test "duplicate docs of a prelude name print at their clauses, around an earlier error" do
    path =
      write!("doc-plus-split.muro", "doc plus \"a\"\ndef bad : run Nat := tt\ndoc plus \"b\"\n")

    assert {:raise, _, plain} = Muro.CLI.Check.run([path])
    assert plain_lines(plain) == [1, 2, 3]
    assert plain =~ ~r/1:1: doc plus.*\n\n.*2:1: bad body.*\n\n.*3:1: doc plus/s

    {1, _, json} = check(["--json", path])
    file = file!(json, path)
    assert diagnostic_lines(file) == [1, 3]
    assert message_lines(defn!(file, "bad")) == [2]
  end

  @axiom_gap """
  axiom lem : evidence Π (n : Nat) → Nat
  def via : evidence Π (n : Nat) → Nat := lem
  def ignore : run Π (- _ : Π (n : Nat) → Nat) → Nat :=
    λ (- _ : Π (n : Nat) → Nat) → 0
  def go : run Nat := ignore via
  """

  test "an axiom failure prints at its own declaration, before a later error" do
    path = write!("axiom-order.muro", @axiom_gap <> "def bad : run Nat := tt\n")
    assert {:raise, _, plain} = Muro.CLI.Check.run([path])
    assert plain_lines(plain) == [5, 6]
    assert plain =~ ~r/5:1: go: a run depends on.*\n\n.*6:1: bad body/s
  end

  test "an axiom failure and a doc refusal print in book order with a later error" do
    src = @axiom_gap <> "doc missing \"x\"\ndef bad : run Nat := tt\n"
    path = write!("axiom-doc-order.muro", src)
    assert {:raise, _, plain} = Muro.CLI.Check.run([path])
    assert plain_lines(plain) == [5, 6, 7]

    {1, _, json} = check(["--json", path])
    file = file!(json, path)
    assert message_lines(defn!(file, "go")) == [5]
    assert message_lines(defn!(file, "bad")) == [7]
    assert diagnostic_lines(file) == [6]
  end

  test "duplicate docs of a prelude name print between an axiom failure and a later error" do
    src = @axiom_gap <> "doc plus \"a\"\ndoc plus \"b\"\ndef bad : run Nat := tt\n"
    path = write!("axiom-doc-plus.muro", src)
    assert {:raise, _, plain} = Muro.CLI.Check.run([path])
    assert plain_lines(plain) == [5, 6, 7, 8]

    {1, _, json} = check(["--json", path])
    file = file!(json, path)
    assert message_lines(defn!(file, "go")) == [5]
    assert message_lines(defn!(file, "bad")) == [8]
    assert diagnostic_lines(file) == [6, 7]
  end

  test "a duplicate name stops the book before its doc clauses are judged" do
    path =
      write!(
        "doc-dup-name.muro",
        "def a : run Nat := 0\ndef a : run Nat := 1\ndoc missing \"x\"\n"
      )

    assert {:raise, _, plain} = Muro.CLI.Check.run([path])
    assert plain_lines(plain) == [1, 2]
    assert plain =~ "duplicate name a"
    refute plain =~ "doc missing"

    fixed = write!("doc-dup-fixed.muro", "def a : run Nat := 0\ndoc missing \"x\"\n")
    assert {:raise, _, plain} = Muro.CLI.Check.run([fixed])
    assert plain =~ "2:1: doc missing: not a definition in scope"
  end

  defp plain_lines(plain) do
    ~r/\.muro:(\d+):\d+: /
    |> Regex.scan(plain)
    |> Enum.map(fn [_, line] -> String.to_integer(line) end)
  end

  defp message_lines(defn) do
    Enum.map(defn["messages"], &get_in(&1, ["range", "start", "line"]))
  end

  defp diagnostic_lines(file) do
    Enum.map(file["diagnostics"], &get_in(&1, ["range", "start", "line"]))
  end

  test "metadata respects hidden prelude and only names run functions" do
    path =
      write!("doc-scope.muro", """
      def plus : run Π (n : Nat) → Π (m : Nat) → Nat :=
        λ (n : Nat) → λ (m : Nat) →
          match n motive (λ _ → Nat)
            | 0 => m
            | suc np => suc(plus np m)
      doc plus_suc "x"
      def t : evidence {plus_suc 1 1 ≡ 2 : Nat} := refl
      def h : evidence {sym 1 ≡ 1 : Nat} := refl
      def own : spec Π (n : Nat) → Nat := λ (n : Nat) → n
      def q : evidence {own 1 ≡ 1 : Nat} := refl
      """)

    assert {:raise, _, plain} = Muro.CLI.Check.run([path])
    assert plain =~ "doc plus_suc: not a definition in scope"
    {1, _, json} = check(["--json", path])
    file = file!(json, path)
    assert file["docs"] == []
    for name <- ["t", "h", "q"], do: refute(Map.has_key?(defn!(file, name), "equation"))
  end

  test "the fixture readme names every book" do
    text = File.read!(Path.join(@dir, "README.md"))

    names =
      @dir
      |> File.ls!()
      |> Enum.filter(&String.ends_with?(&1, ".muro"))
      |> Enum.sort()

    assert "proved.muro" in names
    assert "doc_eq.muro" in names

    for name <- names do
      assert text =~ name, name
      assert File.exists?(Path.join(@dir, name))
    end
  end

  defp check(args) do
    case Muro.CLI.Check.run(args) do
      {:ok, text, ""} ->
        {0, text, decode(text)}

      {:exit, code, text, []} ->
        {code, text, decode(text)}

      other ->
        flunk("expected a JSON result, got: #{inspect(other)}")
    end
  end

  defp decode(text) do
    assert one_line(text)
    JSON.decode!(text)
  end

  defp one_line(text) do
    String.ends_with?(text, "\n") and not String.contains?(String.trim_trailing(text, "\n"), "\n")
  end

  defp file!(doc, path) do
    assert doc["schema"] == "muro.check/v1"
    assert doc["version"] == version()
    [file] = doc["files"]
    assert file["path"] == path
    assert file["version"] == version()
    file
  end

  defp defn!(file, name) do
    case Enum.find(file["definitions"], &(&1["name"] == name)) do
      nil -> flunk("missing definition #{name} in #{inspect(file["definitions"])}")
      defn -> defn
    end
  end

  defp span(sl, sc, el, ec) do
    %{"start" => %{"line" => sl, "column" => sc}, "end" => %{"line" => el, "column" => ec}}
  end

  defp point(line, col) do
    %{"start" => %{"line" => line, "column" => col}, "end" => nil}
  end

  defp slice(path, %{"start" => start, "end" => finish}) do
    src = File.read!(path)
    a = Muro.Print.pos_to_byte(src, start["line"], start["column"])
    b = Muro.Print.pos_to_byte(src, finish["line"], finish["column"])
    binary_part(src, a, b - a)
  end

  defp name_of(%{"text" => text}) do
    [name | _] = String.split(text, " ", parts: 2)
    name
  end

  defp fixture(name), do: Path.join(@dir, name)

  defp version, do: Mix.Tasks.Muro.version()

  defp fuel_plain(path) do
    lines =
      [
        "1:1: id type",
        "7:1: three body",
        "5:1: pred type",
        "11:1: inj-suc body",
        "16:1: plus type",
        "22:1: plus_suc body",
        "31:1: sym productivity",
        "36:1: cong productivity"
      ]
      |> Enum.map(fn loc ->
        "#{path}:#{loc}: out of fuel (the checker gave up reducing; raise the fuel)"
      end)

    Enum.join(lines, "\n\n")
  end

  defp write!(name, src) do
    path =
      Path.join(
        System.tmp_dir!(),
        "muro_check_json_#{System.unique_integer([:positive])}_#{name}"
      )

    File.write!(path, src)
    on_exit(fn -> File.rm(path) end)
    path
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
                {:ok, 0}
              rescue
                error in Mix.Error -> {:raise, 1, error.message}
              catch
                :exit, {:shutdown, code} -> {:exit, code}
              end

            send(parent, {:result, result})
          end)

        send(parent, {:stderr, stderr})
      end)

    assert_received {:stderr, stderr}
    assert_received {:result, result}
    code = elem(result, 1)
    %{stdout: stdout, stderr: stderr, code: code}
  end

  defp capture_main(argv) do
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
end
