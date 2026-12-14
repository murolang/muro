defmodule Muro.RefusedTest do
  use ExUnit.Case, async: false

  @restore """
  temporal restore-first : run :=
    forall (k : key). always ((done k (builder -> index : merge)) implies (done k (builder -> index : restore)))
  """

  @keep """
  temporal keep-after : run :=
    forall (k : key). always ((done k (builder -> index : keep)) implies (done k (builder -> index : restore)))
  """

  @restore_spaced """
  -- same formula, different layout
  temporal restore-first : run :=
    forall (k : key).

    always (
      (done k (builder -> index : merge))
      implies
      (done k (builder -> index : restore))
    )
  """

  @restore_drift """
  temporal restore-first : run :=
    forall (k : key).

    always ((done k (builder -> index : merge)) implies (done k (builder -> index : keep)))
  """

  @good_steps """
    builder -> pages : render
    builder -> index : restore
    builder chooses
      fresh: builder -> index : merge
      pinned: builder -> index : keep
  """

  @merge_first_steps """
    builder -> pages : render
    builder chooses
      fresh: builder -> index : merge
             builder -> index : restore
      pinned: builder -> index : restore
              builder -> index : keep
  """

  @both_bad_steps """
    builder -> pages : render
    builder chooses
      fresh: builder -> index : merge
             builder -> index : restore
      pinned: builder -> index : keep
              builder -> index : restore
  """

  @keep_fails_steps """
    builder -> pages : render
    builder chooses
      fresh: builder -> index : restore
             builder -> index : merge
      pinned: builder -> index : keep
              builder -> index : restore
  """

  @one "def one : run Nat := suc 0\n"

  test "failure_report names every declaration that fails, and check_sig joins those messages" do
    {:ok, parsed} =
      Muro.Parser.parse("""
      def a : run Nat := true
      def b : run Nat := true
      """)

    book = Muro.Prelude.for_check(parsed)
    assert {:failures, items} = Muro.Check.failure_report(book)
    names = Enum.map(items, & &1.name)
    assert "a" in names
    assert "b" in names

    assert {:error, joined} = Muro.Check.check_sig(book)
    assert joined == Enum.map_join(items, "\n\n", & &1.message)
  end

  test "a string array is breaks, and a non-string array is still refused" do
    assert {:error, unknown} =
             Muro.Toml.parse_muro("""
             muro = "0.0.0"
             modules = []
             breaks_note = "no"
             """)

    assert unknown =~ "unknown key breaks_note"

    assert {:error, modules} =
             Muro.Toml.parse_muro("""
             muro = "0.0.0"
             modules = ["a"]
             """)

    assert modules =~ "modules must be an array of tables"

    assert {:error, ints} =
             Muro.Toml.parse_muro("""
             muro = "0.0.0"
             modules = []

             [[refused]]
             book = "bad.muro"
             breaks = [1]
             """)

    assert ints =~ "only an empty array or an array of strings is supported"

    assert {:ok, refused} =
             Muro.Toml.parse_muro("""
             muro = "0.0.0"
             modules = []

             [[refused]]
             book = "refused/merge_first.muro"
             breaks = [
               "restore-first", # first
               "keep-after",
             ]
             """)

    assert Keyword.get(refused, :refused) == [
             [book: "refused/merge_first.muro", breaks: ["restore-first", "keep-after"]]
           ]
  end

  test "manifest errors name the refused entry" do
    dir = tmp_dir()
    write(dir, "build.muro", choreo(@good_steps, @restore))
    write(dir, "refused/merge_first.muro", choreo(@merge_first_steps, @restore))
    version = Mix.Tasks.Muro.version()

    assert {:error, unknown} =
             load_toml(dir, """
             muro = "#{version}"
             modules = []

             [[refused]]
             book = "refused/merge_first.muro"
             breaks = "restore-first"
             note = "x"
             """)

    assert unknown =~ "refused entry 1: unknown key note"

    assert {:error, missing_book} =
             load_toml(dir, """
             muro = "#{version}"
             modules = []

             [[refused]]
             breaks = "restore-first"
             """)

    assert missing_book =~ "refused entry 1: missing book"

    assert {:error, missing_breaks} =
             load_toml(dir, """
             muro = "#{version}"
             modules = []

             [[refused]]
             book = "refused/merge_first.muro"
             """)

    assert missing_breaks =~ "refused entry 1: missing breaks"

    assert {:error, empty} =
             load_toml(dir, """
             muro = "#{version}"
             modules = []

             [[refused]]
             book = "refused/merge_first.muro"
             breaks = []
             """)

    assert empty =~ "refused entry 1: breaks is empty"

    assert {:error, blank} =
             load_toml(dir, """
             muro = "#{version}"
             modules = []

             [[refused]]
             book = "refused/merge_first.muro"
             breaks = ""
             """)

    assert blank =~ "refused entry 1: breaks must name a requirement"

    assert {:error, repeats} =
             load_toml(dir, """
             muro = "#{version}"
             modules = []

             [[refused]]
             book = "refused/merge_first.muro"
             breaks = ["restore-first", "restore-first"]
             """)

    assert repeats =~ "refused entry 1: breaks repeats restore-first"

    assert {:error, outside} =
             load_toml(dir, """
             muro = "#{version}"
             modules = []

             [[refused]]
             book = "../merge_first.muro"
             breaks = "restore-first"
             """)

    assert outside =~ "refused entry 1: book is outside the project"

    assert {:error, gone} =
             load_toml(dir, """
             muro = "#{version}"
             modules = []

             [[refused]]
             book = "refused/missing.muro"
             breaks = "restore-first"
             """)

    assert gone =~ "refused entry 1: missing book refused/missing.muro"

    assert {:error, against_gone} =
             load_toml(dir, """
             muro = "#{version}"
             modules = []

             [[refused]]
             book = "refused/merge_first.muro"
             breaks = "restore-first"
             against = "missing.muro"
             """)

    assert against_gone =~ "refused entry 1: missing against missing.muro"

    assert {:ok, manifest} =
             load_toml(dir, """
             muro = "#{version}"
             modules = []
             refused = []
             """)

    assert manifest.refused == []

    write_exs(dir, """
    [
      muro: "#{version}",
      modules: [],
      refused: [
        [book: "refused/merge_first.muro", breaks: "restore-first", against: "build.muro"]
      ]
    ]
    """)

    assert {:ok, from_exs} = Muro.Manifest.load(dir)

    assert from_exs.refused == [
             %{
               book: "refused/merge_first.muro",
               breaks: ["restore-first"],
               against: "build.muro"
             }
           ]
  end

  test "cargo metadata accepts a refused entry" do
    version = Mix.Tasks.Muro.version()

    assert {:ok, term} =
             Muro.Toml.parse_cargo_metadata("""
             [package]
             name = "demo"

             [package.metadata.muro]
             muro = "#{version}"
             modules = []

             [[package.metadata.muro.refused]]
             book = "refused/merge_first.muro"
             breaks = ["restore-first"]
             """)

    assert Keyword.get(term, :refused) == [
             [book: "refused/merge_first.muro", breaks: ["restore-first"]]
           ]
  end

  test "gen accepts one failed requirement, emits nothing for it, and matches a reformatted formula" do
    dir =
      project_with(
        choreo(@merge_first_steps, @restore),
        @restore_spaced <> "\ndef spare : run Nat := 0\n"
      )

    assert {:ok, out, ""} = gen(dir)
    assert out =~ "written lib/app.ex\n"
    assert out =~ "refused as expected: refused/merge_first.muro (restore-first)\n"
    assert File.regular?(Path.join(dir, "lib/app.ex"))
    assert File.ls!(Path.join(dir, "lib")) == ["app.ex"]

    assert {:ok, check, ""} = gen(dir, ["--check"])

    assert check ==
             "refused as expected: refused/merge_first.muro (restore-first)\nok\n"
  end

  test "a manifest with no modules still reports a refused book and writes nothing" do
    dir = tmp_dir()
    write(dir, "refused/merge_first.muro", choreo(@merge_first_steps, @restore))

    write_toml(dir, """
    modules = []

    #{refused("refused/merge_first.muro", "restore-first")}
    """)

    assert {:ok, out, ""} = gen(dir)
    assert out == "refused as expected: refused/merge_first.muro (restore-first)\n"
    refute File.dir?(Path.join(dir, "lib"))

    assert {:ok, check, ""} = gen(dir, ["--check"])

    assert check ==
             "refused as expected: refused/merge_first.muro (restore-first)\nok\n"
  end

  test "gen accepts every named requirement" do
    dir = tmp_dir()
    write(dir, "refused/both.muro", choreo(@both_bad_steps, @restore <> "\n" <> @keep))
    write_modules(dir, @one, refused("refused/both.muro", ["restore-first", "keep-after"]))

    assert {:ok, out, ""} = gen(dir)
    assert out =~ "refused as expected: refused/both.muro (restore-first, keep-after)\n"
  end

  test "a book that checks is not a refused entry" do
    dir = tmp_dir()
    write(dir, "refused/holds.muro", choreo(@good_steps, @restore))
    write_modules(dir, @one, refused("refused/holds.muro", "restore-first"))

    assert {:raise, "", msg} = gen(dir)
    assert msg =~ "refused entry 1 (refused/holds.muro): the book checks"
    refute msg =~ "did not fail"
    assert msg =~ "muro.gen wrote nothing"
    refute File.regular?(Path.join(dir, "lib/app.ex"))
  end

  test "a later declaration failing is reported with the requirement" do
    dir = tmp_dir()

    write(
      dir,
      "refused/merge_first.muro",
      choreo(@merge_first_steps, @restore, "def bad : run Nat := true\n")
    )

    write_modules(dir, @one, refused("refused/merge_first.muro", "restore-first"))

    assert {:raise, "", msg} = gen(dir)
    assert msg =~ "refused entry 1 (refused/merge_first.muro): bad also fails"
    refute msg =~ "refused as expected"
    assert msg =~ "muro.gen wrote nothing"
  end

  test "a requirement that holds is not the one that failed" do
    dir = tmp_dir()

    write(
      dir,
      "refused/keep_first.muro",
      choreo(@keep_fails_steps, @restore <> "\n" <> @keep)
    )

    write_modules(dir, @one, refused("refused/keep_first.muro", "restore-first"))

    assert {:raise, "", msg} = gen(dir)
    assert msg =~ "refused entry 1 (refused/keep_first.muro): restore-first did not fail"
    assert msg =~ "keep-after also fails"
    refute msg =~ "refused as expected"
  end

  test "only some of the named requirements failing is an error" do
    dir = tmp_dir()

    write(
      dir,
      "refused/keep_first.muro",
      choreo(@keep_fails_steps, @restore <> "\n" <> @keep)
    )

    write_modules(dir, @one, refused("refused/keep_first.muro", ["restore-first", "keep-after"]))

    assert {:raise, "", msg} = gen(dir)
    assert msg =~ "restore-first did not fail"
    refute msg =~ "keep-after did not fail"
    refute msg =~ "refused as expected"
  end

  test "a family that fails is not covered by naming only the formula" do
    dir = tmp_dir()

    write(dir, "refused/orphan.muro", """
    family run : other per key

    #{@restore}
    def book : run Nat := 0
    """)

    write_modules(dir, @one, refused("refused/orphan.muro", "restore-first"))

    assert {:raise, "", msg} = gen(dir)
    assert msg =~ "refused entry 1 (refused/orphan.muro): run also fails"
    refute msg =~ "restore-first did not fail"
    refute msg =~ "refused as expected"
    assert msg =~ "muro.gen wrote nothing"
  end

  test "a duplicate name is not a refused requirement" do
    dir = tmp_dir()

    write(dir, "refused/twice.muro", """
    #{@restore}
    #{@restore}
    def book : run Nat := 0
    """)

    write_modules(dir, @one, refused("refused/twice.muro", "restore-first"))

    assert {:raise, "", msg} = gen(dir)
    assert msg =~ "refused entry 1 (refused/twice.muro): does not check"
    assert msg =~ "duplicate name"
    refute msg =~ "refused as expected"
    refute msg =~ "did not fail"
  end

  test "a parse error is not a failed requirement" do
    dir = tmp_dir()
    write(dir, "refused/typo.muro", "def book run Nat := 0\n")
    write_modules(dir, @one, refused("refused/typo.muro", "restore-first"))

    assert {:raise, "", msg} = gen(dir)
    assert msg =~ "refused entry 1 (refused/typo.muro): does not parse"
    assert msg =~ "expected :"
    refute msg =~ "did not fail"
    refute msg =~ "refused as expected"
  end

  test "a drifted formula after a blank line does not match, and layout alone does" do
    dir = tmp_dir()
    write(dir, "refused/merge_first.muro", formula_book(@restore))
    write(dir, "build.muro", formula_book(@restore_drift))
    write_modules(dir, @one, refused("refused/merge_first.muro", "restore-first", "build.muro"))

    assert {:raise, "", drifted} = gen(dir)

    assert drifted =~
             "refused entry 1 (refused/merge_first.muro): restore-first differs from build.muro"

    refute drifted =~ "does not check"
    refute drifted =~ "also fails"

    write(dir, "build.muro", formula_book(@restore_spaced))
    # The refused book is only the formula, so the requirement fails for lack of
    # a family. That still proves the spaced formula was the same term: a
    # difference would have stopped before the checker.
    assert {:ok, matched, ""} = gen(dir)
    assert matched =~ "refused as expected: refused/merge_first.muro (restore-first)"
  end

  test "against without the requirement is an error, and so is a name that is not one" do
    dir = tmp_dir()
    write(dir, "refused/merge_first.muro", formula_book(@restore))
    write(dir, "build.muro", "def book : run Nat := 0\n")
    write_modules(dir, @one, refused("refused/merge_first.muro", "restore-first", "build.muro"))

    assert {:raise, "", missing} = gen(dir)
    assert missing =~ "build.muro has no requirement restore-first"
    refute missing =~ "does not check"

    write_modules(dir, @one, refused("refused/merge_first.muro", "run"))

    assert {:raise, "", not_one} = gen(dir)
    assert not_one =~ "run is not a requirement"
    refute not_one =~ "the book checks"
  end

  test "a module failure and a refused problem are both reported, and nothing is written once" do
    dir = tmp_dir()

    write(dir, "priv/one.muro", """
    def z : run Nat := 0
    def z : run Nat := suc 0
    """)

    write(dir, "refused/typo.muro", "def book run Nat := 0\n")

    write_toml(dir, """
    [[modules]]
    book = "priv/one.muro"
    target = "lib/app.ex"
    module = "App"
    backend = "elixir"

    [[refused]]
    book = "refused/typo.muro"
    breaks = "restore-first"
    """)

    assert {:raise, "", msg} = gen(dir)
    assert msg =~ "lib/app.ex: priv/one.muro does not check"
    assert msg =~ "does not parse"
    assert length(String.split(msg, "muro.gen wrote nothing")) == 2
    refute File.regular?(Path.join(dir, "lib/app.ex"))
  end

  test "--skip-check still judges a refused entry" do
    dir = tmp_dir()
    write(dir, "refused/holds.muro", choreo(@good_steps, @restore))
    write_modules(dir, @one, refused("refused/holds.muro", "restore-first"))

    assert {:raise, "", msg} = gen(dir, ["--skip-check"])
    assert msg =~ "the book checks"
    assert msg =~ "muro.gen wrote nothing"
    refute File.regular?(Path.join(dir, "lib/app.ex"))

    write(dir, "refused/merge_first.muro", choreo(@merge_first_steps, @restore))
    write_modules(dir, @one, refused("refused/merge_first.muro", "restore-first"))

    assert {:ok, out, ""} = gen(dir, ["--skip-check"])
    assert out =~ "written lib/app.ex\n"
    assert out =~ "refused as expected: refused/merge_first.muro (restore-first)\n"
  end

  test "muro check --expect-refused agrees with the manifest" do
    dir = tmp_dir()
    write(dir, "build.muro", formula_book(@restore_spaced))
    write(dir, "refused/merge_first.muro", choreo(@merge_first_steps, @restore))
    write(dir, "refused/both.muro", choreo(@both_bad_steps, @restore <> "\n" <> @keep))
    write(dir, "refused/holds.muro", choreo(@good_steps, @restore))
    write(dir, "tiny.muro", @one)

    assert {:ok, ok, ""} =
             check(dir, ["--expect-refused", "restore-first", "refused/merge_first.muro"])

    assert ok =~ "Muro v"
    assert ok =~ "refused as expected: refused/merge_first.muro (restore-first)\n"
    refute ok =~ "All terms check"

    assert {:ok, multi, ""} =
             check(dir, [
               "--expect-refused",
               "restore-first",
               "--expect-refused",
               "keep-after",
               "refused/both.muro"
             ])

    assert multi =~ "refused as expected: refused/both.muro (restore-first, keep-after)\n"
    refute multi =~ "All terms check"

    assert {:ok, matched, ""} =
             check(dir, [
               "--expect-refused",
               "restore-first",
               "--against",
               "build.muro",
               "refused/merge_first.muro"
             ])

    assert matched =~ "refused as expected: refused/merge_first.muro (restore-first)\n"

    assert {:raise, version, holds} =
             check(dir, ["--expect-refused", "restore-first", "refused/holds.muro"])

    assert version =~ "Muro v"
    assert holds =~ "refused/holds.muro: the book checks"

    assert {:raise, _, missing} =
             check(dir, ["--expect-refused", "no-such", "refused/merge_first.muro"])

    assert missing =~ "no-such is not a requirement"

    assert {:raise, _, needs_book} = check(dir, ["--expect-refused", "restore-first"])
    assert needs_book =~ "--expect-refused needs a book"

    assert {:raise, _, one_book} =
             check(dir, ["--expect-refused", "restore-first", "a.muro", "b.muro"])

    assert one_book =~ "--expect-refused checks one book"

    assert {:raise, _, needs_flag} = check(dir, ["--against", "build.muro", "tiny.muro"])
    assert needs_flag =~ "--against needs --expect-refused"

    assert {:raise, _, repeats} =
             check(dir, [
               "--expect-refused",
               "restore-first",
               "--expect-refused",
               "restore-first",
               "refused/merge_first.muro"
             ])

    assert repeats =~ "--expect-refused repeats restore-first"

    assert {:raise, _, fuel} =
             check(dir, ["--fuel", "0", "--expect-refused", "restore-first", "tiny.muro"])

    assert fuel =~ "--fuel must be a positive integer"

    assert {:raise, _, blank} =
             check(dir, ["--expect-refused", "", "refused/merge_first.muro"])

    assert blank =~ "--expect-refused needs a name"

    assert {:raise, _, missing_book} =
             check(dir, ["--expect-refused", "restore-first", "refused/missing.muro"])

    assert missing_book =~
             "refused/missing.muro: does not check\nmissing book refused/missing.muro"

    write(dir, "build.muro", "def book run Nat := 0\n")

    assert {:raise, _, against_parse} =
             check(dir, [
               "--expect-refused",
               "restore-first",
               "--against",
               "build.muro",
               "refused/merge_first.muro"
             ])

    assert against_parse =~ "build.muro does not parse"
    assert against_parse =~ "expected :"
    refute against_parse =~ "does not check"
    refute against_parse =~ "also fails"

    assert {:ok, plain, ""} = check(dir, ["tiny.muro"])
    assert plain =~ "All terms check. Design rule: evidence never becomes a run."
    refute plain =~ "refused as expected"
  end

  defp choreo(steps, temporals, extra \\ "") do
    """
    choreography build
      roles builder, pages, index
    #{steps}
    family run : build per key

    #{temporals}
    def book : run Nat := 0
    #{extra}
    """
  end

  defp formula_book(temporal) do
    temporal <> "\ndef book : run Nat := 0\n"
  end

  defp project_with(refused_src, against_src) do
    dir = tmp_dir()
    write(dir, "refused/merge_first.muro", refused_src)
    write(dir, "build.muro", against_src)
    write_modules(dir, @one, refused("refused/merge_first.muro", "restore-first", "build.muro"))
    dir
  end

  defp refused(book, breaks, against \\ nil) do
    breaks =
      case breaks do
        name when is_binary(name) -> "\"#{name}\""
        names -> "[" <> Enum.map_join(names, ", ", &"\"#{&1}\"") <> "]"
      end

    against = if against, do: "against = \"#{against}\"\n", else: ""

    """
    [[refused]]
    book = "#{book}"
    breaks = #{breaks}
    #{against}
    """
  end

  defp write_modules(dir, source, refused_toml) do
    write(dir, "priv/one.muro", source)

    write_toml(dir, """
    [[modules]]
    book = "priv/one.muro"
    target = "lib/app.ex"
    module = "App"
    backend = "elixir"

    #{refused_toml}
    """)
  end

  defp write_toml(dir, body) do
    File.write!(Path.join(dir, "muro.toml"), """
    muro = "#{Mix.Tasks.Muro.version()}"
    #{body}
    """)
  end

  defp write_exs(dir, body) do
    File.rm(Path.join(dir, "muro.toml"))
    File.write!(Path.join(dir, "muro.exs"), body)
  end

  defp load_toml(dir, text) do
    File.write!(Path.join(dir, "muro.toml"), text)
    Muro.Manifest.load(dir)
  end

  defp gen(dir, args \\ []), do: in_dir(dir, fn -> Muro.CLI.Gen.run(args) end)
  defp check(dir, args), do: in_dir(dir, fn -> Muro.CLI.Check.run(args) end)
  defp in_dir(dir, fun), do: File.cd!(dir, fun)

  defp write(dir, rel, source) do
    path = Path.join(dir, rel)
    File.mkdir_p!(Path.dirname(path))
    File.write!(path, source)
    path
  end

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_refused_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
