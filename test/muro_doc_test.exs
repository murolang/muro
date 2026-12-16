defmodule Muro.DocTest do
  use ExUnit.Case, async: false

  alias Muro.{Ast, Check, Parser}
  alias Muro.Emit.FamilyOutline

  @moduletag timeout: 180_000

  @drained "no run started before the release is still open"
  @cleanup "the worker drops the old call"
  @publish "announce the release once every key has drained"

  test "a constructor and a once step keep one doc, and the kernel drops it" do
    assert {:ok, book} = Parser.parse(publish())
    step = data(book, "Step")

    assert Enum.map(step.ctors, &{&1.name, &1.doc}) == [
             {"drained", @drained},
             {"cleanup", @cleanup}
           ]

    assert hd(step.ctors).type == {:var, "Step"}

    family = Enum.find(book, &(&1.kind == :family))
    publish = Enum.find(family.rules, &(&1.ctor == "publish"))
    assert publish.doc == @publish
    assert publish.hold == {:once, %{until: "drained"}}

    plain = strip(publish())
    assert {:ok, bare} = Parser.parse(plain)
    refute bare_docs?(bare)
    # A doc moves the source span of the tokens after it. The terms do not.
    assert {:ok, db} = Ast.book_to_db(book)
    assert {:ok, bare_db} = Ast.book_to_db(bare)
    assert forget_span(db) == forget_span(bare_db)

    assert {:ok, view} = Muro.Family.view(book, "rollout")
    assert Enum.find(view.nodes, &(&1.ctor == "drained")).doc == @drained
    assert {:ok, bare_view} = Muro.Family.view(bare, "rollout")
    refute Enum.any?(bare_view.nodes, &Map.has_key?(&1, :doc))
  end

  test "doc stays an identifier except in a doc string position" do
    assert {:ok, [defn]} = Parser.parse("def doc : run Nat := 0\n")
    assert defn.name == "doc"

    assert {:ok, [box]} =
             Parser.parse("""
             data Box (doc : Type) : Type where
               packed : Box doc
             """)

    packed = hd(box.ctors)
    refute Map.has_key?(packed, :doc)
    assert packed.type == {:app, {:var, "Box"}, {:var, "doc"}}

    assert {:ok, [box]} =
             Parser.parse("""
             data Box (doc : Type) : Type where
               packed : Box (doc "hello")
             """)

    packed = hd(box.ctors)
    refute Map.has_key?(packed, :doc)

    assert packed.type ==
             {:app, {:var, "Box"}, {:app, {:var, "doc"}, {:slit, "hello"}}}

    assert {:ok, [step]} =
             Parser.parse("""
             data Step : Type where
               doc : Step doc "a constructor may be named doc"
             """)

    assert hd(step.ctors).name == "doc"
    assert hd(step.ctors).doc == "a constructor may be named doc"

    assert {:ok, [step]} =
             Parser.parse("""
             data Step : Type where
               front : Step doc -- kept
                 "hello"
               doc : Step
             """)

    assert Enum.map(step.ctors, &{&1.name, Map.get(&1, :doc)}) == [
             {"front", "hello"},
             {"doc", nil}
           ]
  end

  test "a second doc, a newline, and an interpolation are located" do
    ctor = """
    data Step : Type where
      front : Step doc "a" doc "b"
    """

    assert {:error, msg} = Parser.parse(ctor)
    assert String.starts_with?(msg, at(ctor, "doc \"b\""))
    assert msg =~ "a constructor has one doc"

    once = """
    data Step : Type where
      drained : Step
    family roll : slot per key of Step
      drained never held
      publish once doc "a" doc "b", held until drained resolved for every key
    """

    assert {:error, msg} = Parser.parse(once)
    assert String.starts_with?(msg, at(once, "doc \"b\""))
    assert msg =~ "a once step has one doc"

    broken = "data Step : Type where\n  front : Step doc \"hello\nworld\"\n"
    assert {:error, msg} = Parser.parse(broken)
    assert String.starts_with?(msg, at(broken, "\nworld"))
    assert msg =~ "a doc is one line"

    stepped = """
    data Step : Type where
      drained : Step
    family roll : slot per key of Step
      drained never held
      publish once doc "hello
    world", held until drained resolved for every key
    """

    assert {:error, msg} = Parser.parse(stepped)
    assert msg =~ "a doc is one line"
    assert String.starts_with?(msg, at(stepped, "\nworld"))

    interp = ~S"""
    data Step : Type where
      front : Step doc "hello #{name}"
    """

    assert {:error, msg} = Parser.parse(interp)
    assert String.starts_with?(msg, at(interp, "\#{"))
    assert msg =~ "a doc has no interpolation"

    once_interp = ~S"""
    data Step : Type where
      drained : Step
    family roll : slot per key of Step
      drained never held
      publish once doc "hello #{name}", held until drained resolved for every key
    """

    assert {:error, msg} = Parser.parse(once_interp)
    assert String.starts_with?(msg, at(once_interp, "\#{"))
    assert msg =~ "a doc has no interpolation"

    escaped = ~S"""
    data Step : Type where
      front : Step doc "hello\n"
    """

    assert {:error, msg} = Parser.parse(escaped)
    assert String.starts_with?(msg, at(escaped, "\\n"))
    assert msg =~ "a doc is one line"

    for spelling <- [
          "\\u{a}",
          "\\u{0a}",
          "\\u{000A}",
          "\\u{d}",
          "\\u{85}",
          "\\u{0085}",
          "\\u{2028}",
          "\\u{2029}"
        ] do
      src = "data Step : Type where\n  front : Step doc \"x" <> spelling <> "\"\n"
      assert {:error, msg} = Parser.parse(src)
      assert String.starts_with?(msg, at(src, spelling)), msg
      assert msg =~ "a doc is one line"
    end

    for cp <- [0x85, 0x2028, 0x2029] do
      raw = <<cp::utf8>>
      src = "data Step : Type where\n  front : Step doc \"x" <> raw <> "y\"\n"
      assert {:error, msg} = Parser.parse(src)
      assert String.starts_with?(msg, at(src, raw)), msg
      assert msg =~ "a doc is one line"
    end

    raw_cr = "data Step : Type where\n  front : Step doc \"x\ry\"\n"
    assert {:error, msg} = Parser.parse(raw_cr)
    assert String.starts_with?(msg, at(raw_cr, "\r")), msg
    assert msg =~ "a doc is one line"

    once_break =
      "data Step : Type where\n  drained : Step\nfamily roll : slot per key of Step\n  drained never held\n  publish once doc \"x\\u{a}\", held until drained resolved for every key\n"

    assert {:error, msg} = Parser.parse(once_break)
    assert String.starts_with?(msg, at(once_break, "\\u{a}"))
    assert msg =~ "a doc is one line"

    bare = """
    data Step : Type where
      drained : Step
    family roll : slot per key of Step
      drained never held
      publish once doc, held until drained resolved for every key
    """

    assert {:error, msg} = Parser.parse(bare)
    assert String.starts_with?(msg, at(bare, "doc,"))
    assert msg =~ "expected a string"
  end

  test "an empty doc, a quote, and a scalar are kept" do
    assert {:ok, [step]} =
             Parser.parse(~S"""
             data Step : Type where
               front : Step doc ""
               side : Step doc "say \"hi\""
               cafe : Step doc "caf\u{e9}"
               tab : Step doc "a\u{9}b"
               nul : Step doc "a\u{0}b"
             """)

    assert Enum.map(step.ctors, & &1.doc) == ["", "say \"hi\"", "café", "a\tb", "a\0b"]
  end

  test "a book with no doc has no doc key, and today's diagram is unchanged" do
    plain = """
    data Event : Type where
      init : Event
    family slots : wire per key of Event
      init never held
    """

    noted = """
    data Event : Type where
      init : Event doc "the first"
    family slots : wire per key of Event
      init never held
    """

    assert {:ok, bare} = Parser.parse(plain)
    assert {:ok, json} = FamilyOutline.json(bare)
    refute json =~ "\"doc\""

    assert json == """
           {
             "families": [
               {
                 "name": "slots",
                 "range": "meeting",
                 "subject": "wire",
                 "kind": "Event",
                 "constructors": [
                   "init"
                 ],
                 "rules": [
                   {
                     "constructor": "init",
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

    assert {:ok, diagram} = FamilyOutline.mermaid(bare)

    assert diagram == """
           flowchart LR
             init
           """

    assert {:ok, noted_book} = Parser.parse(noted)
    assert {:ok, noted_json} = FamilyOutline.json(noted_book)
    assert noted_json =~ "\"doc\": \"the first\""
    assert {:ok, noted_diagram} = FamilyOutline.mermaid(noted_book)

    assert noted_diagram == """
           flowchart LR
             init["init<br/>the first"]
           """

    publish = File.read!("examples/keyed-publish.muro")
    assert {:ok, plain_book} = Parser.parse(strip(publish))
    assert {:ok, plain_json} = FamilyOutline.json(plain_book)
    refute plain_json =~ "\"doc\""

    [family] = Jason.decode!(plain_json)["families"]

    assert Enum.find(family["rules"], &(&1["hold"] == "once")) == %{
             "constructor" => "publish",
             "hold" => "once",
             "while" => [],
             "until" => ["drained"],
             "node" => "once"
           }

    assert {:ok, plain_diagram} = FamilyOutline.mermaid(plain_book)

    assert plain_diagram == """
           flowchart LR
             publish(["publish"])
             publish -- until --> cleanup
             drained -- until --> publish
           """

    assert {:ok, noted_book} = Parser.parse(publish)
    assert {:ok, noted_diagram} = FamilyOutline.mermaid(noted_book)

    assert noted_diagram == """
           flowchart LR
             drained["drained<br/>#{@drained}"]
             cleanup["cleanup<br/>#{@cleanup}"]
             publish(["publish<br/>#{@publish}"])
             publish -- until --> cleanup
             drained -- until --> publish
           """

    quoted = ~S"""
    data Step : Type where
      drained : Step doc "say \"hi\" & <go>"
    family roll : slot per key of Step
      go once doc "a:b #x", held until drained resolved for every key
      drained never held
    """

    assert {:ok, book} = Parser.parse(quoted)
    assert {:ok, diagram} = FamilyOutline.mermaid(book)
    assert diagram =~ "drained[\"drained<br/>say #34;hi#34; #38; #60;go#62;\"]"
    assert diagram =~ "go([\"go<br/>a#58;b #35;x\"])"
  end

  test "the checker keeps doc failures beside a conversion error, in book order" do
    assert {:ok, book} =
             Parser.parse("doc missing \"x\"\ndef a : run Nat := 0\ndef a : run Nat := 1\n")

    assert {:failures, items} = Check.failure_report(Muro.Prelude.for_check(book))

    assert Enum.map(items, & &1.message) == [
             "1:1: doc missing: not a definition in scope",
             "2:1: duplicate name a",
             "3:1: duplicate name a"
           ]
  end

  test "a doc clause documents a name, and a constructor is not one" do
    assert {:ok, [%{name: "unit"}, %{kind: :doc, name: "unit", text: "kept"}]} =
             Parser.parse("def unit : run Nat := 0\ndoc unit \"kept\"\n")

    assert {:ok, book} = Parser.parse("def unit : run Nat := 0\ndoc unit \"kept\"\n")
    assert :ok = Check.check_sig(Muro.Prelude.for_check(book))

    assert {:ok, bare} = Parser.parse("def unit : run Nat := 0\n")
    assert {:ok, db} = Ast.book_to_db(book)
    assert {:ok, bare_db} = Ast.book_to_db(bare)
    assert forget_span(db) == forget_span(bare_db)

    assert {:ok, [session]} = Parser.parse("session box := send doc end\n")
    assert session.kind == :session

    color = "data Color : Type where\n  red : Color\ndoc red \"the warm one\"\n"
    assert {:ok, [data, clause]} = Parser.parse(color)
    assert data.kind == :data
    assert clause.kind == :doc
    assert clause.name == "red"
    assert {:ok, db} = Ast.book_to_db([data, clause])
    assert {:ok, bare_db} = Ast.book_to_db([data])
    assert forget_span(db) == forget_span(bare_db)

    assert {:failures, items} = Check.failure_report(Muro.Prelude.for_check([data, clause]))

    assert Enum.map(items, & &1.message) == [
             "3:1: doc red: not a definition in scope"
           ]

    assert {:error, msg} = Parser.parse(~S(doc unit "a\u{2028}b"))
    assert msg =~ "a doc is one line"
    assert {:error, msg} = Parser.parse(~S(doc unit "hello #{name}"))
    assert msg =~ "a doc has no interpolation"

    assert {:ok, [%{kind: :doc, text: "café"}]} = Parser.parse(~S(doc unit "caf\u{e9}"))
  end

  test "a doc clause is erased from the book every backend emits" do
    dir = Path.join(System.tmp_dir!(), "muro-doc-clause-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    path = Path.join(dir, "book.muro")
    on_exit(fn -> File.rm_rf(dir) end)

    noted_src = """
    def unit : run Nat := 0
    doc unit "a local definition"
    """

    plain_src = """
    def unit : run Nat := 0
    """

    File.write!(path, noted_src)
    assert {:ok, loaded} = Muro.Load.file(path)
    refute Enum.any?(loaded, &(Map.get(&1, :kind) == :doc))

    noted = shot(path, noted_src)
    plain = shot(path, plain_src)
    assert_same_code(noted, plain)
    refute code_text(noted) =~ "a local definition"
  end

  test "emitted code matches the same book without docs" do
    dir = Path.join(System.tmp_dir!(), "muro-doc-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    path = Path.join(dir, "book.muro")
    on_exit(fn -> File.rm_rf(dir) end)

    run = """
    data Color : Type where
      red : Color doc "the warm one"
      blue : Color
    def paint : run Color := red
    """

    noted = shot(path, run)
    plain = shot(path, strip(run))
    assert_same_code(noted, plain)
    refute code_text(noted) =~ "the warm one"

    publish = File.read!("examples/keyed-publish.muro")
    noted = shot(path, publish)
    plain = shot(path, strip(publish))
    assert noted.lines == plain.lines
    assert_same_code(Map.drop(noted, [:json, :mermaid]), Map.drop(plain, [:json, :mermaid]))
    assert noted.json != plain.json
    assert noted.mermaid != plain.mermaid
    refute code_text(noted) =~ @drained
  end

  # The four equation backends stamp the book sha256. That digest is the
  # source bytes, so a doc moves it. Everything else is the image.
  @stamped [:exunit, :pytest, :rust_test, :csharp]

  defp assert_same_code(left, right) do
    diffs =
      left
      |> Map.delete(:lines)
      |> Map.keys()
      |> Enum.sort()
      |> Enum.flat_map(fn key ->
        if scrub(key, left[key]) == scrub(key, right[key]) do
          []
        else
          [{key, clip(left[key]), clip(right[key])}]
        end
      end)

    assert diffs == []
  end

  defp scrub(key, value) when key in @stamped, do: stamp(value)
  defp scrub(_key, value), do: value

  defp stamp(x) when is_binary(x), do: String.replace(x, ~r/\b[0-9a-f]{64}\b/, "<book>")
  defp stamp(x) when is_list(x), do: Enum.map(x, &stamp/1)
  defp stamp(x) when is_map(x), do: Map.new(x, fn {k, v} -> {k, stamp(v)} end)

  defp stamp(x) when is_tuple(x),
    do: x |> Tuple.to_list() |> Enum.map(&stamp/1) |> List.to_tuple()

  defp stamp(x), do: x

  defp clip(x) do
    x |> inspect(limit: 8, printable_limit: 240) |> String.slice(0, 400)
  end

  defp code_text(shot) do
    shot |> Map.drop([:json, :mermaid, :lines]) |> inspect()
  end

  defp publish do
    """
    data Step : Type where
      drained : Step  doc "#{@drained}"
      cleanup : Step  doc "#{@cleanup}"
    family rollout : deploy per key of Step may revert
      drained never held
      cleanup held until publish resolved
      publish once doc "#{@publish}", held until drained resolved for every key
    """
  end

  defp strip(src), do: String.replace(src, ~r/ doc "[^"]*"/, "")

  defp data(book, name), do: Enum.find(book, &match?(%{kind: :data, name: ^name}, &1))

  defp forget_span(x) when is_map(x) do
    x
    |> Map.drop([:loc, :extent])
    |> Map.new(fn {k, v} -> {k, forget_span(v)} end)
  end

  defp forget_span({mode, name, _loc}) when mode in [:until, :while] and is_binary(name) do
    {mode, name}
  end

  defp forget_span(x) when is_tuple(x) do
    x |> Tuple.to_list() |> Enum.map(&forget_span/1) |> List.to_tuple()
  end

  defp forget_span(x) when is_list(x), do: Enum.map(x, &forget_span/1)
  defp forget_span(x), do: x

  defp bare_docs?(book) do
    Enum.any?(book, fn
      %{kind: :data, ctors: ctors} -> Enum.any?(ctors, &Map.has_key?(&1, :doc))
      %{kind: :family, rules: rules} -> Enum.any?(rules, &Map.has_key?(&1, :doc))
      _ -> false
    end)
  end

  defp at(src, needle) do
    {off, _} = :binary.match(src, needle)
    {line, col} = Muro.Print.offset_to_loc(src, off)
    "#{line}:#{col}: "
  end

  defp shot(path, src) do
    File.write!(path, src)

    case Muro.Load.file(path, []) do
      {:ok, book} ->
        Map.put(renders(path, book), :lines, Check.temporal_lines())

      {:error, msg} ->
        %{load: {:error, norm(msg)}}
    end
  end

  defp renders(path, book) do
    erased = {:ok, book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()}
    stem = Path.basename(path, ".muro")
    user = {:ok, book}

    %{
      elixir: attempt(fn -> elixir(erased, path) end),
      c: attempt(fn -> stem_render(&Muro.Emit.C.prepare/2, erased, stem) end),
      rust: attempt(fn -> stem_render(&Muro.Emit.Rust.render/2, erased, stem) end),
      zig: attempt(fn -> stem_render(&Muro.Emit.Zig.render/2, erased, stem) end),
      asm: attempt(fn -> stem_render(&Muro.Emit.Asm.render/2, erased, stem) end),
      js: attempt(fn -> js(erased, stem, path) end),
      go: attempt(fn -> go(erased, path) end),
      fsm: attempt(fn -> fsm(erased, path) end),
      otp: attempt(fn -> stem_render(&Muro.Emit.Otp.render/2, erased, stem) end),
      node: attempt(fn -> node(erased, stem) end),
      mbi: attempt(fn -> mbi(user) end),
      exunit: attempt(fn -> exunit(user, path) end),
      pytest: attempt(fn -> pytest(user, path) end),
      rust_test: attempt(fn -> rust_test(user, path) end),
      csharp: attempt(fn -> csharp(user, path) end),
      json: attempt(fn -> outline(erased, &FamilyOutline.json/1) end),
      mermaid: attempt(fn -> outline(erased, &FamilyOutline.mermaid/1) end)
    }
  end

  defp elixir({:ok, book}, path) do
    case Muro.Emit.refuse_elixir_may_fail(book, path) do
      :ok -> {:ok, Muro.Emit.emit_module(Muro.Emit.elixir_module(path), book, path: path)}
      other -> other
    end
  end

  defp stem_render(fun, {:ok, book}, stem) do
    case fun.(book, stem) do
      {:ok, header, source, _sigs} -> {:ok, header, source}
      other -> other
    end
  end

  defp js({:ok, book}, stem, path), do: Muro.Emit.JS.render(book, stem, path: path)
  defp go({:ok, book}, path), do: Muro.Emit.Go.render(book, path, [])
  defp fsm({:ok, book}, path), do: Muro.Emit.Fsm.render(book, path, Muro.Emit.fsm_module(path))
  defp node({:ok, book}, stem), do: Muro.Emit.Node.render(book, stem, :a)
  defp mbi({:ok, book}), do: Muro.Emit.Mbi.render(Muro.Prelude.for_emit(book))

  defp exunit({:ok, book}, path) do
    Muro.Emit.ExUnitSuite.render(path, Muro.Emit.exunit_module(path), Muro.Grade.erase_book(book))
  end

  defp pytest({:ok, book}, path), do: Muro.Emit.Pytest.render(path, book, [])
  defp rust_test({:ok, book}, path), do: Muro.Emit.RustTest.render(path, book, [])
  defp csharp({:ok, book}, path), do: Muro.Emit.CSharpTest.render(path, book, [])
  defp outline({:ok, book}, fun), do: fun.(book)

  defp attempt(fun) do
    try do
      norm(fun.())
    rescue
      e -> norm({:raise, e.__struct__, Exception.message(e)})
    catch
      kind, reason -> norm({:catch, kind, Exception.format(kind, reason, [])})
    end
  end

  defp norm(x) when is_binary(x) do
    cwd = File.cwd!()

    x
    |> String.replace(Path.expand(cwd), "")
    |> String.replace(cwd, "")
  end

  defp norm(x) when is_list(x), do: Enum.map(x, &norm/1)
  defp norm(x) when is_map(x), do: Map.new(x, fn {k, v} -> {norm(k), norm(v)} end)
  defp norm(x) when is_tuple(x), do: x |> Tuple.to_list() |> Enum.map(&norm/1) |> List.to_tuple()
  defp norm(x), do: x

  @what_is_start "<!-- muro:what-is:start -->"
  @what_is_end "<!-- muro:what-is:end -->"
  @what_is_paths ["README.md", "llms.txt", "AGENTS.md", "manual/index.md"]

  test "the what-is paragraph is the same on the four front pages" do
    copies = Enum.map(@what_is_paths, &what_is/1)
    assert Enum.uniq(copies) == [hd(copies)]

    assert hd(copies) =~
             "Muro is a programming language for programs that come with proofs."

    for path <- @what_is_paths do
      text = File.read!(path)
      assert length(String.split(text, @what_is_start)) == 2, path
      assert length(String.split(text, @what_is_end)) == 2, path
    end
  end

  test "front pages name the mix.exs version" do
    version = mix_version()

    for path <-
          [
            "README.md",
            "llms.txt",
            "AGENTS.md",
            "manual/for-agents.md",
            "manual/binary.md",
            "manual/start.md",
            "manual/machine.md",
            "manual/rust-test.md",
            "manual/csharp-test.md",
            "manual/fsharp-test.md",
            "manual/go.md",
            "manual/pytest.md"
          ] do
      assert File.read!(path) =~ version, path
    end

    refute File.read!("manual/start.md") =~ "0.20.17"
  end

  test "llms.txt links every manual page" do
    llms = File.read!("llms.txt")
    manifest = File.read!("manual/manifest.yml")
    slugs = Regex.scan(~r/slug: ([A-Za-z0-9-]+)/, manifest) |> Enum.map(fn [_, slug] -> slug end)

    assert "proofs" in slugs
    assert llms =~ "https://muro-lang.dev/docs)"
    assert llms =~ "mix muro.synth"
    assert File.exists?("manual/proofs.md")

    for slug <- slugs, slug != "index" do
      assert llms =~ "https://muro-lang.dev/docs/#{slug}", slug
    end
  end

  test "every manifest page names a section" do
    text = File.read!("manual/manifest.yml")
    blocks = text |> String.split("\n  - file:") |> tl()
    assert blocks != []

    for block <- blocks do
      assert block =~ ~r/section: /
    end

    sections =
      Regex.scan(~r/section: (.+)/, text)
      |> Enum.map(fn [_, name] -> String.trim(name) end)

    assert Enum.uniq(sections) == [
             "Start",
             "Language",
             "Protocols",
             "Backends",
             "Tools",
             "How we know"
           ]

    assert length(sections) == length(Regex.scan(~r/slug: /, text))
  end

  test "public pages link muro_plug under murolang" do
    for path <- ["README.md", "llms.txt"] do
      text = File.read!(path)
      assert text =~ "https://github.com/murolang/muro_plug", path
      refute text =~ "doctorcorral/muro_plug", path
    end
  end

  test "public pages link muro-http under murolang" do
    for path <- ["README.md", "llms.txt"] do
      text = File.read!(path)
      assert text =~ "https://github.com/murolang/muro-http", path
      refute text =~ "doctorcorral/muro-http", path
    end
  end

  defp what_is(path) do
    text = File.read!(path)
    [_, rest] = String.split(text, @what_is_start, parts: 2)
    [body, _] = String.split(rest, @what_is_end, parts: 2)

    body
    |> String.split("\n")
    |> Enum.map(&String.trim/1)
    |> Enum.map(&String.trim_leading(&1, "> "))
    |> Enum.reject(&(&1 == ""))
    |> Enum.join(" ")
    |> String.trim()
  end

  defp mix_version do
    [_, version] = Regex.run(~r/version: "([^"]+)"/, File.read!("mix.exs"))
    version
  end
end
