defmodule Muro.Gen do
  @moduledoc """
  Write the modules named by a `Muro.Manifest` and compare them to
  what the books emit.

  Each target starts with two comment lines, and one more line per
  package the book loaded, except an `:mbi` image, which is written
  without that header, and a `:family_json` file, which is valid JSON.
  That file's provenance is a top-level `generated_by` object: the
  Muro version, the book, the book sha256, the body sha256, the
  do-not-edit note, and, when the book loaded packages, `conforms`.
  The body hash is the sha256 of the outline `json/1` returns,
  including its trailing newline, before `generated_by` is inserted.
  The first comment line names the running Muro version,
  the book path relative to the project root (`/` separators), the
  book sha256, and the body sha256. Each package line is
  `# Conforms to <name> <version> (sha256 <hash>).`. The next line
  says to change the `.muro` file and run `mix muro.gen` (kept fixed
  for header compatibility across `muro.exs` and `muro.toml` projects;
  projects using the standalone binary run `muro gen`). A book
  that imports no package keeps the two lines and nothing between
  them. The body is everything after the "Do not edit" line. The
  body hash is the sha256 of that body, including its single
  trailing newline.

  The book hash is the lowercase hex sha256 of one concatenation.
  The files are the book and every file it imports, directly or
  through another import, including `pkg:` imports under
  `muro_deps/` and `std:` books. Each path is included once; a cycle
  includes each file once. A file that does not parse contributes its
  own bytes and no further imports. A missing import is omitted. The
  prelude is not part of the hash, and neither is `muro.lock`: the
  version pin covers the checker, the emitter, the prelude, and the
  standard library, and the conforms line covers the package version. A
  `std:` book is still hashed, under `std/<file>`, so the hash does
  not depend on where the compiler is installed and changes when that
  book changes. Paths are relative to the project root, with `/`
  separators, sorted lexicographically. An import outside the project
  is a `..` path from that root. A package file is
  `muro_deps/<name>/<path>`. Each file contributes its relative
  path, a zero byte, its bytes, and a zero byte.

  Each book is loaded and type-checked once. Every target of that
  book is emitted from that copy, including the `.c` and the `.h` of
  one C target, the `.mjs`, the `.d.ts`, and the `.d.mts` of one
  JavaScript target, and the `.py` and the `.pyi` of one Python target.
  An `:elixir` entry emits with `Muro.Emit.emit_module/2`.
  An `:exunit` entry emits with `Muro.Emit.ExUnitSuite.render/4`.
  A `:pytest` entry emits with `Muro.Emit.Pytest.render/3`. A book
  with a session, a choreography, or a keyed family also carries the
  order checker and one order test per protocol in that file.
  `checker` on that entry writes the checker to its own file, which
  imports only the standard library, and the test file imports it.
  `check/4` compares both files. Without `checker`, the checker stays
  in the test file.
  A `:rust_test` entry emits with `Muro.Emit.RustTest.render/3`.
  A `:csharp_test` entry emits with `Muro.Emit.CSharpTest.render/3`.
  A `:fsharp_test` entry emits with `Muro.Emit.FSharpTest.render/3`.
  A `:family_json`
  entry emits with `Muro.Emit.FamilyOutline.json/1`. A `:mermaid`
  entry emits with `Muro.Emit.FamilyOutline.mermaid/1`. A `:c` entry calls
  `Muro.Emit.C.prepare/2` and writes the `.c` target and the `.h`
  beside it. A `:rust` entry calls `Muro.Emit.Rust.render/3`, with the
  entry's `runtime:` path when it has one. A `:rust_runtime` entry writes
  `Muro.Emit.Rust.runtime_source/0`. A `:rattle` entry calls
  `Muro.Emit.Rattle.render/3`, with the entry's `runtime:` path when it
  has one, and `:rattle_runtime` writes
  `Muro.Emit.Rattle.runtime_source/0`. A
  `:zig` entry calls `Muro.Emit.Zig.render/2`. An `:asm` entry calls
  `Muro.Emit.Asm.render/2`. A `:js` entry calls `Muro.Emit.JS.render/3`
  and writes the `.mjs` target, the `.d.ts`, and the `.d.mts` beside it. A `:python`
  entry calls `Muro.Emit.Python.render/3` and writes a `.py` target and a `.pyi`
  stub beside it. The path is the
  one in the manifest. A pytest entry for that book imports `Muro.Emit.Python.module_name/1`
  of the book stem when `impl:` is omitted. A `:go`
  entry calls `Muro.Emit.Go.render/3` and writes a `.go` target. A `:v`
  entry calls `Muro.Emit.V.render/3` and writes a `.v` target. A `:cobol`
  entry calls `Muro.Emit.Cobol.render/3` and writes a `.cob` target. An `:otp`
  entry calls `Muro.Emit.Otp.render/2` and writes a `.ex` target,
  formatted like an Elixir module. An `:mbi` entry calls
  `Muro.Emit.Mbi.render/1` and writes a `.mbi` image without a gen
  header; `check/3` compares the image bytes. The stem passed to those emitters is the
  book basename.
  The Elixir bytes are formatted with the project's `.formatter.exs`
  when that file exists (`Mix.Tasks.Format.formatter_for_file/2`),
  and with `Code.format_string!/2` otherwise. With no Mix project
  loaded (the executable), `import_deps` is read from `deps/<name>`
  and plugins from `_build/<env>/lib/*/ebin`, the files Mix reads.
  `.ex` and `.exs` are formatted even when the formatter inputs do not list the file. The
  header is comments, so formatting does not rewrite it. `:c`,
  `:rust`, `:rust_runtime`, `:rattle`, `:rattle_runtime`, `:zig`, `:asm`, `:js`, `:python`, `:go`, `:v`, `:cobol`, `:pytest`, `:rust_test`, `:csharp_test`,
  `:fsharp_test`, `:family_json`, `:mermaid`, and `:mbi` are not formatted.
  The body hash is the emitter's text. There is no timestamp and no
  absolute path.

  The header comment is `#` for Elixir, Python, and pytest, `//` for C, Rust, Rattle, Zig, JavaScript, Go, V,
  a Rust test file, a C# test file, an F# test file,
  the C header, and the declaration files, `*>` for COBOL, `%%` for a Mermaid file, and `@` for Cortex-M assembly.
  A family JSON file has no comment header. The words of the comment
  lines are the same.

  An ExUnit entry's body lists skipped equations in a comment. A
  pytest entry lists each skip as a `pytest.mark.skip` test. A Rust
  test entry lists each skip as a `#[ignore]` test. A C# test entry
  lists each skip as a `[Fact]` with `Skip` set. An F# test entry
  lists each skip as a `[<Fact>]` with `Skip` set. That
  text is part of the body hash. `generate/3` prints one `skipped`
  line per skip after the target's `written` or `unchanged` line.
  `check/3` does not print skips; a change to the skipped set
  changes the book, so the target is stale.

  When a committed Elixir or ExUnit target's header names a
  Muro older than `Muro.Emit.elixir_spelling/0`, `generate/3` prints
  `host names changed: old → new` under `written`, and `check/3`
  lists those names. That is the 0.20.4 `muro__` spelling of a
  hyphenated run becoming the fold.
  """

  @first ~r/\A(# |\/\/ |\*> |@ |%% |% )Generated by Muro (\S+) from (.+) \(book sha256 ([0-9a-f]{64}), body sha256 ([0-9a-f]{64})\)\.\z/
  @do_not "Do not edit; change the .muro file and run mix muro.gen."

  @doc """
  The two header lines, including the newline after the second line.

  `prefix` is `# ` (the default), `// `, `*> `, `%% `, or `@ `.
  """
  def header(version, book, book_hash, body_hash, lines \\ [], prefix \\ "# ")
      when is_binary(version) and is_binary(book) and is_binary(book_hash) and
             is_binary(body_hash) and is_list(lines) and is_binary(prefix) do
    first =
      "#{prefix}Generated by Muro #{version} from #{book} (book sha256 #{book_hash}, body sha256 #{body_hash}).\n"

    middle =
      Enum.map_join(lines, fn
        "conforms to " <> rest -> "#{prefix}Conforms to " <> rest <> ".\n"
      end)

    first <> middle <> prefix <> @do_not <> "\n"
  end

  @doc """
  `{:ok, header}` when `content` starts with `header/4` or `header/5`.
  `:error` when the header is missing or altered. `header.body` is
  every byte after the "Do not edit" line. `header.conforms` is the
  package lines between the first line and that one.
  """
  def parse_header(content) when is_binary(content) do
    with {:ok, prefix, version, book, book_hash, body_hash, rest} <- take_first(content),
         {:ok, conforms, rest} <- take_conforms(rest, [], prefix),
         {:ok, body} <- take_do_not(rest, prefix) do
      {:ok,
       %{
         version: version,
         book: book,
         book_hash: book_hash,
         body_hash: body_hash,
         conforms: conforms,
         body: body,
         prefix: prefix
       }}
    else
      _other -> :error
    end
  end

  defp take_first(content) do
    case split_line(content) do
      {line, rest} ->
        case Regex.run(@first, line) do
          [_, prefix, version, book, book_hash, body_hash] ->
            {:ok, prefix, version, book, book_hash, body_hash, rest}

          _other ->
            :error
        end

      :error ->
        :error
    end
  end

  defp take_conforms(rest, acc, prefix) do
    case split_line(rest) do
      {line, more} ->
        needle = prefix <> "Conforms to "

        if String.starts_with?(line, needle) do
          case Regex.run(
                 ~r/\A(\S+) (\S+) \(sha256 ([0-9a-f]{64})\)\.\z/,
                 String.replace_prefix(line, needle, "")
               ) do
            [_, package, version, sha] ->
              row = %{package: package, version: version, sha256: sha}
              take_conforms(more, acc ++ [row], prefix)

            _other ->
              {:ok, acc, rest}
          end
        else
          {:ok, acc, rest}
        end

      :error ->
        {:ok, acc, rest}
    end
  end

  defp take_do_not(rest, prefix) do
    expect = prefix <> @do_not

    case split_line(rest) do
      {line, body} when line == expect -> {:ok, body}
      _other -> :error
    end
  end

  defp split_line(content) do
    case :binary.split(content, "\n") do
      [line, rest] -> {line, rest}
      _other -> :error
    end
  end

  @doc "Lowercase hex sha256 of a target body."
  def body_hash(body) when is_binary(body), do: Muro.Hash.sha256(body)

  @doc """
  Lowercase hex sha256 of the book at `book_rel` and the files it
  imports. See the module docs for the byte layout.
  """
  def book_hash(root, book_rel) when is_binary(root) and is_binary(book_rel) do
    root = Path.expand(root)
    absolute = Path.expand(book_rel, root)

    absolute
    |> files_under(root)
    |> Enum.map(&hash_entry(&1, root))
    |> Muro.Hash.files()
  end

  # A library id is not on disk. Its hash path is `std/<file>`.
  defp hash_entry("std:" <> name, _root) do
    {:ok, bytes} = Muro.Std.source(name)
    {"std/" <> name, bytes}
  end

  defp hash_entry("core-erlang:" <> name, _root) do
    {:ok, bytes} = Muro.CoreErlang.source(name)
    {"core-erlang/" <> name, bytes}
  end

  defp hash_entry(file, root) do
    {relative_slash(root, file), File.read!(file)}
  end

  @doc """
  Absolute paths of the book and every file it imports. Each path
  appears once. Discovery order, not the hash order. `pkg:` imports
  are resolved from the nearest ancestor that contains `muro.exs` or
  `mix.exs`.
  """
  def book_files(path) when is_binary(path) do
    path = Path.expand(path)
    files_under(path, Muro.Manifest.find_root(path))
  end

  defp files_under(path, root) do
    {files, _seen} = walk(path, MapSet.new(), [], root)
    Enum.reverse(files)
  end

  @doc """
  Check every book once, then write every target from that copy.

  `{:ok, lines}` is one `written` or `unchanged` line per target,
  followed by that target's `conforms to` lines indented by two
  spaces. An ExUnit, pytest, Rust test, C# test, or F# test target then
  adds one `skipped` line per skipped equation. An unchanged target is not
  opened for writing. A `refused` entry that fails as required adds
  one `refused as expected` line after those, and writes nothing.
  `{:error, message}` means at least one book failed; nothing was
  written.

  `opts` accepts `skip_check: true`. The module books are still
  loaded, and the type checker is not run on them. The caller has
  already checked. The default runs the checker. A book that does
  not parse still fails. A `refused` entry is still checked: that
  check is the result of the entry.
  """
  def generate(%Muro.Manifest{} = manifest, root, version, opts \\ [])
      when is_binary(root) and is_binary(version) and is_list(opts) do
    root = Path.expand(root)
    cache = load_cache(manifest, root, opts)
    {refused_lines, refused_problems} = judge_refused(manifest, root)
    problems = failing_books(manifest, cache) ++ refused_problems

    if problems != [] do
      {:error, Enum.join(problems, "\n") <> "\nmuro.gen wrote nothing"}
    else
      case render_all(manifest, root, version, cache) do
        {:ok, files} ->
          {:ok, Enum.flat_map(files, &write_target(root, &1)) ++ refused_lines}

        {:error, message} ->
          {:error, message <> "\nmuro.gen wrote nothing"}
      end
    end
  end

  @doc """
  Compare every target to its book. Writes nothing.

  `:ok` when every book checks, every target is the bytes `generate/4`
  would leave in place, and the manifest has no `refused` entry.
  `{:ok, lines}` is one `refused as expected` line per such entry,
  when every target matches. Each module book is type-checked once.
  `{:error, message}` lists every problem.

  `skip_check: true` still compares bytes and does not type-check the
  module books. A `refused` entry is still checked. The default
  type-checks.
  """
  def check(%Muro.Manifest{} = manifest, root, version, opts \\ [])
      when is_binary(root) and is_binary(version) and is_list(opts) do
    root = Path.expand(root)
    cache = load_cache(manifest, root, opts)
    {refused_lines, refused_problems} = judge_refused(manifest, root)

    problems =
      Enum.flat_map(manifest.modules, fn entry ->
        problems_for(entry, root, version, manifest.fuel, cache)
      end) ++ refused_problems

    cond do
      problems != [] -> {:error, Enum.join(problems, "\n")}
      refused_lines == [] -> :ok
      true -> {:ok, refused_lines}
    end
  end

  # Checked even when `--skip-check` is set. The check is what the
  # entry asks for, and nothing is emitted from it.
  defp judge_refused(manifest, root) do
    manifest.refused
    |> Enum.with_index(1)
    |> Enum.reduce({[], []}, fn {entry, index}, {lines, problems} ->
      label = "refused entry #{index} (#{entry.book})"

      result =
        Muro.Refused.judge(Path.expand(entry.book, root), entry.breaks,
          fuel: manifest.fuel,
          root: root,
          against: against_path(root, entry.against),
          against_name: entry.against,
          book_name: entry.book,
          label: label
        )

      case result do
        {:ok, line} -> {lines ++ [line], problems}
        {:error, message} -> {lines, problems ++ [message]}
      end
    end)
  end

  defp against_path(_root, nil), do: nil
  defp against_path(root, rel), do: Path.expand(rel, root)

  # One load per book. A book with a target other than exunit, pytest,
  # rust-test, csharp-test, or fsharp-test is loaded closed. That copy is reused for a suite target
  # of the same book when the closed load succeeds. A suite-only book is
  # loaded with `params: :open`, which is the check those backends already
  # used. A
  # closed failure is loaded open only when a suite target still needs a
  # book, so a param library keeps its assumption check and the other
  # targets keep the closed error.
  defp load_cache(manifest, root, opts) do
    skip? = Keyword.get(opts, :skip_check, false)

    manifest.modules
    |> Enum.map(& &1.book)
    |> Enum.uniq()
    |> Map.new(fn book_rel ->
      {book_rel, load_one(manifest, root, book_rel, skip?)}
    end)
  end

  defp load_one(manifest, root, book_rel, skip?) do
    entries = Enum.filter(manifest.modules, &(&1.book == book_rel))
    path = Muro.Manifest.book_path(root, hd(entries))
    suite? = Enum.any?(entries, &suite_kind?(&1))
    closed? = Enum.any?(entries, &(not suite_kind?(&1)))
    validated_core? = Enum.any?(entries, &(&1.kind == :core and Map.get(&1, :validate, false)))
    skip_book? = skip? and not validated_core?
    base = [fuel: manifest.fuel, root: root]
    base = if skip_book?, do: Keyword.put(base, :check, false), else: base

    closed =
      if closed? do
        Muro.Load.open(path, base)
      else
        :untried
      end

    open =
      if suite? and not match?({:ok, _, _}, closed) do
        Muro.Load.open(path, Keyword.put(base, :params, :open))
      else
        :untried
      end

    %{closed: closed, open: open}
  end

  defp book_for(entry, cache) do
    %{closed: closed, open: open} = Map.fetch!(cache, entry.book)

    if suite_kind?(entry) do
      case closed do
        {:ok, _, _} = ok ->
          ok

        _other ->
          case open do
            :untried -> closed
            result -> result
          end
      end
    else
      closed
    end
  end

  defp failing_books(manifest, cache) do
    Enum.flat_map(manifest.modules, fn entry ->
      case book_for(entry, cache) do
        {:ok, _book, _lines} -> []
        {:error, message} -> [does_not_check(entry, message)]
      end
    end)
  end

  defp render_all(manifest, root, version, cache) do
    Enum.reduce_while(manifest.modules, {:ok, []}, fn entry, {:ok, acc} ->
      {:ok, loaded, lines} = book_for(entry, cache)

      case render(root, entry, version, manifest.fuel, loaded, lines) do
        {:ok, contents, notes} -> {:cont, {:ok, acc ++ [{entry, contents, notes}]}}
        {:error, message} -> {:halt, {:error, backend_refused(entry, message)}}
      end
    end)
  end

  defp render(root, entry, version, fuel, loaded, lines) do
    case Map.get(entry, :kind, :elixir) do
      kind
      when kind in [
             :c,
             :rust,
             :rust_runtime,
             :rattle,
             :rattle_runtime,
             :zig,
             :asm,
             :js,
             :python,
             :go,
             :v,
             :cobol
           ] ->
        render_native(root, entry, version, loaded, lines, kind)

      :mbi ->
        render_mbi(root, entry, loaded)

      :core ->
        render_core(root, entry, version, fuel, loaded, lines)

      :pytest ->
        render_pytest(root, entry, version, fuel, loaded, lines)

      :rust_test ->
        render_rust_test(root, entry, version, fuel, loaded, lines)

      :csharp_test ->
        render_csharp_test(root, entry, version, fuel, loaded, lines)

      :fsharp_test ->
        render_fsharp_test(root, entry, version, fuel, loaded, lines)

      :family_json ->
        render_family_json(root, entry, version, fuel, loaded, lines)

      :mermaid ->
        render_text(root, entry, version, fuel, loaded, lines, "%% ")

      _kind ->
        render_elixir(root, entry, version, fuel, loaded, lines)
    end
  end

  defp render_rust_test(root, entry, version, fuel, loaded, lines) do
    render_text(root, entry, version, fuel, loaded, lines, "// ")
  end

  defp render_csharp_test(root, entry, version, fuel, loaded, lines) do
    render_text(root, entry, version, fuel, loaded, lines, "// ")
  end

  defp render_fsharp_test(root, entry, version, fuel, loaded, lines) do
    render_text(root, entry, version, fuel, loaded, lines, "// ")
  end

  defp render_text(root, entry, version, fuel, loaded, lines, prefix) do
    with {:ok, source, skips} <- emit_loaded(root, entry, fuel, loaded) do
      body = ensure_newline(source)

      file =
        header(version, entry.book, book_hash(root, entry.book), body_hash(body), lines, prefix) <>
          body

      if coherent?(file, root, entry, version, lines) do
        {:ok, [%{rel: entry.target, contents: file}], {lines, skips}}
      else
        {:error, "generated header does not describe #{entry.target}"}
      end
    end
  end

  # A comment header would make the file invalid JSON, and a body hash of
  # the whole file would include the hash it records. The hashed body is
  # the outline. `generated_by` is the first key. `parse_header/1` does
  # not read that object: `--check` compares the file bytes.
  defp render_family_json(root, entry, version, fuel, loaded, lines) do
    with {:ok, source, skips} <- emit_loaded(root, entry, fuel, loaded) do
      outline = ensure_newline(source)
      book_sha = book_hash(root, entry.book)
      body_sha = body_hash(outline)

      file = wrap_family_json(outline, version, entry.book, book_sha, body_sha, lines)

      if family_json_coherent?(file, outline, version, entry.book, book_sha, body_sha, lines) do
        {:ok, [%{rel: entry.target, contents: file}], {lines, skips}}
      else
        {:error, "generated header does not describe #{entry.target}"}
      end
    end
  end

  defp family_json_coherent?(file, outline, version, book, book_sha, body_sha, lines) do
    file == wrap_family_json(outline, version, book, book_sha, body_sha, lines) and
      String.starts_with?(outline, "{\n") and String.ends_with?(file, "\n") and
      body_hash(outline) == body_sha
  end

  defp wrap_family_json(outline, version, book, book_sha, body_sha, lines) do
    "{\n" <> rest = outline
    "{\n" <> generated_by_block(version, book, book_sha, body_sha, lines) <> ",\n" <> rest
  end

  defp generated_by_block(version, book, book_sha, body_sha, lines) do
    rows =
      [
        {"muro", version},
        {"book", book},
        {"book_sha256", book_sha},
        {"body_sha256", body_sha}
      ] ++ conforms_pair(lines) ++ [{"note", @do_not}]

    inner =
      Enum.map_join(rows, ",\n", fn
        {:conforms, items} ->
          encoded =
            Enum.map_join(items, ",\n", fn item ->
              "      {\"package\": #{json_quote(item.package)}, \"version\": #{json_quote(item.version)}, \"sha256\": #{json_quote(item.sha256)}}"
            end)

          "    \"conforms\": [\n" <> encoded <> "\n    ]"

        {key, value} ->
          "    #{json_quote(key)}: #{json_quote(value)}"
      end)

    "  \"generated_by\": {\n" <> inner <> "\n  }"
  end

  defp conforms_pair(lines) do
    items =
      Enum.flat_map(lines, fn
        "conforms to " <> rest ->
          case Regex.run(~r/\A(\S+) (\S+) \(sha256 ([0-9a-f]{64})\)\z/, rest) do
            [_, package, version, sha] ->
              [%{package: package, version: version, sha256: sha}]

            _other ->
              []
          end

        _other ->
          []
      end)

    if items == [], do: [], else: [{:conforms, items}]
  end

  defp json_quote(text) when is_binary(text) do
    body =
      text
      |> String.replace("\\", "\\\\")
      |> String.replace("\"", "\\\"")
      |> String.replace("\n", "\\n")
      |> String.replace("\r", "\\r")
      |> String.replace("\t", "\\t")

    "\"" <> body <> "\""
  end

  defp render_pytest(root, entry, version, fuel, loaded, lines) do
    path = Muro.Manifest.book_path(root, entry)
    checker = Map.get(entry, :checker)

    import =
      if is_binary(checker) do
        Muro.Emit.Pytest.checker_import(entry.target, checker)
      else
        :omit
      end

    case import do
      {:error, detail} ->
        {:error, "checker #{checker} is not a Python module (#{detail})"}

      other ->
        opts = pytest_opts(root, entry, fuel)

        opts =
          case other do
            :omit -> opts
            {:ok, stmt} -> Keyword.put(opts, :checker_import, stmt)
          end

        case Muro.Emit.Pytest.render(path, Muro.Grade.erase_book(loaded), opts) do
          {:ok, %{source: source, skips: skips, order: order, checker: runtime}} ->
            assemble_pytest(root, entry, version, lines, checker, source, skips, order, runtime)

          {:error, message} ->
            {:error, message}
        end
    end
  end

  defp pytest_opts(root, entry, fuel) do
    opts = [
      fuel: fuel,
      root: root,
      book: entry.book,
      imports: Map.get(entry, :imports, false)
    ]

    case Map.get(entry, :impl) do
      nil -> opts
      impl -> Keyword.put(opts, :impl, impl)
    end
  end

  defp assemble_pytest(root, entry, version, lines, checker, source, skips, order, runtime) do
    cond do
      not is_binary(checker) ->
        wrap_py(root, entry, version, lines, [{entry.target, source}], skips)

      order == :emitted and is_binary(runtime) ->
        wrap_py(root, entry, version, lines, [{entry.target, source}, {checker, runtime}], skips)

      match?({:skipped, _}, order) ->
        {:skipped, message} = order
        {:error, "checker #{checker} was not emitted: #{message}"}

      true ->
        {:error,
         "checker #{checker} was not emitted: #{entry.book} has no session, choreography, or keyed family"}
    end
  end

  defp wrap_py(root, entry, version, lines, parts, skips) do
    book_sha = book_hash(root, entry.book)

    files =
      Enum.map(parts, fn {rel, body} ->
        body = ensure_newline(body)

        %{
          rel: rel,
          contents: header(version, entry.book, book_sha, body_hash(body), lines) <> body
        }
      end)

    if Enum.all?(files, &coherent?(&1.contents, root, entry, version, lines)) do
      {:ok, files, {lines, skips}}
    else
      {:error, "generated header does not describe #{entry.target}"}
    end
  end

  defp render_elixir(root, entry, version, fuel, loaded, lines) do
    with {:ok, source, skips} <- emit_loaded(root, entry, fuel, loaded) do
      file = settle(root, entry, version, format_elixir(source, entry.target, root), 3, lines)

      if coherent?(file, root, entry, version, lines) do
        {:ok, [%{rel: entry.target, contents: file}], {lines, skips}}
      else
        {:error, "generated header does not describe #{entry.target}"}
      end
    end
  end

  # An .mbi image has no gen header. muro-beam reads the file as
  # written by Emit.Mbi. A header would be a different image.
  defp render_mbi(_root, entry, loaded) do
    book = Muro.Prelude.for_emit(loaded)

    case Muro.Emit.Mbi.render(book) do
      {:ok, image, ""} ->
        {:ok, [%{rel: entry.target, contents: image}], {[], []}}

      {:ok, _image, refused} ->
        {:error, refused}

      {:error, message} ->
        {:error, message}
    end
  end

  defp render_core(root, entry, version, fuel, loaded, lines) do
    mod_name =
      case Map.get(entry, :module) do
        nil -> Path.basename(entry.target, ".core")
        alias_atom when is_atom(alias_atom) -> Atom.to_string(alias_atom)
      end

    with {:ok, rendered} <- Muro.Emit.Core.render(loaded, mod_name) do
      body = ensure_newline(rendered.source)
      book_sha = book_hash(root, entry.book)
      core_file = header(version, entry.book, book_sha, body_hash(body), lines, "% ") <> body

      if coherent?(core_file, root, entry, version, lines) do
        if Map.get(entry, :validate, false) do
          book_abs = Muro.Manifest.book_path(root, entry)
          core_abs = Muro.Manifest.target_path(root, entry)
          cert_rel = entry.target <> ".cert.muro"

          case Muro.Emit.Core.Cert.build_and_verify(book_abs, core_abs, core_file,
                 fuel: fuel,
                 root: root,
                 version: version,
                 raw_book: loaded
               ) do
            {:ok, cert_file, _coverage} ->
              {:ok,
               [
                 %{rel: entry.target, contents: core_file},
                 %{rel: cert_rel, contents: cert_file}
               ], {lines, []}}

            {:error, message} ->
              {:error, message}
          end
        else
          {:ok, [%{rel: entry.target, contents: core_file}], {lines, []}}
        end
      else
        {:error, "generated header does not describe #{entry.target}"}
      end
    end
  end

  defp render_native(root, entry, version, loaded, lines, kind) do
    stem = Path.basename(entry.book, ".muro")
    prefix = comment_prefix(kind)
    book = Muro.Prelude.for_emit(loaded)

    with {:ok, parts} <- native_parts(entry, kind, book, stem, root) do
      book_sha = book_hash(root, entry.book)

      files =
        Enum.map(parts, fn {rel, body} ->
          body = ensure_newline(body)

          %{
            rel: rel,
            contents:
              header(version, entry.book, book_sha, body_hash(body), lines, prefix) <> body
          }
        end)

      if Enum.all?(files, &coherent?(&1.contents, root, entry, version, lines)) do
        {:ok, files, {lines, []}}
      else
        {:error, "generated header does not describe #{entry.target}"}
      end
    end
  end

  defp entry_c_prefix(entry), do: Map.get(entry, :c_prefix) || ""

  defp native_parts(entry, :c, book, _stem, _root) do
    # The header is named from the target (`src/rounding.c` writes
    # `rounding.h`). The book's stem would include a different file.
    stem = entry.target |> Path.rootname() |> Path.basename()

    case Muro.Emit.C.prepare(book, stem, path: entry.book, c_prefix: entry_c_prefix(entry)) do
      {:ok, header, source, _sigs} ->
        {:ok, [{entry.target, source}, {header_rel(entry.target), header}]}

      {:error, _} = err ->
        err
    end
  end

  defp native_parts(entry, :rust, book, stem, _root) do
    case Muro.Emit.Rust.render(book, stem, runtime: Map.get(entry, :runtime)) do
      {:ok, source} -> {:ok, [{entry.target, source}]}
      {:error, _} = err -> err
    end
  end

  # The runtime module is the same for every book. The entry's book is in
  # the header, so the module goes stale with it like any other target.
  defp native_parts(entry, :rust_runtime, _book, _stem, _root) do
    {:ok, [{entry.target, Muro.Emit.Rust.runtime_source()}]}
  end

  defp native_parts(entry, :rattle, book, stem, _root) do
    case Muro.Emit.Rattle.render(book, stem, runtime: Map.get(entry, :runtime)) do
      {:ok, source} -> {:ok, [{entry.target, source}]}
      {:error, _} = err -> err
    end
  end

  defp native_parts(entry, :rattle_runtime, _book, _stem, _root) do
    {:ok, [{entry.target, Muro.Emit.Rattle.runtime_source()}]}
  end

  defp native_parts(entry, :zig, book, stem, _root) do
    case Muro.Emit.Zig.render(book, stem) do
      {:ok, source} -> {:ok, [{entry.target, source}]}
      {:error, _} = err -> err
    end
  end

  defp native_parts(entry, :asm, book, stem, _root) do
    case Muro.Emit.Asm.render(book, stem) do
      {:ok, source} -> {:ok, [{entry.target, source}]}
      {:error, _} = err -> err
    end
  end

  defp native_parts(entry, :go, book, stem, _root) do
    case Muro.Emit.Go.render(book, entry.book, package: Muro.Emit.Go.package_of(stem)) do
      {:ok, source} -> {:ok, [{entry.target, source}]}
      {:error, _} = err -> err
    end
  end

  defp native_parts(entry, :v, book, stem, _root) do
    case Muro.Emit.V.render(book, entry.book, module: Muro.Emit.V.module_of(stem)) do
      {:ok, source} -> {:ok, [{entry.target, source}]}
      {:error, _} = err -> err
    end
  end

  defp native_parts(entry, :cobol, book, _stem, root) do
    case Muro.Emit.Cobol.render(book, Muro.Manifest.book_path(root, entry)) do
      {:ok, source} -> {:ok, [{entry.target, source}]}
      {:error, _} = err -> err
    end
  end

  defp native_parts(entry, :python, book, stem, _root) do
    case Muro.Emit.Python.render(book, stem) do
      {:ok, source, stub} ->
        {:ok, [{entry.target, source}, {pyi_rel(entry.target), stub}]}

      {:error, _} = err ->
        err
    end
  end

  defp native_parts(entry, :js, book, stem, root) do
    case Muro.Emit.JS.render(book, stem, path: entry.book, book: entry.book, root: root) do
      {:ok, source, types} ->
        {:ok,
         [
           {entry.target, source},
           {dts_rel(entry.target), types},
           {dmts_rel(entry.target), types}
         ]}

      {:error, _} = err ->
        err
    end
  end

  defp comment_prefix(:asm), do: "@ "
  defp comment_prefix(:core), do: "% "
  defp comment_prefix(:python), do: "# "
  defp comment_prefix(:cobol), do: "*> "
  defp comment_prefix(_kind), do: "// "

  defp header_rel(target), do: Path.rootname(target) <> ".h"
  defp pyi_rel(target), do: Path.rootname(target) <> ".pyi"
  defp dts_rel(target), do: Path.rootname(target) <> ".d.ts"
  defp dmts_rel(target), do: Path.rootname(target) <> ".d.mts"

  defp emit_loaded(root, entry, fuel, loaded) do
    path = Muro.Manifest.book_path(root, entry)

    case Map.get(entry, :kind, :elixir) do
      :exunit ->
        opts = [
          fuel: fuel,
          root: root,
          book: entry.book,
          imports: Map.get(entry, :imports, false)
        ]

        opts =
          case Map.get(entry, :impl) do
            nil -> opts
            impl -> Keyword.put(opts, :impl, impl)
          end

        case Muro.Emit.ExUnitSuite.render(
               path,
               entry.module,
               Muro.Grade.erase_book(loaded),
               opts
             ) do
          {:ok, %{source: source, skips: skips}} -> {:ok, source, skips}
          {:error, message} -> {:error, message}
        end

      :pytest ->
        opts = [
          fuel: fuel,
          root: root,
          book: entry.book,
          imports: Map.get(entry, :imports, false)
        ]

        opts =
          case Map.get(entry, :impl) do
            nil -> opts
            impl -> Keyword.put(opts, :impl, impl)
          end

        case Muro.Emit.Pytest.render(path, Muro.Grade.erase_book(loaded), opts) do
          {:ok, %{source: source, skips: skips}} -> {:ok, source, skips}
          {:error, message} -> {:error, message}
        end

      :rust_test ->
        opts = [
          fuel: fuel,
          root: root,
          book: entry.book,
          imports: Map.get(entry, :imports, false)
        ]

        opts =
          case Map.get(entry, :impl) do
            nil -> opts
            impl -> Keyword.put(opts, :impl, impl)
          end

        case Muro.Emit.RustTest.render(path, Muro.Grade.erase_book(loaded), opts) do
          {:ok, %{source: source, skips: skips}} -> {:ok, source, skips}
          {:error, message} -> {:error, message}
        end

      :csharp_test ->
        opts = [
          fuel: fuel,
          root: root,
          book: entry.book,
          imports: Map.get(entry, :imports, false)
        ]

        opts =
          case Map.get(entry, :impl) do
            nil -> opts
            impl -> Keyword.put(opts, :impl, impl)
          end

        opts =
          case Map.get(entry, :namespace) do
            nil -> opts
            namespace -> Keyword.put(opts, :namespace, namespace)
          end

        case Muro.Emit.CSharpTest.render(path, Muro.Grade.erase_book(loaded), opts) do
          {:ok, %{source: source, skips: skips}} -> {:ok, source, skips}
          {:error, message} -> {:error, message}
        end

      :fsharp_test ->
        opts = [
          fuel: fuel,
          root: root,
          book: entry.book,
          imports: Map.get(entry, :imports, false)
        ]

        opts =
          case Map.get(entry, :impl) do
            nil -> opts
            impl -> Keyword.put(opts, :impl, impl)
          end

        opts =
          case Map.get(entry, :namespace) do
            nil -> opts
            namespace -> Keyword.put(opts, :namespace, namespace)
          end

        case Muro.Emit.FSharpTest.render(path, Muro.Grade.erase_book(loaded), opts) do
          {:ok, %{source: source, skips: skips}} -> {:ok, source, skips}
          {:error, message} -> {:error, message}
        end

      :otp ->
        book = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
        stem = Path.basename(entry.book, ".muro")

        case Muro.Emit.Otp.render(book, stem) do
          {:ok, source} -> {:ok, source, []}
          {:error, message} -> {:error, message}
        end

      :family_json ->
        book = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

        case Muro.Emit.FamilyOutline.json(book) do
          {:ok, source} -> {:ok, source, []}
          {:error, message} -> {:error, message}
        end

      :mermaid ->
        book = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

        case Muro.Emit.FamilyOutline.mermaid(book) do
          {:ok, source} -> {:ok, source, []}
          {:error, message} -> {:error, message}
        end

      _kind ->
        book = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
        emit_opts = [path: path, root: root, book: entry.book]

        case Muro.Emit.refuse_elixir_may_fail(book, path, emit_opts) do
          :ok -> {:ok, Muro.Emit.emit_module(entry.module, book, emit_opts), []}
          {:error, message} -> {:error, message}
        end
    end
  end

  defp coherent?(file, root, entry, version, lines) do
    case parse_header(file) do
      {:ok, header} ->
        header.version == version and header.book == entry.book and
          header.book_hash == book_hash(root, entry.book) and
          header.body_hash == body_hash(header.body) and same_conforms?(header, lines)

      :error ->
        false
    end
  end

  defp same_conforms?(header, lines) do
    Enum.map(header.conforms, fn row ->
      "conforms to #{row.package} #{row.version} (sha256 #{row.sha256})"
    end) == lines
  end

  defp settle(root, entry, version, body, 0, lines) do
    assemble(root, entry, version, body, lines)
  end

  defp settle(root, entry, version, body, left, lines) do
    file = assemble(root, entry, version, body, lines)
    formatted = format_elixir(file, entry.target, root)

    case parse_header(formatted) do
      {:ok, %{body: ^body}} -> file
      {:ok, %{body: next}} -> settle(root, entry, version, next, left - 1, lines)
      :error -> file
    end
  end

  defp assemble(root, entry, version, body, lines) do
    header(version, entry.book, book_hash(root, entry.book), body_hash(body), lines) <> body
  end

  defp write_target(root, {entry, files, {lines, skips}}) do
    Enum.flat_map(Enum.with_index(files), fn {%{rel: rel, contents: contents}, index} ->
      path = Path.expand(rel, root)

      {status, rename_lines} =
        if File.regular?(path) and File.read!(path) == contents do
          {"unchanged #{rel}", []}
        else
          rename_lines = write_rename_lines(path, contents, entry)
          File.mkdir_p!(Path.dirname(path))
          File.write!(path, contents)
          {"written #{rel}", rename_lines}
        end

      extra =
        if index == 0 do
          rename_lines ++
            Enum.map(lines, fn line -> "  " <> line end) ++ Enum.map(skips, &skip_line(entry, &1))
        else
          rename_lines
        end

      [status | extra]
    end)
  end

  defp write_rename_lines(path, contents, entry) do
    with true <- elixir_kind?(entry),
         true <- File.regular?(path),
         old when is_binary(old) <- File.read!(path),
         {:ok, header} <- parse_header(old),
         true <- older_than_spelling?(header.version),
         {:ok, %{body: new_body}} <- parse_header(contents),
         pairs when pairs != [] <- Muro.Emit.elixir_host_renames(header.body, new_body) do
      ["  host names changed: #{format_host_renames(pairs)}"]
    else
      _other -> []
    end
  end

  defp skip_line(entry, skip) do
    "skipped #{entry.target}: #{skip.name} (#{skip.file}:#{skip.line}): #{skip.reason}"
  end

  defp problems_for(entry, root, version, fuel, cache) do
    case book_for(entry, cache) do
      {:ok, loaded, lines} ->
        memo = :ets.new(:muro_gen_render, [:set, :private])

        emit = %{
          root: root,
          entry: entry,
          version: version,
          fuel: fuel,
          loaded: loaded,
          lines: lines,
          memo: memo
        }

        try do
          target_problems(entry, root, version, true, emit)
        after
          :ets.delete(memo)
        end

      {:error, message} ->
        [does_not_check(entry, message) | target_problems(entry, root, version, false, nil)]
    end
  end

  defp target_problems(%{kind: :mbi} = entry, root, _version, book_ok?, emit) do
    rel = entry.target
    path = Path.expand(rel, root)

    cond do
      not File.regular?(path) ->
        ["#{rel}: missing target for #{entry.book}"]

      not book_ok? or is_nil(emit) ->
        []

      true ->
        case render_cached(emit) do
          {:ok, files, _notes} ->
            case Enum.find(files, &(&1.rel == rel)) do
              %{contents: contents} ->
                if File.read!(path) == contents do
                  []
                else
                  ["#{rel}: differs from what #{entry.book} emits"]
                end

              _other ->
                ["#{rel}: differs from what #{entry.book} emits"]
            end

          _other ->
            ["#{rel}: differs from what #{entry.book} emits"]
        end
    end
  end

  defp target_problems(%{kind: :core, validate: true} = entry, root, version, book_ok?, emit) do
    core_rel = entry.target
    core_path = Path.expand(core_rel, root)
    cert_rel = core_rel <> ".cert.muro"
    cert_path = Path.expand(cert_rel, root)

    core_problems =
      if File.regular?(core_path) do
        classify(File.read!(core_path), core_rel, entry, root, version, book_ok?, emit)
      else
        ["#{core_rel}: missing target for #{entry.book}"]
      end

    cert_problems =
      cond do
        not File.regular?(cert_path) ->
          ["#{cert_rel}: missing target for #{entry.book}"]

        not File.regular?(core_path) or not book_ok? or is_nil(emit) ->
          []

        true ->
          case Muro.Emit.Core.Cert.verify(
                 Muro.Manifest.book_path(root, entry),
                 core_path,
                 cert_path,
                 fuel: emit.fuel,
                 root: root
               ) do
            {:error, msg} ->
              ["#{cert_rel}: certificate verification failed (#{entry.book}): #{msg}"]

            {:ok, _summary} ->
              differs_message(File.read!(cert_path), cert_rel, entry, true, emit)
          end
      end

    core_problems ++ cert_problems
  end

  defp target_problems(entry, root, version, book_ok?, emit) do
    Enum.flat_map(output_rels(entry), fn rel ->
      path = Path.expand(rel, root)

      if File.regular?(path) do
        classify(File.read!(path), rel, entry, root, version, book_ok?, emit)
      else
        ["#{rel}: missing target for #{entry.book}"]
      end
    end)
  end

  defp output_rels(entry) do
    case Map.get(entry, :kind, :elixir) do
      :c ->
        [entry.target, header_rel(entry.target)]

      :js ->
        [entry.target, dts_rel(entry.target), dmts_rel(entry.target)]

      :python ->
        [entry.target, pyi_rel(entry.target)]

      :pytest ->
        case Map.get(entry, :checker) do
          rel when is_binary(rel) -> [entry.target, rel]
          _other -> [entry.target]
        end

      _kind ->
        [entry.target]
    end
  end

  defp classify(content, rel, entry, root, version, book_ok?, emit) do
    case parse_header(content) do
      :error ->
        encoding_or_differs(content, rel, entry, book_ok?, emit)

      {:ok, header} ->
        version_problem =
          if header.version == version do
            []
          else
            [
              "#{rel}: header says Muro #{header.version}, running #{version}, from #{entry.book}"
            ]
          end

        current = book_hash(root, entry.book)

        version_problem ++
          spelling_problems(content, header, rel, entry, book_ok?, emit) ++
          hash_problems(content, header, current, rel, entry, version, book_ok?, emit)
    end
  end

  @utf8_bom <<0xEF, 0xBB, 0xBF>>

  defp encoding_or_differs(content, rel, entry, book_ok?, emit) do
    {bom?, body} =
      case content do
        <<@utf8_bom, rest::binary>> -> {true, rest}
        _other -> {false, content}
      end

    crlf? = String.contains?(body, "\r\n")
    normalized = if crlf?, do: String.replace(body, "\r\n", "\n"), else: body

    cond do
      bom? and crlf? and match?({:ok, _}, parse_header(normalized)) ->
        [
          "#{rel}: starts with a UTF-8 BOM and uses CRLF line endings; expected UTF-8 without BOM and LF line endings (from #{entry.book})"
        ]

      bom? and match?({:ok, _}, parse_header(normalized)) ->
        [
          "#{rel}: starts with a UTF-8 BOM; expected UTF-8 without BOM (from #{entry.book})"
        ]

      crlf? and match?({:ok, _}, parse_header(normalized)) ->
        [
          "#{rel}: uses CRLF line endings; expected LF line endings (from #{entry.book})"
        ]

      true ->
        differs_message(content, rel, entry, book_ok?, emit)
    end
  end

  defp spelling_problems(content, header, rel, entry, book_ok?, emit) do
    if book_ok? and elixir_kind?(entry) and older_than_spelling?(header.version) do
      case parse_header(content) do
        {:ok, %{body: old_body}} ->
          case render_cached(emit) do
            {:ok, files, _notes} ->
              case Enum.find(files, &(&1.rel == rel)) do
                %{contents: new_file} ->
                  case parse_header(new_file) do
                    {:ok, %{body: new_body}} ->
                      host_name_change_line(rel, old_body, new_body)

                    :error ->
                      []
                  end

                _other ->
                  []
              end

            _other ->
              []
          end

        :error ->
          []
      end
    else
      []
    end
  end

  defp host_name_change_line(rel, old_body, new_body) do
    case Muro.Emit.elixir_host_renames(old_body, new_body) do
      [] -> []
      pairs -> ["#{rel}: host names changed: #{format_host_renames(pairs)}"]
    end
  end

  defp format_host_renames(pairs) do
    Enum.map_join(pairs, ", ", fn {old, new} -> "#{old} → #{new}" end)
  end

  defp older_than_spelling?(header_version) when is_binary(header_version) do
    case {Version.parse(header_version), Version.parse(Muro.Emit.elixir_spelling())} do
      {{:ok, have}, {:ok, rule}} -> Version.compare(have, rule) == :lt
      _other -> false
    end
  end

  defp elixir_kind?(entry) do
    Map.get(entry, :kind, :elixir) in [:elixir, :exunit]
  end

  defp suite_kind?(entry) do
    Map.get(entry, :kind) in [:exunit, :pytest, :rust_test, :csharp_test, :fsharp_test]
  end

  defp hash_problems(content, header, current, rel, entry, version, book_ok?, emit) do
    cond do
      header.book != entry.book ->
        ["#{rel}: differs from what #{entry.book} emits"]

      header.book_hash != current ->
        [
          "#{rel}: stale target; #{entry.book} changed (book sha256 #{header.book_hash}, current #{current})"
        ]

      body_hash(header.body) != header.body_hash ->
        if String.contains?(header.body, "\r\n") and
             body_hash(String.replace(header.body, "\r\n", "\n")) == header.body_hash do
          [
            "#{rel}: uses CRLF line endings; expected LF line endings (from #{entry.book})"
          ]
        else
          [
            "#{rel}: hand-edited target; #{entry.book} is unchanged and the body no longer matches its recorded sha256"
          ]
        end

      header.version == version and book_ok? ->
        differs_message(content, rel, entry, true, emit)

      true ->
        []
    end
  end

  defp differs_message(content, rel, entry, true, emit) do
    case render_cached(emit) do
      {:ok, files, _notes} ->
        case Enum.find(files, &(&1.rel == rel)) do
          %{contents: ^content} -> []
          _other -> ["#{rel}: differs from what #{entry.book} emits"]
        end

      _other ->
        ["#{rel}: differs from what #{entry.book} emits"]
    end
  end

  defp differs_message(_content, _rel, _entry, false, _emit), do: []

  defp render_cached(%{memo: memo} = emit) do
    case :ets.lookup(memo, :render) do
      [{:render, result}] ->
        result

      [] ->
        result =
          render(emit.root, emit.entry, emit.version, emit.fuel, emit.loaded, emit.lines)

        :ets.insert(memo, {:render, result})
        result
    end
  end

  defp does_not_check(entry, message) do
    "#{entry.target}: #{entry.book} does not check\n#{message}"
  end

  # The book already checked. The emitter refused it.
  defp backend_refused(entry, message) do
    "#{entry.target}: #{entry.book} is refused by the #{backend_name(entry)} backend\n#{message}"
  end

  defp backend_name(entry) do
    entry
    |> Map.get(:kind, :elixir)
    |> Atom.to_string()
  end

  defp format_elixir(source, target, root) do
    formatted =
      if File.regular?(Path.join(root, ".formatter.exs")) do
        {formatter, _opts} = project_formatter(Path.join(root, target), root)
        formatter.(source)
      else
        source |> Code.format_string!() |> IO.iodata_to_binary()
      end

    ensure_newline(IO.iodata_to_binary(formatted))
  end

  # `mix muro.gen` has the host project loaded. Mix resolves
  # `import_deps` with `Mix.Project.deps_paths/0` and loads plugins
  # with `mix loadpaths`. The executable loads no `mix.exs`, so it
  # gives the formatter the same two answers from the project's
  # directories: each `deps/<name>` is dependency `name`, and a
  # plugin not yet loaded is looked up in `_build/<env>/lib/*/ebin`.
  # The dependency `.formatter.exs` files and the plugin beams are the
  # ones Mix would read, so both routes write the same bytes.
  defp project_formatter(file, root) do
    if Mix.Project.get() do
      keep_own_ebin(fn -> Mix.Tasks.Format.formatter_for_file(file, root: root) end)
    else
      try do
        Mix.Tasks.Format.formatter_for_file(file, host_format_opts(root))
      rescue
        error in Mix.Error ->
          Mix.raise(
            "#{Path.relative_to(file, root)}: .formatter.exs could not be loaded without mix.exs\n" <>
              "#{error.message}\n" <>
              "The muro executable does not load mix.exs. It reads import_deps from " <>
              "#{Path.relative_to(host_deps_path(root), root)}/<dep>/.formatter.exs and formatter plugins from " <>
              "#{Path.relative_to(host_build_path(root), root)}/lib/*/ebin. " <>
              "Run mix deps.get and mix compile, or use the Mix archive: mix muro.gen loads the project."
          )
      end
    end
  end

  # Loading a formatter plugin may compile the host's deps (#301).
  # Compiling prunes the code path to the project's own deps, and an
  # archive's ebin is not one of them, so the muro modules not loaded
  # yet (`Muro.CLI.Output` prints the result) could no longer be found.
  # The ebin muro runs from is put back, on success and on a raise.
  # Under a dep or the executable the ebin is still there and nothing
  # changes.
  defp keep_own_ebin(fun) do
    ebin = own_ebin()

    try do
      fun.()
    after
      restore_ebin(ebin)
    end
  end

  defp own_ebin do
    case :code.which(__MODULE__) do
      path when is_list(path) -> path |> Path.dirname() |> String.to_charlist()
      _other -> nil
    end
  end

  defp restore_ebin(nil), do: :ok

  defp restore_ebin(ebin) do
    if ebin not in :code.get_path(), do: :code.add_pathz(ebin)
    :ok
  end

  defp host_format_opts(root) do
    root = Path.expand(root)

    [
      root: root,
      deps_paths: host_deps_paths(root),
      plugin_loader: &host_plugins(&1, root)
    ]
  end

  defp host_deps_paths(root) do
    deps = host_deps_path(root)

    case File.ls(deps) do
      {:ok, names} ->
        for name <- names,
            path = Path.join(deps, name),
            File.dir?(path),
            into: %{},
            do: {String.to_atom(name), path}

      {:error, _} ->
        %{}
    end
  end

  defp host_plugins(plugins, root) do
    if not Enum.all?(plugins, &Code.ensure_loaded?/1) do
      ebins = host_ebins(root)
      Enum.each(Map.values(ebins), &Code.append_path/1)

      # The executable is a release in embedded mode: a module on the
      # code path is not loaded when it is first called. The plugin's
      # application, and each application it lists that is built
      # there, are loaded whole.
      plugins
      |> Enum.flat_map(&plugin_app(&1, ebins))
      |> app_closure(ebins, MapSet.new())
      |> Enum.each(&load_ebin(Map.fetch!(ebins, &1)))
    end

    plugins
  end

  # Built applications of the project, by name, except an application
  # the executable already carries, such as muro itself.
  defp host_ebins(root) do
    for ebin <- Path.wildcard(Path.join(host_build_path(root), "lib/*/ebin")),
        app = ebin |> Path.dirname() |> Path.basename(),
        :code.where_is_file(~c"#{app}.app") == :non_existing,
        into: %{},
        do: {app, ebin}
  end

  defp plugin_app(plugin, ebins) do
    beam = "#{plugin}.beam"
    for {app, ebin} <- ebins, File.regular?(Path.join(ebin, beam)), do: app
  end

  defp app_closure([], _ebins, seen), do: MapSet.to_list(seen)

  defp app_closure([app | rest], ebins, seen) do
    if MapSet.member?(seen, app) do
      app_closure(rest, ebins, seen)
    else
      listed =
        case :file.consult(String.to_charlist(Path.join(ebins[app], "#{app}.app"))) do
          {:ok, [{:application, _, keys}]} ->
            Keyword.get(keys, :applications, []) ++ Keyword.get(keys, :included_applications, [])

          _ ->
            []
        end

      built = for dep <- listed, name = Atom.to_string(dep), Map.has_key?(ebins, name), do: name
      app_closure(built ++ rest, ebins, MapSet.put(seen, app))
    end
  end

  defp load_ebin(ebin) do
    for beam <- Path.wildcard(Path.join(ebin, "*.beam")),
        module = beam |> Path.basename(".beam") |> String.to_atom(),
        :code.is_loaded(module) == false do
      :code.load_abs(String.to_charlist(Path.rootname(beam)))
    end

    :ok
  end

  # The paths Mix would use with no `deps_path:` or `build_path:` in
  # `mix.exs`, including the environment variables Mix reads.
  defp host_deps_path(root) do
    Path.expand(System.get_env("MIX_DEPS_PATH") || "deps", root)
  end

  defp host_build_path(root) do
    case System.get_env("MIX_BUILD_PATH") do
      path when path not in [nil, ""] ->
        Path.expand(path, root)

      _ ->
        build_root = System.get_env("MIX_BUILD_ROOT") || "_build"
        Path.join(Path.expand(build_root, root), System.get_env("MIX_ENV") || "dev")
    end
  end

  defp ensure_newline(binary) do
    String.trim_trailing(binary, "\n") <> "\n"
  end

  defp walk("std:" <> name = id, seen, acc, root) do
    cond do
      MapSet.member?(seen, id) ->
        {acc, seen}

      true ->
        case Muro.Std.source(name) do
          :error ->
            {acc, seen}

          {:ok, bytes} ->
            seen = MapSet.put(seen, id)
            acc = [id | acc]
            follow_source(id, bytes, seen, acc, root)
        end
    end
  end

  defp walk("core-erlang:" <> name = id, seen, acc, root) do
    cond do
      MapSet.member?(seen, id) ->
        {acc, seen}

      true ->
        case Muro.CoreErlang.source(name) do
          :error ->
            {acc, seen}

          {:ok, bytes} ->
            seen = MapSet.put(seen, id)
            acc = [id | acc]
            follow_source(id, bytes, seen, acc, root)
        end
    end
  end

  defp walk(path, seen, acc, root) do
    cond do
      MapSet.member?(seen, path) ->
        {acc, seen}

      not File.regular?(path) ->
        {acc, seen}

      true ->
        seen = MapSet.put(seen, path)
        acc = [path | acc]
        follow_imports(path, seen, acc, root)
    end
  end

  defp follow_imports(path, seen, acc, root) do
    case File.read(path) do
      {:ok, source} -> follow_source(path, source, seen, acc, root)
      {:error, _reason} -> {acc, seen}
    end
  end

  defp follow_source(path, source, seen, acc, root) do
    case Muro.Parser.parse(source) do
      {:ok, book} ->
        Enum.reduce(import_paths(book, path, root), {acc, seen}, fn next, {acc, seen} ->
          walk(next, seen, acc, root)
        end)

      {:error, _message} ->
        {acc, seen}
    end
  end

  defp import_paths(book, path, root) do
    dir =
      if Muro.Std.std_id?(path) or Muro.CoreErlang.id?(path),
        do: path,
        else: Path.dirname(path)

    Enum.flat_map(book, fn entry ->
      case entry do
        %{kind: :import, path: rel} when is_binary(rel) ->
          case Muro.Load.classify_import(rel) do
            {:pkg, name, pkg_path} when is_binary(root) ->
              [Path.join([root, "muro_deps", name | String.split(pkg_path, "/")])]

            {:std, name} ->
              [Muro.Std.id(name)]

            {:core_erlang, name} ->
              [Muro.CoreErlang.id(name)]

            :relative ->
              cond do
                Muro.Std.std_id?(path) ->
                  case Muro.Std.relative(path, rel) do
                    {:ok, name} -> [Muro.Std.id(name)]
                    :escape -> []
                  end

                Muro.CoreErlang.id?(path) ->
                  case Muro.CoreErlang.relative(path, rel) do
                    {:ok, name} -> [Muro.CoreErlang.id(name)]
                    :escape -> []
                  end

                true ->
                  [Path.expand(rel, dir)]
              end

            _other ->
              []
          end

        _other ->
          []
      end
    end)
  end

  @doc """
  `path` relative to `root`, with `/` separators. A path outside
  `root` starts with `..`. The result is never absolute.
  """
  def relative_path(root, path) when is_binary(root) and is_binary(path) do
    relative_slash(root, path)
  end

  defp relative_slash(root, path) do
    root_parts = Path.split(Path.expand(root))
    path_parts = Path.split(Path.expand(path))
    {root_rest, path_rest} = drop_common(root_parts, path_parts)

    case List.duplicate("..", length(root_rest)) ++ path_rest do
      [] -> "."
      parts -> Enum.join(parts, "/")
    end
  end

  defp drop_common([same | root], [same | path]), do: drop_common(root, path)
  defp drop_common(root, path), do: {root, path}
end
