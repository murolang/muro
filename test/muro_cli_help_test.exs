defmodule Muro.CliHelpTest do
  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  @modules [
    Muro.CLI.Check,
    Muro.CLI.Run,
    Muro.CLI.Emit,
    Muro.CLI.Gen,
    Muro.CLI.Init,
    Muro.CLI.Skills,
    Muro.CLI.Deps,
    Muro.CLI.Mutate,
    Muro.CLI.Synth,
    Muro.CLI.Fill,
    Muro.CLI.Trace,
    Muro.CLI.Lower,
    Muro.CLI.Lsp,
    Muro.CLI.Words,
    Muro.CLI.Ui
  ]

  @commands [
    "check",
    "run",
    "emit",
    "gen",
    "init",
    "skills",
    "deps.get",
    "mutate",
    "synth",
    "fill",
    "trace",
    "lower",
    "lsp",
    "words",
    "ui"
  ]

  @doc_urls [
    "https://muro-lang.dev",
    "https://muro-lang.dev/docs",
    "https://muro-lang.dev/docs/start",
    "https://muro-lang.dev/docs/for-agents",
    "https://muro-lang.dev/docs/binary",
    "https://muro-lang.dev/docs/run",
    "https://muro-lang.dev/docs/language",
    "https://muro-lang.dev/docs/grammar",
    "https://muro-lang.dev/docs/wall",
    "https://muro-lang.dev/docs/emit",
    "https://muro-lang.dev/docs/exunit",
    "https://muro-lang.dev/docs/gpu",
    "https://muro-lang.dev/docs/verilog",
    "https://muro-lang.dev/docs/haskell",
    "https://muro-lang.dev/docs/python",
    "https://muro-lang.dev/docs/pytest",
    "https://muro-lang.dev/docs/rust-test",
    "https://muro-lang.dev/docs/csharp-test",
    "https://muro-lang.dev/docs/fsharp-test",
    "https://muro-lang.dev/docs/v",
    "https://muro-lang.dev/docs/bend",
    "https://muro-lang.dev/docs/cobol",
    "https://muro-lang.dev/docs/rattle",
    "https://muro-lang.dev/docs/gen",
    "https://muro-lang.dev/docs/mutate",
    "https://muro-lang.dev/docs/synth",
    "https://muro-lang.dev/docs/fill",
    "https://muro-lang.dev/docs/trace",
    "https://muro-lang.dev/docs/beam",
    "https://muro-lang.dev/docs/lower-rust",
    "https://muro-lang.dev/docs/check-json",
    "https://muro-lang.dev/docs/lsp",
    "https://muro-lang.dev/docs/explorer",
    "https://muro-lang.dev/docs/packages",
    "https://muro-lang.dev/docs/library",
    "https://muro-lang.dev/docs/examples",
    "https://muro-lang.dev/llms.txt",
    "https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1"
  ]

  # A run, so the run backends emit, and one session, so --backend go does.
  @book "def one : run Nat := 0\nsession ping := recv Nat end\n"

  # The check help examples name a requirement NAME. This book parses,
  # the run checks, and that requirement fails, so those commands exit 0.
  @refused_book """
  temporal NAME : run :=
    forall (k : key). always ((done k (builder -> index : merge)) implies (done k (builder -> index : restore)))
  def one : run Nat := 0
  """

  test "no arguments, --help, -h, and help print one usage on stdout" do
    version = Mix.Tasks.Muro.version()
    pages = Enum.map([[], ["--help"], ["-h"], ["help"]], &cli/1)

    assert Enum.all?(pages, fn {out, err, code} -> code == 0 and err == "" and out != "" end)
    [first | rest] = Enum.map(pages, fn {out, _, _} -> out end)
    assert Enum.all?(rest, &(&1 == first))
    assert first == Muro.CLI.usage_text()
    assert first =~ "muro #{version}, an explicit affine dependent type theory\n"
    refute first =~ "\u{2014}"
    assert String.replace(first, ~r/\s+/, " ") =~ "There is no verified compilation."
    refute first =~ "\\x{"
    refute first =~ "\e["

    lines = first |> String.trim_trailing("\n") |> String.split("\n")
    assert length(lines) in 50..100

    for line <- lines do
      assert String.length(line) <= 80, "usage line longer than 80: #{line}"
    end
  end

  test "help names the commands, the manifest, and where to read next" do
    text = Muro.CLI.usage_text()

    for command <- [
          "check",
          "run",
          "emit",
          "gen",
          "init",
          "skills add",
          "deps.get",
          "mutate",
          "synth",
          "fill",
          "trace",
          "lower",
          "lsp",
          "ui"
        ] do
      assert text =~ command
    end

    for flag <- [
          "--fuel",
          "--backend",
          "--node",
          "--imports",
          "--check",
          "--ci",
          "--backend",
          "--cargo-metadata",
          "--only",
          "--json",
          "--max-mutants-per-def",
          "--max-survivors",
          "--help",
          "--version",
          "--haskell-linear"
        ] do
      assert text =~ flag
    end

    # The top-level emit blurb is short; "v" is too short to search.
    for backend <- [
          "elixir",
          "c",
          "rust",
          "rattle",
          "zig",
          "asm",
          "js",
          "otp",
          "exunit",
          "mbi",
          "wgsl",
          "cobol",
          "verilog"
        ] do
      assert text =~ backend
    end

    assert String.replace(text, ~r/\s+/, " ") =~
             "--haskell-linear emits %1 for a linear binder."

    assert text =~ "muro.toml"
    assert text =~ "[package.metadata.muro]"
    assert text =~ "Cargo.toml"
    assert text =~ "https://muro-lang.dev/docs/binary"
    assert text =~ "https://muro-lang.dev"
    assert text =~ "https://muro-lang.dev/docs/for-agents"
    assert text =~ "https://muro-lang.dev/docs/examples"
    assert text =~ "https://muro-lang.dev/llms.txt"
    assert text =~ "muro help <command>"
    assert text =~ "out of fuel is not acceptance"
    assert text =~ "muro skills add"
    assert text =~ ".agents/skills"
    assert text =~ "IF YOU ARE AN AGENT"
    assert text =~ "GETTING STARTED"
    assert text =~ "EXAMPLES"
  end

  test "muro help <command> and <command> --help agree and do not run the command" do
    for command <- @commands do
      forms =
        case command do
          "skills" ->
            [
              ["help", "skills"],
              ["help", "skills", "add"],
              ["skills", "--help"],
              ["skills", "-h"],
              ["skills", "add", "--help"]
            ]

          other ->
            [["help", other], [other, "--help"], [other, "-h"]]
        end

      pages = Enum.map(forms, &cli/1)
      assert Enum.all?(pages, fn {_out, err, code} -> code == 0 and err == "" end)
      [first | rest] = Enum.map(pages, fn {out, _, _} -> out end)
      assert Enum.all?(rest, &(&1 == first))
      assert first =~ "USAGE\n"
      assert first =~ "EXAMPLES\n"
      assert first =~ "EXIT CODES\n"
      assert first =~ "https://muro-lang.dev/docs/"
      refute first =~ "expected one path"
      refute first =~ "no manifest:"
      refute first =~ "\e["
    end
  end

  test "every help page stays within 80 columns and has no em dash" do
    for text <- Muro.CLI.help_pages() do
      lines = text |> String.trim_trailing("\n") |> String.split("\n")

      for line <- lines do
        assert String.length(line) <= 80, "longer than 80: #{line}"
      end

      refute text =~ "\u{2014}"
      refute text =~ "\\x{"
    end

    emit = Muro.CLI.Emit.help()
    emit_plain = String.replace(emit, ~r/\s+/, " ")

    assert emit_plain =~
             "which Lean's kernel checks. That check is the host kernel, not a proof that Muro emit is correct. The same file also emits a session, a choreography monitor, and a keyed family as a total step that returns Except."

    refute emit_plain =~ "correct, and a session"
  end

  test "every URL in the help is on the known list" do
    urls =
      Muro.CLI.help_pages()
      |> Enum.flat_map(&Regex.scan(~r/https:\/\/[^\s)>\]]+/, &1))
      |> Enum.map(fn [url] -> String.trim_trailing(url, ".,") end)
      |> Enum.uniq()

    assert urls != []

    for url <- urls do
      assert url in @doc_urls, "unexpected URL #{url}"
    end
  end

  test "every switch OptionParser accepts appears in that command's help" do
    for module <- @modules do
      help = module.help()

      for {name, _type} <- module.switches() do
        flag = "--" <> (name |> to_string() |> String.replace("_", "-"))
        assert help =~ flag, "#{inspect(module)} omits #{flag}"
      end
    end
  end

  test "each command help states defaults, exit codes, and its manual page" do
    assert Muro.CLI.Check.help() =~ "Default: #{Muro.Check.default_fuel()}."
    assert Muro.CLI.Check.help() =~ "https://muro-lang.dev/docs/start"
    assert Muro.CLI.Check.help() =~ "https://muro-lang.dev/docs/language"
    assert Muro.CLI.Check.help() =~ "std:"
    assert Muro.CLI.Check.help() =~ "https://muro-lang.dev/docs/library"
    assert Muro.CLI.Deps.help() =~ "std:"

    emit = Muro.CLI.Emit.help()
    assert emit =~ "Default: elixir."
    assert emit =~ "https://muro-lang.dev/docs/emit"
    assert emit =~ "--haskell-linear"
    assert emit =~ "--out DIR"
    assert emit =~ "phantom channel"
    assert emit =~ "wgpu"

    for backend <- [
          "elixir",
          "c",
          "rust",
          "rattle",
          "zig",
          "asm",
          "js",
          "python",
          "go",
          "v",
          "lean",
          "haskell",
          "bend",
          "otp",
          "exunit",
          "pytest",
          "rust-test",
          "csharp-test",
          "fsharp-test",
          "family-json",
          "mermaid",
          "mbi",
          "wgsl",
          "cobol",
          "verilog"
        ] do
      assert emit =~ backend
    end

    gen = Muro.CLI.Gen.help()
    assert gen =~ "--check"
    assert gen =~ "https://muro-lang.dev/docs/gen"
    assert gen =~ "book hash" or gen =~ "body hash" or gen =~ "header"
    gen_plain = String.replace(gen, ~r/\s+/, " ")
    assert gen_plain =~ "muro.toml or [package.metadata.muro] is the default kind"
    assert gen_plain =~ "a missing kind on an entry still defaults to elixir"
    assert gen_plain =~ "mbi image is written without a gen header"

    mix_gen = Mix.Task.moduledoc(Mix.Tasks.Muro.Gen) |> String.replace(~r/\s+/, " ")
    assert mix_gen =~ "formats an Elixir, ExUnit, or OTP target"
    assert mix_gen =~ "adds the header except on an `:mbi` image"

    assert mix_gen =~
             "Formatting is left alone for `:c`, `:rust`, `:rattle`, `:zig`, `:asm`, `:js`, `:go`, `:v`, `:cobol`, `:python`, `:pytest`, `:rust_test`, `:csharp_test`, `:fsharp_test`, `:family_json`, `:mermaid`, and `:mbi`"

    init = Muro.CLI.Init.help()
    assert init =~ "https://muro-lang.dev/docs/binary"
    init_plain = String.replace(init, ~r/\s+/, " ")
    assert init_plain =~ "does not write AGENTS.md or the skill files"
    assert Muro.CLI.Skills.help() =~ "https://muro-lang.dev/docs/binary"
    assert Muro.CLI.Deps.help() =~ "https://muro-lang.dev/docs/packages"
    mutate = Muro.CLI.Mutate.help()
    assert mutate =~ "https://muro-lang.dev/docs/mutate"
    assert mutate =~ "surviv"
    assert mutate =~ "--evidence"
    assert mutate =~ "--max-mutants"
    assert mutate =~ "--timeout-ms"
    assert mutate =~ "Default: #{Muro.Mutate.default_max_mutants()}."
    assert mutate =~ "Default: #{Muro.Check.default_fuel()}."

    fill = Muro.CLI.Fill.help()
    assert fill =~ "Default: #{Muro.Fill.default_bound()}."
    assert fill =~ "Default: #{Muro.Check.default_fuel()}."
    assert fill =~ "https://muro-lang.dev/docs/fill"
    assert fill =~ "import or param"
    assert fill =~ "A spec is kept the same way."

    trace = Muro.CLI.Trace.help()
    assert trace =~ "Default: #{Muro.Trace.default_limit()}."
    assert trace =~ "Default: #{Muro.Trace.default_max_steps()}."
    assert trace =~ "Default: #{Muro.Check.default_fuel()}."
    assert trace =~ "https://muro-lang.dev/docs/trace"
    assert trace =~ "--protocol"
    assert trace =~ "--complete"
    assert trace =~ "--require-all-actions"
    assert trace =~ "--require-all-branches"
    assert trace =~ "--generate"

    run_help = Muro.CLI.Run.help()
    run_plain = String.replace(run_help, ~r/\s+/, " ")
    assert run_help =~ "Default: #{Muro.Check.default_fuel()}."
    assert run_help =~ "https://muro-lang.dev/docs/run"
    assert run_help =~ "--decimal"
    assert run_help =~ "--fuel"
    assert run_plain =~ "F32 refusal"
    assert run_plain =~ "stream or function that cannot be printed"
    assert run_plain =~ "evaluation failed"

    lower = Muro.CLI.Lower.help()
    assert lower =~ "Default: #{Muro.Beam.default_fuel()}."
    assert lower =~ "Default: #{Muro.Beam.default_max_states()}."
    assert lower =~ "https://muro-lang.dev/docs/beam"
    assert lower =~ "https://muro-lang.dev/docs/lower-rust"
    assert lower =~ "--from"
    assert lower =~ "-o, --out"
    assert lower =~ "--laws"
    assert lower =~ "--spec"
    assert lower =~ "--to"
    assert lower =~ "--check"
    assert lower =~ "--print-muro"
    assert lower =~ "--reduction"
    lsp_help = Muro.CLI.Lsp.help()
    assert lsp_help =~ "Default: #{Muro.Check.default_fuel()}."
    assert lsp_help =~ "Default: #{Muro.Lsp.default_debounce_ms()}."
    assert lsp_help =~ "https://muro-lang.dev/docs/lsp"
    assert lsp_help =~ "--fuel"
    assert lsp_help =~ "--debounce"
    assert lsp_help =~ "out-of-fuel"
  end

  test "an unknown command or a bad flag names itself on stderr" do
    {out, err, code} = cli(["bogus"])
    assert code == 1
    assert out == ""
    assert err == usage_error("unknown command: bogus")

    {out, err, code} = cli(["--bogus"])
    assert code == 1
    assert out == ""
    assert err == usage_error("unknown option: --bogus")

    for {args, name} <- [
          {["check", "--nope"], "--nope"},
          {["run", "--nope"], "--nope"},
          {["emit", "--nope"], "--nope"},
          {["gen", "--nope"], "--nope"},
          {["init", "--nope"], "--nope"},
          {["skills", "--nope"], "--nope"},
          {["deps.get", "--nope"], "--nope"},
          {["mutate", "--nope"], "--nope"},
          {["synth", "--nope"], "--nope"},
          {["fill", "--nope"], "--nope"},
          {["trace", "--nope"], "--nope"},
          {["lower", "--nope"], "--nope"},
          {["lsp", "--nope"], "--nope"},
          {["words", "--nope"], "--nope"},
          {["ui", "--nope"], "--nope"},
          {["check", "--fuel"], "--fuel"}
        ] do
      {out, err, code} = cli(args)
      assert code == 1
      assert out == ""
      assert err == usage_error("unknown option: #{name}")
    end
  end

  test "a usage error from the executable names the executable" do
    for {args, usage} <- [
          {["init", "extra"],
           "usage: muro init [--ci github] [--backend NAME] [--cargo-metadata]"},
          {["run"], "usage: muro run path.muro DEF [ARGS...] [--decimal N] [--fuel N]"},
          {["gen", "extra"], "usage: muro gen [--check]"},
          {["deps.get", "extra"], "usage: muro deps.get"},
          {["words", "extra"], "usage: muro words [--json]"}
        ] do
      {out, err, code} = cli(args)
      assert code == 1
      assert out == ""
      assert err =~ usage
      refute err =~ "mix muro"
    end
  end

  test "muro ui names an ipv4 address, a bracketed ipv6 address, and a hostname" do
    urls = [
      "http://127.0.0.1:4017/",
      "http://[::1]:4017/",
      "http://localhost:4017/"
    ]

    {:ok, out, ""} = Muro.CLI.Ui.run(["book.muro"])
    help = Muro.CLI.Ui.help()

    pages = [
      out,
      help,
      File.read!("manual/explorer.md"),
      File.read!("ui/README.md"),
      File.read!("ui/CHANGELOG.md"),
      File.read!("ui/lib/mix/tasks/muro.ui.ex"),
      File.read!("ui/lib/muro_visor.ex")
    ]

    for page <- pages, url <- urls do
      assert page =~ url
      refute page =~ "http://::1:"
    end
  end

  test "muro ui prints how to install muro_visor and does not start the explorer" do
    {out, err, code} = cli(["ui", "book.muro"])
    assert code == 0
    assert err == ""
    assert out =~ "{:muro_visor, \"~> 0.5.2\"}"
    assert out =~ "mix deps.get"
    assert out =~ "mix muro.ui 'book.muro'"
    refute out =~ "mix muro.ui book.muro\n"
    refute out =~ "archive.install"
    assert out =~ "https://muro-lang.dev/docs/explorer"
    assert out =~ "does not start the explorer"
    refute out =~ "Phoenix"

    {out, err, code} = cli(["ui"])
    assert code == 1
    assert out == ""
    assert err =~ "usage: muro ui path.muro"
  end

  test "muro ui resolves the checkout path before changing directory" do
    {:ok, out, ""} = Muro.CLI.Ui.run(["examples/meet.muro"])
    abs = Path.expand("examples/meet.muro")
    assert out =~ "    mix muro.ui 'examples/meet.muro'\n"
    assert out =~ "cd ui && mix deps.get && mix muro.ui '#{abs}'"
    refute out =~ "cd ui && mix deps.get && mix muro.ui examples/meet.muro"
    refute out =~ "mix muro.ui examples/meet.muro\n"

    {:ok, spaced, ""} = Muro.CLI.Ui.run(["my book.muro"])
    assert spaced =~ "    mix muro.ui 'my book.muro'\n"
    assert spaced =~ "mix muro.ui '#{Path.expand("my book.muro")}'"
    refute spaced =~ "mix muro.ui my book.muro"

    {:ok, quoted, ""} = Muro.CLI.Ui.run(["it's.muro"])
    assert quoted =~ "    mix muro.ui 'it'\\''s.muro'\n"
    escaped = String.replace(Path.expand("it's.muro"), "'", "'\\''")
    assert quoted =~ "mix muro.ui '#{escaped}'"
    refute quoted =~ "mix muro.ui it's.muro"
  end

  test "messages that name a Mix task name the executable command instead" do
    assert Muro.CLI.executable_names("no muro.lock; run mix muro.deps.get") ==
             "no muro.lock; run muro deps.get"

    assert Muro.CLI.executable_names("run mix muro.gen.") == "run muro gen."
    assert Muro.CLI.executable_names("mix muro --help") == "mix muro --help"
  end

  test "mix muro --help does not print the executable usage" do
    assert_raise Mix.Error, ~r/usage: mix muro \[--version\]/, fn ->
      Mix.Tasks.Muro.run(["--help"])
    end
  end

  test "color is used only for a tty when NO_COLOR is unset" do
    previous = System.get_env("NO_COLOR")

    on_exit(fn ->
      if previous, do: System.put_env("NO_COLOR", previous), else: System.delete_env("NO_COLOR")
    end)

    System.delete_env("NO_COLOR")
    assert Muro.CLI.Text.color?(true)
    refute Muro.CLI.Text.color?(false)

    System.put_env("NO_COLOR", "")
    refute Muro.CLI.Text.color?(true)

    plain = Muro.CLI.usage_text()
    painted = Muro.CLI.Text.paint(plain, true)
    assert painted =~ IO.ANSI.bright()
    assert painted =~ IO.ANSI.cyan()
    assert painted =~ IO.ANSI.green()
    assert Muro.CLI.Text.paint(plain, false) == plain
    assert strip_ansi(painted) == plain
  end

  test "CLI sources do not contain a literal unicode escape" do
    paths = Path.wildcard("lib/muro/cli.ex") ++ Path.wildcard("lib/muro/cli/*.ex")

    for path <- paths do
      refute File.read!(path) =~ ~r/\\x\{[0-9A-Fa-f]+\}/, path
    end
  end

  test "every example command runs in a temp project" do
    examples =
      Muro.CLI.help_pages()
      |> Enum.flat_map(&example_commands/1)

    assert length(examples) >= 4

    for {command, comment} <- examples do
      argv = command |> String.split(" ") |> tl()
      expected = expected_exit(comment)
      dir = tmp_dir()
      prepare(dir, argv)
      {out, err, code} = run_in(dir, argv)

      assert code == expected, """
      #{command}
      expected exit #{expected}, got #{code}
      comment: #{comment}
      stdout: #{out}
      stderr: #{err}
      """
    end
  end

  defp usage_error(label) do
    label <> "\n" <> Muro.CLI.usage_line() <> "\nrun muro --help\n"
  end

  defp expected_exit(comment) do
    case Regex.run(~r/[Ee]xits (\d+)/, comment) do
      [_, code] -> String.to_integer(code)
      _other -> 0
    end
  end

  defp example_commands(text) do
    Regex.scan(~r/^EXAMPLES\n(.*?)(?=^[A-Z][A-Z ]+$|\z)/ms, text)
    |> Enum.flat_map(fn [_, body] -> parse_examples(body) end)
  end

  defp parse_examples(body) do
    body
    |> String.split("\n")
    |> Enum.reduce({[], nil, []}, fn line, {acc, command, comments} ->
      cond do
        command_line?(line) ->
          {flush(acc, command, comments), String.trim(line), []}

        command && String.trim(line) != "" ->
          {acc, command, comments ++ [String.trim(line)]}

        command && String.trim(line) == "" ->
          {flush(acc, command, comments), nil, []}

        true ->
          {acc, command, comments}
      end
    end)
    |> then(fn {acc, command, comments} -> flush(acc, command, comments) end)
  end

  defp command_line?(line) do
    String.trim(line) =~ ~r/\Amuro( [A-Za-z0-9._=\/-]+)+\z/
  end

  defp flush(acc, nil, _comments), do: acc

  defp flush(acc, command, comments) do
    acc ++ [{command, Enum.join(comments, " ")}]
  end

  defp prepare(dir, ["init" | _rest]) do
    File.write!(Path.join(dir, "Cargo.toml"), """
    [package]
    name = "demo"
    version = "0.1.0"
    edition = "2021"
    """)
  end

  defp prepare(dir, ["gen" | rest]) do
    write_gen_project(dir)

    if "--check" in rest do
      {out, err, code} = run_in(dir, ["gen"])
      assert code == 0, "preparing gen --check failed\n#{out}\n#{err}"
    end
  end

  defp prepare(dir, ["fill" | rest]) do
    for path <- rest, String.ends_with?(path, ".muro") do
      dest = Path.join(dir, path)
      File.mkdir_p!(Path.dirname(dest))
      File.cp!("examples/fill/add1.muro", dest)
    end
  end

  defp prepare(dir, ["lower" | rest]) do
    for path <- rest, String.ends_with?(path, ".rs") do
      dest = Path.join(dir, path)
      File.mkdir_p!(Path.dirname(dest))
      File.write!(dest, "pub fn id(x: u64) -> u64 { x }\n")
    end

    for path <- rest, String.ends_with?(path, ".beam") do
      outdir = Path.dirname(Path.join(dir, path))
      File.mkdir_p!(outdir)
      stem = Path.basename(path, ".beam")
      erl = Path.join(outdir, "#{stem}.erl")

      File.write!(erl, """
      -module(#{stem}).
      -behaviour(gen_server).
      -export([init/1, handle_call/3, handle_cast/2, code_change/3]).
      init(N) -> {ok, N}.
      handle_call(get, _From, S) -> {reply, S, S}.
      handle_cast(inc, S) -> {noreply, S + 1}.
      code_change(_Old, S, _Extra) -> {ok, S}.
      """)

      {:ok, _} =
        :compile.file(String.to_charlist(erl), [
          :debug_info,
          {:outdir, String.to_charlist(outdir)},
          :return_errors
        ])
    end

    for path <- rest, String.ends_with?(path, ".exs") do
      dest = Path.join(dir, path)
      File.mkdir_p!(Path.dirname(dest))

      File.write!(dest, """
      %{
        init: 0,
        clients: [c1: [{:cast, :inc}, {:call, :get}]],
        invariant: fn s -> is_integer(s) and s >= 0 end,
        ensures: fn s -> s == 1 end
      }
      """)
    end
  end

  defp prepare(dir, argv) do
    # The documented lean, haskell, and python examples are a book that is
    # only a run. The default book is a session, which those backends refuse.
    # An --expect-refused example needs a book whose named requirement fails.
    text =
      cond do
        "--expect-refused" in argv -> @refused_book
        verilog_backend?(argv) -> "def one : run U32 := toU32 1\n"
        run_only_backend?(argv) -> "def one : run Nat := 0\n"
        true -> @book
      end

    for path <- argv, String.ends_with?(path, ".muro") do
      dest = Path.join(dir, path)
      File.mkdir_p!(Path.dirname(dest))
      File.write!(dest, text)
    end

    # The trace example names a recorded file. The default book is one
    # session, ping, and a prefix of that session is a trace.
    for path <- argv, String.ends_with?(path, ".ndjson") do
      dest = Path.join(dir, path)
      File.mkdir_p!(Path.dirname(dest))
      File.write!(dest, ~s|{"action":"recv","role":"ping"}\n|)
    end
  end

  defp verilog_backend?(argv) do
    case Enum.split_while(argv, &(&1 != "--backend")) do
      {_, ["--backend", "verilog" | _]} -> true
      _ -> false
    end
  end

  defp run_only_backend?(argv) do
    case Enum.split_while(argv, &(&1 != "--backend")) do
      {_, ["--backend", backend | _]} -> backend in ["lean", "haskell", "python", "bend"]
      _ -> false
    end
  end

  defp write_gen_project(dir) do
    version = Mix.Tasks.Muro.version()
    File.write!(Path.join(dir, "book.muro"), @book)

    File.write!(Path.join(dir, "muro.toml"), """
    muro = "#{version}"
    backend = "rust"

    [[modules]]
    book = "book.muro"
    target = "book.rs"
    """)
  end

  defp run_in(dir, argv) do
    File.cd!(dir, fn -> cli(argv) end)
  end

  defp cli(argv) do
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
    {stdout, stderr, code}
  end

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_help_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end

  defp strip_ansi(text), do: String.replace(text, ~r/\e\[[0-9;]*m/, "")
end
