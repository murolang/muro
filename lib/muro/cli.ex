defmodule Muro.CLI do
  @moduledoc false

  @usage_line "usage: muro [--version] <check|run|emit|gen|init|skills|deps.get|mutate|synth|fill|trace|lower|lsp|words|ui> ..."

  @doc """
  Entry point for the self-contained executable.

  Returns the process status. It does not halt.
  """
  def main(args) when is_list(args) do
    args = Enum.map(args, &to_string/1)
    previous = unicode_on()

    try do
      args |> dispatch() |> named() |> present() |> notified(args)
    rescue
      error in Mix.Error ->
        IO.write(:stderr, ensure_nl(executable_names(error.message)))
        1
    after
      unicode_restore(previous)
    end
  end

  @doc false
  def join_lines(lines) when is_list(lines) do
    IO.iodata_to_binary(Enum.map(lines, &[to_string(&1), ?\n]))
  end

  @doc false
  def ensure_nl(text) when is_binary(text) do
    if String.ends_with?(text, "\n"), do: text, else: text <> "\n"
  end

  @doc false
  def usage_line, do: @usage_line

  @doc false
  def usage_text do
    version = Mix.Tasks.Muro.version()

    Muro.CLI.Text.page([
      "muro #{version}, an explicit affine dependent type theory\n\n" <>
        Muro.CLI.Text.prose("""
        muro checks a book of definitions, then emits run definitions to Elixir/OTP, C, Rust, Zig, or Cortex-M assembly from one source. There is no verified compilation. In the judgment, `no-spec-def-in-evid` forbids a spec definition in evidence and `no-evid-def-in-run` forbids an evidence definition in a run. `no-spec-head-⇒` and `no-spec-head-⇐` say a non-spec derivation has no spec-headed subject. Emit's omission of spec and evidence is by construction and tests, trusted rather than proved. The executable carries its own Erlang runtime and does not compile or start a host application.
        """),
      Muro.CLI.Text.section(
        "USAGE",
        Muro.CLI.Text.pre([
          "muro <command> [options]",
          "muro help <command>"
        ])
      ),
      Muro.CLI.Text.section(
        "COMMANDS",
        Muro.CLI.Text.stack([
          {"check [path.muro ...] [--fuel N] [--json]",
           "Type-check books, or the built-in book. --json writes muro.check/v1. --expect-refused NAME requires that requirement to fail."},
          {"run path.muro DEF [ARGS...] [--decimal N] [--fuel N]",
           "Check a book, evaluate a run definition, and print its value."},
          {"emit path.muro [--backend NAME] [--node NAME] [--imports]",
           "Emit elixir, core, c, rust, rattle, zig, asm, js, python, go, lean, haskell, v, bend, cobol, verilog, otp, exunit, pytest, rust-test, csharp-test, fsharp-test, family-json, mermaid, mbi, wgsl. --validate with core writes a checked .cert.muro sidecar. --haskell-linear emits %1 for a linear binder. --checker-only with pytest prints the order checker."},
          {"gen [--check] [--skip-check]",
           "Write the modules. --check compares. --skip-check does not type-check."},
          {"init [--ci github] [--backend NAME] [--cargo-metadata]",
           "Write the one manifest this directory calls for."},
          {"skills add", "Write the agent guidance into AGENTS.md and .agents/skills/."},
          {"deps.get", "Fetch muro_deps and write muro.lock."},
          {[
             "mutate path.muro [--only NAME] [--json] [--fuel N]",
             "    [--max-mutants-per-def N] [--max-survivors N]"
           ], "Change run definitions and report which evidence still holds."},
          {[
             "synth path.muro [--on NAME] [--oracle NAME] [--depth N]",
             "    [--fuel N] [--out out.muro] [--json]"
           ], "Search a version space. Exit 0 is a checked homomorphism."},
          {"fill path.muro --def NAME [--bound N]",
           "Fill one definition body by search. The checker decides."},
          {"trace SPEC.muro TRACE.ndjson", "Check a trace, --live, or --generate."},
          {[
             "lower --from rust FILE.rs [--laws LAWS] [-o OUT.muro]",
             "    | --from beam FILE.beam ... [--spec SPEC.exs] [--print-muro] [-o OUT]"
           ], "Lower Rust or BEAM code into Muro; write to stdout or -o, or check BEAM."},
          {"lsp [--fuel N] [--debounce MS]", "Start the stdio Language Server Protocol server."},
          {"words [--json]", "List reserved and contextual words. --json writes muro.words/v1."},
          {"ui path.muro", "Print how to install muro_visor for this book. Does not start it."}
        ])
      ),
      Muro.CLI.Text.section(
        "GETTING STARTED",
        Muro.CLI.Text.pre([
          "muro init writes the manifest. Copy a .muro file from the examples.",
          "muro check book.muro",
          "muro gen writes the module. muro gen --check compares it in CI.",
          "muro skills add records the commands in AGENTS.md and .agents/skills/."
        ])
      ),
      Muro.CLI.Text.section(
        "EXAMPLES",
        Muro.CLI.Text.examples([
          {"muro check book.muro", "Check one file."},
          {"muro emit book.muro --backend rust", "Emit Rust beside the book."},
          {"muro init", "In a Cargo project, write muro.toml and muro/."},
          {"muro gen", "Write the targets the manifest names."},
          {"muro gen --check", "Exits 0 when those targets match. Writes nothing."},
          {"muro skills add", "Write the guidance into AGENTS.md and .agents/skills/."}
        ])
      ),
      Muro.CLI.Text.section(
        "MANIFEST",
        Muro.CLI.Text.prose("""
        The manifest is muro.toml at the project root, or [package.metadata.muro] in Cargo.toml. It pins the muro version and lists each book, backend, and target. [[refused]] names a book that must fail breaks and emits nothing. A pytest entry may set checker to a .py order checker that the test file imports. Mix uses muro.exs. More than one manifest is an error.
        """)
      ),
      Muro.CLI.Text.section(
        "GLOBAL OPTIONS",
        Muro.CLI.Text.kv([
          {"-h, --help", "Show this text and exit 0."},
          {"-v, --version", "Print the version, then exit 0."}
        ])
      ),
      Muro.CLI.Text.section(
        "IF YOU ARE AN AGENT",
        Muro.CLI.Text.pre([
          "Read https://muro-lang.dev/docs/for-agents first, or run",
          "muro skills add to write that guidance into AGENTS.md and .agents/skills/.",
          "Copy syntax from https://muro-lang.dev/docs/examples",
          "rather than writing it from memory. out of fuel is not acceptance."
        ])
      ),
      Muro.CLI.Text.section(
        "LEARN MORE",
        Muro.CLI.Text.pre([
          "https://muro-lang.dev",
          "https://muro-lang.dev/docs",
          "https://muro-lang.dev/llms.txt",
          "https://muro-lang.dev/docs/wall",
          "https://muro-lang.dev/docs/binary",
          "muro help <command>"
        ])
      )
    ])
  end

  @doc false
  def help_pages do
    [
      usage_text(),
      Muro.CLI.Check.help(),
      Muro.CLI.Run.help(),
      Muro.CLI.Emit.help(),
      Muro.CLI.Gen.help(),
      Muro.CLI.Init.help(),
      Muro.CLI.Skills.help(),
      Muro.CLI.Deps.help(),
      Muro.CLI.Mutate.help(),
      Muro.CLI.Synth.help(),
      Muro.CLI.Fill.help(),
      Muro.CLI.Trace.help(),
      Muro.CLI.Lower.help(),
      Muro.CLI.Lsp.help(),
      Muro.CLI.Words.help(),
      Muro.CLI.Ui.help()
    ]
  end

  defp dispatch(["--version"]), do: version_result()
  defp dispatch(["-v"]), do: version_result()
  defp dispatch(["--help" | _rest]), do: shown(usage_text())
  defp dispatch(["-h" | _rest]), do: shown(usage_text())
  defp dispatch(["help"]), do: shown(usage_text())
  defp dispatch(["help" | rest]), do: help_command(rest)
  defp dispatch([]), do: shown(usage_text())
  defp dispatch(["check" | rest]), do: command(rest, Muro.CLI.Check)
  defp dispatch(["run" | rest]), do: command(rest, Muro.CLI.Run)
  defp dispatch(["emit" | rest]), do: command(rest, Muro.CLI.Emit)
  defp dispatch(["gen" | rest]), do: command(rest, Muro.CLI.Gen)
  defp dispatch(["init" | rest]), do: command(rest, Muro.CLI.Init)
  defp dispatch(["skills" | rest]), do: command(rest, Muro.CLI.Skills)
  defp dispatch(["deps.get" | rest]), do: command(rest, Muro.CLI.Deps)
  defp dispatch(["mutate" | rest]), do: command(rest, Muro.CLI.Mutate)
  defp dispatch(["synth" | rest]), do: command(rest, Muro.CLI.Synth)
  defp dispatch(["fill" | rest]), do: command(rest, Muro.CLI.Fill)
  defp dispatch(["trace" | rest]), do: command(rest, Muro.CLI.Trace)
  defp dispatch(["lower" | rest]), do: command(rest, Muro.CLI.Lower)
  defp dispatch(["lsp" | rest]), do: command(rest, Muro.CLI.Lsp)
  defp dispatch(["words" | rest]), do: command(rest, Muro.CLI.Words)
  defp dispatch(["ui" | rest]), do: command(rest, Muro.CLI.Ui)

  defp dispatch([unknown | _rest]) do
    label =
      if String.starts_with?(unknown, "-") do
        "unknown option: #{unknown}"
      else
        "unknown command: #{unknown}"
      end

    {:raise, "", hint(label)}
  end

  defp help_command(["skills"]), do: shown(Muro.CLI.Skills.help())
  defp help_command(["skills", "add"]), do: shown(Muro.CLI.Skills.help())

  defp help_command([name])
       when name in [
              "check",
              "run",
              "emit",
              "gen",
              "init",
              "deps.get",
              "mutate",
              "synth",
              "fill",
              "trace",
              "lower",
              "lsp",
              "words",
              "ui"
            ] do
    shown(module(name).help())
  end

  defp help_command(rest) do
    {:raise, "", hint("unknown command: #{Enum.join(rest, " ")}")}
  end

  defp module("check"), do: Muro.CLI.Check
  defp module("run"), do: Muro.CLI.Run
  defp module("emit"), do: Muro.CLI.Emit
  defp module("gen"), do: Muro.CLI.Gen
  defp module("init"), do: Muro.CLI.Init
  defp module("deps.get"), do: Muro.CLI.Deps
  defp module("mutate"), do: Muro.CLI.Mutate
  defp module("synth"), do: Muro.CLI.Synth
  defp module("fill"), do: Muro.CLI.Fill
  defp module("trace"), do: Muro.CLI.Trace
  defp module("lower"), do: Muro.CLI.Lower
  defp module("lsp"), do: Muro.CLI.Lsp
  defp module("words"), do: Muro.CLI.Words
  defp module("ui"), do: Muro.CLI.Ui

  defp command(args, module) do
    cond do
      help_flag?(args) ->
        shown(module.help())

      bad_flag?(args, module) ->
        {:raise, "", hint("unknown option: #{flag_names(args, module)}")}

      true ->
        module.run(args)
    end
  end

  defp shown(text), do: {:ok, Muro.CLI.Text.paint(text, Muro.CLI.Text.color?()), ""}

  defp help_flag?(args), do: "--help" in args or "-h" in args

  defp bad_flag?(args, module) do
    {_, _, invalid} =
      OptionParser.parse(args, strict: module.switches(), aliases: aliases(module))

    invalid != []
  end

  defp flag_names(args, module) do
    {_, _, invalid} =
      OptionParser.parse(args, strict: module.switches(), aliases: aliases(module))

    Enum.map_join(invalid, ", ", &flag_name/1)
  end

  defp aliases(module) do
    if function_exported?(module, :aliases, 0), do: module.aliases(), else: []
  end

  defp flag_name({name, _value}) when is_binary(name), do: name
  defp flag_name(name) when is_binary(name), do: name

  defp named({:raise, stdout, message}), do: {:raise, stdout, executable_names(message)}
  defp named(result), do: result

  @doc false
  # "the Mix archive: mix muro.gen" names the archive task on purpose,
  # so it is left as written.
  def executable_names(message) do
    Regex.replace(
      ~r/(?<!archive: )\bmix muro\.(deps\.get|gen|init|check|run|emit|mutate|synth|fill|trace|lower|lsp|words)\b/,
      message,
      "muro \\1"
    )
  end

  defp hint(label), do: label <> "\n" <> @usage_line <> "\nrun muro --help"

  defp version_result, do: {:ok, "Muro v#{Mix.Tasks.Muro.version()}\n", ""}

  # The update notice goes to stderr after the command has finished,
  # and only in the executable. It never changes the status. Skip it for
  # `lsp` (so server shutdown never stalls on a network request) and for
  # `--json` invocations (which keep standard error clean for machine readers).
  defp notified(status, args) do
    unless skip_update_check?(args), do: Muro.UpdateCheck.notify()
    status
  end

  @doc false
  def skip_update_check?(["lsp" | _]), do: true
  def skip_update_check?(["trace" | rest]), do: "--live" in rest or "--json" in rest
  def skip_update_check?(args) when is_list(args), do: "--json" in args

  defp present({:ok, stdout, stderr}) do
    IO.write(stdout)
    IO.write(:stderr, stderr)
    0
  end

  defp present({:raise, stdout, message}) do
    IO.write(stdout)
    IO.write(:stderr, ensure_nl(message))
    1
  end

  defp present({:exit, code, stdout, lines}) when is_list(lines) do
    IO.write(stdout)
    Enum.each(lines, &IO.puts(:stderr, &1))
    code
  end

  # A pipe's device is latin1, so a codepoint above 255 is printed as an
  # escape. Unicode encoding writes the character.
  defp unicode_on do
    previous = %{
      standard_io: encoding(:standard_io),
      standard_error: encoding(:standard_error)
    }

    _ = :io.setopts(:standard_io, [{:encoding, :unicode}])
    _ = :io.setopts(:standard_error, [{:encoding, :unicode}])
    previous
  end

  defp unicode_restore(previous) do
    restore(:standard_io, previous.standard_io)
    restore(:standard_error, previous.standard_error)
  end

  defp restore(_device, nil), do: :ok

  defp restore(device, encoding) do
    _ = :io.setopts(device, [{:encoding, encoding}])
    :ok
  end

  defp encoding(device) do
    case :io.getopts(device) do
      opts when is_list(opts) -> Keyword.get(opts, :encoding)
      _other -> nil
    end
  end
end
