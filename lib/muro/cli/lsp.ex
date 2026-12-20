defmodule Muro.CLI.Lsp do
  @moduledoc false

  @doc false
  def switches, do: Enum.map(options(), &{&1.name, &1.type})

  @doc false
  def options do
    [
      %{
        name: :fuel,
        type: :integer,
        value: "N",
        default: Integer.to_string(Muro.Check.default_fuel()),
        doc:
          "How far the checker reduces for each definition. Running out of fuel is published as a warning with code out-of-fuel, not a type error. Raise N and restart the server for deeper reductions."
      },
      %{
        name: :debounce,
        type: :integer,
        value: "MS",
        default: Integer.to_string(Muro.Lsp.default_debounce_ms()),
        doc:
          "Milliseconds to wait after a textDocument/didChange notification before re-checking the buffer. 0 checks every change immediately."
      }
    ]
  end

  @doc false
  def help do
    Muro.CLI.Text.page([
      Muro.CLI.Text.prose("""
      muro lsp starts a Language Server Protocol server over standard input and standard output using Content-Length framed JSON-RPC 2.0 messages. It uses the same parser, import resolver, and checker as muro check.

      On open and on debounced edits, it checks the in-memory buffer with its relative, std:, and pkg: imports and publishes diagnostics for every failing declaration and parse error. out of fuel is reported as a warning with code out-of-fuel, distinct from a type error. Unsaved buffers and documents with syntax errors are handled without crashing the server.

      The server answers textDocument/hover (declared types of definitions, constructors, and local binders printed with Muro.Print, plus refusal explanations and open hole obligations), textDocument/documentSymbol (declarations, constructors, and family rules), and textDocument/definition (local binders, local and imported declarations, std: library books, and prelude definitions).
      """),
      Muro.CLI.Text.section(
        "USAGE",
        Muro.CLI.Text.pre([
          "muro lsp [--fuel N] [--debounce MS]"
        ])
      ),
      Muro.CLI.Text.section("OPTIONS", Muro.CLI.Text.options(options())),
      Muro.CLI.Text.section(
        "EXAMPLES",
        Muro.CLI.Text.examples([
          {"muro lsp", "Start the language server on stdio."},
          {"muro lsp --fuel 20000", "Start the language server with a larger fuel bound."},
          {"muro lsp --debounce 0", "Re-check immediately on every change."}
        ])
      ),
      Muro.CLI.Text.section(
        "EXIT CODES",
        Muro.CLI.Text.exits([
          {"0", "The client sent shutdown followed by exit, or standard input reached EOF."},
          {"1",
           "The client sent exit without a preceding shutdown, standard input framing was invalid, --fuel is not a positive integer, --debounce is negative, positional arguments were given, or a flag is unknown."}
        ])
      ),
      Muro.CLI.Text.section(
        "LEARN MORE",
        Muro.CLI.Text.pre([
          "https://muro-lang.dev/docs/lsp",
          "https://muro-lang.dev/docs/check-json",
          "https://muro-lang.dev/docs/binary"
        ])
      )
    ])
  end

  @doc false
  def run(args) when is_list(args) do
    {opts, positional, invalid} = OptionParser.parse(args, strict: switches())
    fuel = Keyword.get(opts, :fuel, Muro.Check.default_fuel())
    debounce = Keyword.get(opts, :debounce, Muro.Lsp.default_debounce_ms())

    cond do
      invalid != [] ->
        {:raise, "", "unknown option: #{inspect(invalid)}"}

      positional != [] ->
        {:raise, "", "usage: mix muro.lsp [--fuel N] [--debounce MS]"}

      not (is_integer(fuel) and fuel >= 1) ->
        {:raise, "", "--fuel must be a positive integer"}

      not (is_integer(debounce) and debounce >= 0) ->
        {:raise, "", "--debounce must be a non-negative integer"}

      true ->
        case Muro.Lsp.run_stdio(fuel: fuel, debounce_ms: debounce) do
          0 -> {:ok, "", ""}
          code -> {:exit, code, "", []}
        end
    end
  end
end
