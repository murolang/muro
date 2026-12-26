defmodule Muro.CLI.Words do
  @moduledoc false

  @doc false
  def switches, do: Enum.map(options(), &{&1.name, &1.type})

  @doc false
  def options do
    [
      %{
        name: :json,
        type: :boolean,
        default: "off",
        doc:
          "Write one JSON document on standard output (schema muro.words/v1) and leave standard error empty."
      }
    ]
  end

  @doc false
  def help do
    Muro.CLI.Text.page([
      Muro.CLI.Text.prose("""
      muro words lists every reserved and contextual word the parser recognises, generated from Muro.Words so it cannot drift from the grammar.

      Without --json, it prints one word per line in sorted order. With --json, it writes one muro.words/v1 document containing each word, its grammar contexts, whether the lexer classifies it, and its lexer kind when classified.
      """),
      Muro.CLI.Text.section(
        "USAGE",
        Muro.CLI.Text.pre([
          "muro words [--json]"
        ])
      ),
      Muro.CLI.Text.section("OPTIONS", Muro.CLI.Text.options(options())),
      Muro.CLI.Text.section(
        "EXAMPLES",
        Muro.CLI.Text.examples([
          {"muro words", "Print every reserved and contextual word, one per line."},
          {"muro words --json", "Write the word list with contexts as muro.words/v1 JSON."}
        ])
      ),
      Muro.CLI.Text.section(
        "EXIT CODES",
        Muro.CLI.Text.exits([
          {"0", "The word list was written."},
          {"1", "Positional arguments were given or a flag is unknown."}
        ])
      ),
      Muro.CLI.Text.section(
        "LEARN MORE",
        Muro.CLI.Text.pre([
          "https://muro-lang.dev/docs/grammar",
          "https://muro-lang.dev/docs/binary"
        ])
      )
    ])
  end

  @doc false
  def run(args) when is_list(args) do
    {opts, positional, invalid} = OptionParser.parse(args, strict: switches())

    cond do
      invalid != [] ->
        {:raise, "", "unknown option: #{inspect(invalid)}"}

      positional != [] ->
        {:raise, "", "usage: mix muro.words [--json]"}

      Keyword.get(opts, :json, false) ->
        doc = %{
          "schema" => Muro.Words.schema(),
          "version" => Mix.Tasks.Muro.version(),
          "words" => Muro.Words.entries()
        }

        {:ok, JSON.encode!(doc) <> "\n", ""}

      true ->
        lines = Enum.map_join(Muro.Words.entries(), "\n", & &1["word"]) <> "\n"
        {:ok, lines, ""}
    end
  end
end
