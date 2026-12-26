defmodule Muro.WordsTest do
  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  test "muro words --json prints muro.words/v1 matching Muro.Words and Mix task" do
    {cli_out, cli_err, code} = cli(["words", "--json"])
    assert code == 0
    assert cli_err == ""
    assert String.ends_with?(cli_out, "\n")
    refute String.trim_trailing(cli_out, "\n") =~ "\n"

    {:ok, doc} = JSON.decode(cli_out)
    assert doc["schema"] == "muro.words/v1"
    assert doc["version"] == Mix.Tasks.Muro.version()
    assert is_list(doc["words"])
    assert doc["words"] == Muro.Words.entries()

    mix_out =
      capture_io(fn -> Mix.Tasks.Muro.Words.run(["--json"]) end)
      |> Muro.Test.MixOutput.drop_project_headers()

    assert mix_out == cli_out

    by_word = Map.new(doc["words"], &{&1["word"], &1})

    assert by_word["match"]["lexer"] == true
    assert by_word["match"]["kind"] == "keyword"
    assert "term" in by_word["match"]["contexts"]
    assert "process" in by_word["match"]["contexts"]

    assert by_word["rounded"]["lexer"] == true
    assert "repr" in by_word["rounded"]["contexts"]

    assert by_word["start"]["lexer"] == true
    assert "session-prefix" in by_word["start"]["contexts"]

    assert by_word["unboxed"] == %{
             "word" => "unboxed",
             "contexts" => ["book-entry"],
             "lexer" => false
           }

    assert by_word["init"] == %{
             "word" => "init",
             "contexts" => ["contract"],
             "lexer" => false
           }
  end

  test "muro words prints one sorted word per line and matches Mix task" do
    {cli_out, cli_err, code} = cli(["words"])
    assert code == 0
    assert cli_err == ""

    lines = cli_out |> String.trim_trailing("\n") |> String.split("\n")
    assert lines == Enum.map(Muro.Words.entries(), & &1["word"])
    assert lines == Enum.sort(lines)
    assert lines == Enum.uniq(lines)

    mix_out =
      capture_io(fn -> Mix.Tasks.Muro.Words.run([]) end)
      |> Muro.Test.MixOutput.drop_project_headers()

    assert mix_out == cli_out
  end

  test "entries cover every lexicon word and every parser atom word without drift" do
    entry_words = Muro.Words.entries() |> Enum.map(& &1["word"]) |> MapSet.new()

    for {word, _kind} <- Muro.Words.lexicon() do
      assert MapSet.member?(entry_words, word), "lexicon word #{word} missing from entries"
    end

    parser = File.read!("lib/muro/parser.ex")
    [_, atom_block] = Regex.run(~r/@atom_words %\{(.*?)\n  \}/s, parser)

    atom_words =
      Regex.scan(~r/"([^"]+)"\s*=>/, atom_block)
      |> Enum.map(fn [_, w] -> w end)

    assert length(atom_words) > 50

    for word <- atom_words do
      assert MapSet.member?(entry_words, word), "parser @atom_words #{word} missing from entries"
    end
  end

  test "muro words rejects positional arguments" do
    {out, err, code} = cli(["words", "extra"])
    assert code == 1
    assert out == ""
    assert err =~ "usage: muro words [--json]"

    assert_raise Mix.Error, ~r/usage: mix muro\.words \[--json\]/, fn ->
      Mix.Tasks.Muro.Words.run(["extra"])
    end
  end

  defp cli(args) do
    parent = self()

    err =
      capture_io(:stderr, fn ->
        out =
          capture_io(fn ->
            send(parent, {:code, Muro.CLI.main(args)})
          end)

        send(parent, {:out, out})
      end)

    out = receive do: ({:out, value} -> value)
    code = receive do: ({:code, value} -> value)
    {out, err, code}
  end
end
