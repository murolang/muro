defmodule Mix.Tasks.Muro.Agree do
  use Mix.Task

  @shortdoc "Compare the shipped checker with the compiled Agda checker"

  @moduledoc """
  Compare `Muro.Check.check_sig/2` with the compiled `checkSig` on each book.

      mix muro.agree
      mix muro.agree --fuel 2000 path.muro
      mix muro.agree --checker agda/_build/agree/Main
      mix muro.agree --allow scripts/agda-agree/allow.txt

  With no path, the books are every `.muro` file under `examples/`,
  `lib/muro/std/`, and `test/`, except the `muro check --json` fixtures
  under `test/fixtures/check-json/`, which are built to run out of fuel.
  `make agda-agree` compiles the checker, then runs this task.

  A book in the term language `checkSig` decides is accepted or refused
  by both. A book outside that language is reported, and the two verdicts
  are not compared. A closed numeral above 4096 is outside the comparison.
  Out of fuel on both sides is a refusal.

  The process exits 1 when a verdict differs and that book is not on the
  allow list, when an allow-list entry is not a difference, or when a
  signature cannot be read. `make agda` does not run this comparison.
  """

  @usage "usage: mix muro.agree [--checker PATH] [--fuel N] [--allow PATH] [paths...]"

  def run(args) do
    Mix.Tasks.Muro.ensure_started()

    case OptionParser.parse(args, strict: [checker: :string, fuel: :integer, allow: :string]) do
      {_opts, _paths, invalid} when invalid != [] ->
        Mix.raise(@usage)

      {opts, paths, []} ->
        if is_integer(opts[:fuel]) and opts[:fuel] < 0 do
          Mix.raise(@usage)
        end

        keyword =
          []
          |> put_opt(:checker, opts[:checker])
          |> put_opt(:fuel, opts[:fuel])
          |> put_opt(:allow, opts[:allow])

        keyword = if paths == [], do: keyword, else: Keyword.put(keyword, :paths, paths)

        present =
          case Muro.Agree.run(keyword) do
            {:ok, text} -> {:ok, text, ""}
            {:error, text} -> {:exit, 1, text, []}
          end

        Muro.CLI.Output.mix(present)
    end
  end

  defp put_opt(keyword, _key, nil), do: keyword
  defp put_opt(keyword, key, value), do: Keyword.put(keyword, key, value)
end
