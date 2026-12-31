defmodule Mix.Tasks.Muro.Agree do
  use Mix.Task

  @shortdoc "Compare the shipped checker with the compiled Agda checker"

  @moduledoc """
  Compare `Muro.Check.check_sig/2` with the compiled `checkSig` on each book,
  or cross-check `Muro.Deriv` and `Muro.Prefix` against the compiled
  `Muro.Deriv` and `Muro.DerivRec` reference with `--deriv`.

      mix muro.agree
      mix muro.agree --fuel 2000 path.muro
      mix muro.agree --checker agda/_build/agree/Main
      mix muro.agree --allow scripts/agda-agree/allow.txt
      mix muro.agree --jobs 1
      mix muro.agree --jobs 2 path.muro
      mix muro.agree --deriv --checker agda/_build/agree/Main

  With no path, the books are every `.muro` file under `examples/`,
  `lib/muro/std/`, and `test/`, except the `muro check --json` fixtures
  under `test/fixtures/check-json/`, which are built to run out of fuel.
  `make agda-agree` compiles the checker, runs this task with `--jobs 3`,
  and then runs `mix muro.agree --deriv`.

  `--jobs N` judges up to N books at once. N is a positive integer.
  The default is 2. `--jobs 1` judges one book at a time, in the same
  order as a sequential run. The report text and the exit code stay in
  that order either way. A book whose worker fails is a `bad` row.

  A book in the term language `checkSig` decides is accepted or refused
  by both. A book outside that language is reported, and the two verdicts
  are not compared. A closed numeral above 4096 is outside the comparison.
  Out of fuel on both sides is a refusal.

  With `--deriv`, the task cross-checks `Muro.Deriv` and `Muro.Prefix`
  against the compiled Agda reference on an exhaustive enumeration of finite
  protocols up to a size bound, all 12 `Proto` constructors, bounded
  guarded recursive protocols, illegal moves, and surface `.muro` prefix
  books.

  The process exits 1 when a verdict differs and that book is not on the
  allow list, when an allow-list entry is not a difference, or when a
  signature cannot be read. `make agda` does not run this comparison.
  """

  @usage "usage: mix muro.agree [--checker PATH] [--fuel N] [--allow PATH] [--jobs N] [--deriv] [paths...]"

  def run(args) do
    Mix.Tasks.Muro.ensure_started()

    case OptionParser.parse(args,
           strict: [
             checker: :string,
             fuel: :integer,
             allow: :string,
             jobs: :integer,
             deriv: :boolean
           ]
         ) do
      {_opts, _paths, invalid} when invalid != [] ->
        Mix.raise(@usage)

      {opts, paths, []} ->
        if opts[:deriv] do
          if paths != [] or opts[:fuel] != nil or opts[:allow] != nil or opts[:jobs] != nil do
            Mix.raise(@usage)
          end

          keyword = put_opt([], :checker, opts[:checker])

          present =
            case Muro.Agree.Deriv.run(keyword) do
              {:ok, text} -> {:ok, text, ""}
              {:error, text} -> {:exit, 1, text, []}
            end

          Muro.CLI.Output.mix(present)
        else
          if (is_integer(opts[:fuel]) and opts[:fuel] < 0) or
               (is_integer(opts[:jobs]) and opts[:jobs] < 1) do
            Mix.raise(@usage)
          end

          keyword =
            []
            |> put_opt(:checker, opts[:checker])
            |> put_opt(:fuel, opts[:fuel])
            |> put_opt(:allow, opts[:allow])
            |> put_opt(:jobs, opts[:jobs])

          keyword = if paths == [], do: keyword, else: Keyword.put(keyword, :paths, paths)

          present =
            case Muro.Agree.run(keyword) do
              {:ok, text} -> {:ok, text, ""}
              {:error, text} -> {:exit, 1, text, []}
            end

          Muro.CLI.Output.mix(present)
        end
    end
  end

  defp put_opt(keyword, _key, nil), do: keyword
  defp put_opt(keyword, key, value), do: Keyword.put(keyword, key, value)
end
