defmodule Mix.Tasks.Muro.Run do
  use Mix.Task

  @shortdoc "Check a book, evaluate a run definition, and print its value"

  @moduledoc """
  Check a book, evaluate one public `run` definition applied to literal
  arguments, and print its value.

      mix muro.run path.muro DEF [ARGS...]
      mix muro.run examples/ramanujan.muro ramanujanAt 120 16 160 --decimal 40

  The book is type-checked first. If it does not check, the task raises with
  the checker's diagnostics. `--decimal N` formats a rational (`Rq` or `Q`)
  or interval (`Iv`) result to `N` decimal places, rounding interval bounds
  outward (lower bound down, upper bound up) with exact host integer
  arithmetic. `--fuel N` sets the checker's fuel (default
  #{Muro.Check.default_fuel()}). The manual page is `manual/run.md`.
  """

  def run(args) do
    Mix.Tasks.Muro.ensure_started()
    Muro.CLI.Output.mix(Muro.CLI.Run.run(args))
  end
end
