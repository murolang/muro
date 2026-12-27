defmodule Mix.Tasks.Muro.Lsp do
  use Mix.Task

  @shortdoc "Start the Muro Language Server Protocol server on stdio"

  @moduledoc """
  Start the Muro Language Server Protocol server over standard input and
  standard output.

      mix muro.lsp
      mix muro.lsp --fuel 20000
      mix muro.lsp --debounce 100

  `--fuel N` sets the checker's reduction fuel bound (default
  `Muro.Check.default_fuel/0`). `--debounce MS` sets the delay in
  milliseconds before re-checking after `textDocument/didChange`
  (default `Muro.Lsp.default_debounce_ms/0`).

  The self-contained executable runs the same server as `muro lsp`
  without Mix startup. See `manual/lsp.md`.
  """

  def run(args) do
    Mix.Tasks.Muro.ensure_started()
    Muro.CLI.Output.mix(Muro.CLI.Lsp.run(args))
  end
end
