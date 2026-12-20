defmodule Mix.Tasks.Muro.Words do
  use Mix.Task

  @shortdoc "List Muro reserved and contextual words"

  @moduledoc """
  List every reserved and contextual word the parser recognises, generated
  directly from `Muro.Words`.

      mix muro.words
      mix muro.words --json

  Without `--json`, prints one word per line in sorted order. With
  `--json`, prints one JSON document with schema `muro.words/v1`.
  """

  def run(args) do
    Mix.Tasks.Muro.ensure_started()
    Muro.CLI.Output.mix(Muro.CLI.Words.run(args))
  end
end
