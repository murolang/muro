defmodule Mix.Tasks.Muro.Trace do
  use Mix.Task

  @shortdoc "Check or generate a session or choreography trace"

  @moduledoc """
  Check a recorded NDJSON trace against one session or one choreography,
  or write valid traces of that protocol.

      mix muro.trace path.muro trace.ndjson
      mix muro.trace path.muro trace.ndjson --protocol NAME --complete
      mix muro.trace --generate path.muro

  A session steps the elaborated protocol. A choreography steps the
  written order. `--limit` (default #{Muro.Trace.default_limit()}) is the
  maximum number of generated traces. `--max-steps` (default
  #{Muro.Trace.default_max_steps()}) is the maximum number of events in
  one generated trace. The manual page is `manual/trace.md`.
  """

  def run(args) do
    Mix.Tasks.Muro.ensure_started()
    Muro.CLI.Output.mix(Muro.CLI.Trace.run(args))
  end
end
