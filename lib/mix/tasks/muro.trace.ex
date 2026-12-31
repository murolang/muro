defmodule Mix.Tasks.Muro.Trace do
  use Mix.Task

  @shortdoc "Check recorded or live traces, or generate valid traces"

  @moduledoc """
  Check a recorded NDJSON trace or a live NDJSON stream against one session
  or one choreography, or write valid traces of that protocol.

      mix muro.trace path.muro trace.ndjson
      mix muro.trace path.muro trace.ndjson --protocol NAME --complete
      mix muro.trace path.muro --live [--save-state FILE] [--load-state FILE]
      mix muro.trace --generate path.muro

  A session decides conformance through protocol derivatives (`Muro.Deriv`).
  A choreography steps `Muro.Choreo.advance/2` in the written order.
  `--live` reads NDJSON lines from standard input, reports each decision
  immediately, and flushes before waiting for the next line. `--save-state`
  and `--load-state` persist and validate checker state in the
  `muro.trace.state/v1` JSON format. `--limit` (default
  #{Muro.Trace.default_limit()}) is the maximum number of generated traces.
  `--max-steps` (default #{Muro.Trace.default_max_steps()}) is the maximum
  number of events in one generated trace. The manual page is
  `manual/trace.md`.
  """

  def run(args) do
    Mix.Tasks.Muro.ensure_started()
    Muro.CLI.Output.mix(Muro.CLI.Trace.run(args))
  end
end
