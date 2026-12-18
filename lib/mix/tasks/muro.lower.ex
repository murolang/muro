defmodule Mix.Tasks.Muro.Lower do
  use Mix.Task

  @shortdoc "Lower BEAM code into Muro and check gen_server interleavings"

  @moduledoc """
  Lower compiled BEAM `.beam` files (Erlang `gen_server` or Elixir `GenServer`)
  into Muro terms and check bounded client interleavings under OTP semantics.

      mix muro.lower --from beam server.beam --spec spec.exs
      mix muro.lower --from beam server.beam --print-muro

  `--fuel` (default #{Muro.Beam.default_fuel()}) bounds type-checking and
  callback normalization. `--max-states` (default
  #{Muro.Beam.default_max_states()}) bounds the reachable state search. The
  manual page is `manual/beam.md`.
  """

  def run(args) do
    Mix.Tasks.Muro.ensure_started()
    Muro.CLI.Output.mix(Muro.CLI.Lower.run(args))
  end
end
