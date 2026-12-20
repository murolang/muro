defmodule Mix.Tasks.Muro.Lower do
  use Mix.Task

  @shortdoc "Lower BEAM or Rust code into Muro"

  @moduledoc """
  Lower compiled BEAM `.beam` files (Erlang `gen_server` or Elixir `GenServer`)
  into Muro terms and check bounded client interleavings under OTP semantics,
  or lower a pure source module into a Muro book so laws stated about the
  lowered definitions can be checked by `mix muro.check`.

      mix muro.lower --from beam server.beam --spec spec.exs
      mix muro.lower --from beam server.beam --print-muro
      mix muro.lower --from rust module.rs
      mix muro.lower --from rust module.rs -o module.muro
      mix muro.lower --from rust module.rs --laws module.laws -o module.muro

  `--fuel` (default #{Muro.Beam.default_fuel()}) bounds type-checking and
  callback normalization. `--max-states` (default
  #{Muro.Beam.default_max_states()}) bounds the reachable state search.
  Supported frontends: `beam`, `rust`. Anything outside a documented subset is
  refused with a message naming the construct. The manual pages are
  `manual/beam.md` and `manual/lower-rust.md`.
  """

  def run(args) do
    Mix.Tasks.Muro.ensure_started()
    Muro.CLI.Output.mix(Muro.CLI.Lower.run(args))
  end
end
