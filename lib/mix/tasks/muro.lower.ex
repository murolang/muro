defmodule Mix.Tasks.Muro.Lower do
  use Mix.Task

  @shortdoc "Lower a pure source module into a Muro book"

  @moduledoc """
  Lower a pure source module into a Muro book so laws stated about the
  lowered definitions can be checked by `mix muro.check`.

      mix muro.lower --from rust module.rs
      mix muro.lower --from rust module.rs -o module.muro
      mix muro.lower --from rust module.rs --laws module.laws -o module.muro

  Supported frontends: `rust`. Anything outside the documented subset is
  refused with a `line:col` message naming the construct. The manual page
  is `manual/lower-rust.md`.
  """

  def run(args) do
    Mix.Tasks.Muro.ensure_started()
    Muro.CLI.Output.mix(Muro.CLI.Lower.run(args))
  end
end
