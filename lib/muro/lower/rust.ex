defmodule Muro.Lower.Rust do
  @moduledoc """
  Lower a pure Rust module into a Muro book.

  Pipeline:
  1. `Muro.Lower.Rust.Lexer.tokenize/1`
  2. `Muro.Lower.Rust.Parser.parse/1`
  3. `Muro.Lower.Rust.Lowerer.lower/2`

  Anything outside the documented subset fails with a `line:col` refusal naming
  the construct.
  """

  alias Muro.Lower.Rust.{Lowerer, Parser}

  @spec lower(String.t(), keyword()) :: {:ok, String.t()} | {:error, String.t()}
  def lower(source, opts \\ []) when is_binary(source) and is_list(opts) do
    with {:ok, items} <- Parser.parse(source) do
      Lowerer.lower(items, opts)
    end
  end
end
