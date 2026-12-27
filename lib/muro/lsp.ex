defmodule Muro.Lsp do
  @moduledoc """
  Language Server Protocol server for `.muro` files.

  Speaks LSP over standard input and output using `Content-Length` framed
  JSON-RPC 2.0 messages, backed by Muro's parser (`Muro.Parser`), import
  loader (`Muro.Load`), checker (`Muro.Check`), and printer (`Muro.Print`).
  """

  alias Muro.Lsp.{Analyze, Server}

  @doc "Default debounce interval in milliseconds for `didChange` checks."
  def default_debounce_ms, do: Server.default_debounce_ms()

  @doc "Run the stdio LSP server until `exit` or EOF. Returns exit status 0 or 1."
  def run_stdio(opts \\ []), do: Server.run_stdio(opts)

  @doc "Analyze a document buffer in memory and return diagnostics, symbols, and metadata."
  def analyze(path, src, opts \\ []), do: Analyze.analyze(path, src, opts)
end
