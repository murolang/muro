defmodule Muro.Test.MixOutput do
  @moduledoc """
  Helpers for tests that capture what a `Mix.Tasks.Muro.*` task prints.

  `Mix.Shell.IO.info` prints a project header line, `==> <app>`, the first
  time the shell is used after another project has taken it. Which test ran
  before decides whether a capture sees that line, so tests drop every line
  that starts with `==> ` before they compare the output.
  """

  @doc "Drops every line that starts with `==> ` from captured output."
  def drop_project_headers(text) when is_binary(text) do
    text
    |> String.split("\n")
    |> Enum.reject(&String.starts_with?(&1, "==> "))
    |> Enum.join("\n")
  end
end
