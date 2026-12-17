defmodule Muro.CoreErlangTest do
  use ExUnit.Case, async: true

  # The book is one large mutual check. Under a full parallel suite it
  # exceeds the default 60s case timeout.
  @moduletag timeout: 600_000

  test "core-erlang/book.muro checks" do
    assert Muro.check_file("core-erlang/book.muro") == :ok
  end
end
