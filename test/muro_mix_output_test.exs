defmodule Muro.MixOutputTest do
  use ExUnit.Case, async: false

  alias Muro.Test.MixOutput

  test "drops a leading project header" do
    assert MixOutput.drop_project_headers("==> muro\nMuro v1\n") == "Muro v1\n"
  end

  test "drops several project headers" do
    text = "==> muro\n==> other\nfirst\n==> muro\nsecond\n"
    assert MixOutput.drop_project_headers(text) == "first\nsecond\n"
  end

  test "leaves ordinary lines alone" do
    text = "Muro v1\nAll terms check.\n"
    assert MixOutput.drop_project_headers(text) == text
    assert MixOutput.drop_project_headers("==>muro\n") == "==>muro\n"
  end

  test "handles an empty string" do
    assert MixOutput.drop_project_headers("") == ""
  end
end
