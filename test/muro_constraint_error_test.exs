defmodule Muro.ConstraintErrorTest do
  use ExUnit.Case, async: true

  test "constructor evidence refusal names the constructor, field, constraint, values, and argument position" do
    src = """
    import "std:le.muro"

    data Item : Type where
      item : Π (start : Nat) → Π (stop : Nat) → Π (count : Nat) →
             Π (ordered : Le (suc start) stop) → Π (positive : Le 1 count) → Item

    def badPos : run Item := item 1 5 0 tt tt
    def badOrd : run Item := item 5 1 3 tt tt
    """

    dir = tmp_dir()
    path = Path.join(dir, "item_bad.muro")
    File.write!(path, src)

    assert {:error, msg} = Muro.check_file(path)

    # Line 7: `def badPos : run Item := item 1 5 0 tt tt` — second `tt` is at col 40
    assert msg =~
             "#{path}:7:40: badPos body: item field positive: Le 1 count is false at count = 0 (cannot convert Unit ≁ Empty)"

    # Line 8: `def badOrd : run Item := item 5 1 3 tt tt` — first `tt` is at col 37
    assert msg =~
             "#{path}:8:37: badOrd body: item field ordered: Le suc(start) stop is false at start = 5, stop = 1 (cannot convert Unit ≁ Empty)"

    # Verify --json reports the exact argument position on each failing def
    {:exit, 1, json_out, []} = Muro.CLI.Check.run(["--json", path])
    {:ok, doc} = JSON.decode(json_out)
    [file_doc] = doc["files"]
    defs = Map.new(file_doc["definitions"], &{&1["name"], &1})

    [pos_msg] = defs["badPos"]["messages"]
    assert defs["badPos"]["status"] == "failed"
    assert pos_msg["range"]["start"] == %{"line" => 7, "column" => 40}
    assert pos_msg["text"] =~ "item field positive: Le 1 count is false at count = 0"

    [ord_msg] = defs["badOrd"]["messages"]
    assert defs["badOrd"]["status"] == "failed"
    assert ord_msg["range"]["start"] == %{"line" => 8, "column" => 37}

    assert ord_msg["text"] =~
             "item field ordered: Le suc(start) stop is false at start = 5, stop = 1"
  end

  test "erased evidence field refusal also names the field and points to the argument" do
    src = """
    import "std:le.muro"

    data Span : Type where
      span : Π (start : Nat) → Π (stop : Nat) → Π (- ord : Le (suc start) stop) → Span

    def bad : run Span := span 5 2 tt
    """

    dir = tmp_dir()
    path = Path.join(dir, "erased_bad.muro")
    File.write!(path, src)

    assert {:error, msg} = Muro.check_file(path)

    assert msg =~
             "#{path}:6:32: bad body: span field ord: Le suc(start) stop is false at start = 5, stop = 2 (cannot convert Unit ≁ Empty)"
  end

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_cerr_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
