defmodule Muro.PrintTest do
  use ExUnit.Case, async: true

  alias Muro.{Parser, Print}

  test "offset_to_loc is 1-based line and column" do
    src = "ab\ncd"
    assert Print.offset_to_loc(src, 0) == {1, 1}
    assert Print.offset_to_loc(src, 2) == {1, 3}
    assert Print.offset_to_loc(src, 3) == {2, 1}
  end

  test "offset_to_loc keeps a trailing newline on the last line" do
    src = "ab\n\nc"
    assert Print.offset_to_loc(src, 3) == {2, 1}
    assert Print.offset_to_loc(src, 4) == {3, 1}
    assert Print.offset_to_loc(src, byte_size(src)) == {3, 2}
    src = "ab\n"
    assert Print.offset_to_loc(src, byte_size(src)) == {1, 3}
    assert Print.offset_to_loc("", 0) == {1, 1}
  end

  test "term prints binders and free variables by name" do
    names = ["n"]
    ty = {:idt, :nat, {:var, 0}, :ze}
    assert Print.term(ty, names) == "{n ≡ 0 : Nat}"
    assert Print.term({:pi, :affine, :nat, "n", {:var, 0}}, []) == "Π (n : Nat) → n"
  end

  test "hole_message lists the context oldest first" do
    gamma = [{:affine, :nat}]
    msg = Print.hole_message({2, 19}, gamma, ["n"], :nat)
    assert msg =~ "2:19: unsolved hole"
    assert msg =~ "expected: Nat"
    assert msg =~ "n : Nat"
  end

  # A content match walks the source in C and barely moves the
  # reduction counter. The cache has to hold the binary just asked about.
  test "a line index is not reused for an equal copy of the source" do
    src = String.duplicate("abcd\n", 2_000)
    copy = :binary.copy(src)
    assert src == copy
    refute :erts_debug.same(src, copy)

    assert Print.offset_to_loc(src, 0) == {1, 1}
    assert Print.offset_to_loc(copy, 6) == {2, 2}
    assert line_index_is?(copy)

    for off <- [0, 4, 5, 6, byte_size(copy) - 1, byte_size(copy)] do
      assert Print.offset_to_loc(copy, off) == prefix_loc(copy, off)
      assert Print.offset_to_loc(src, off) == prefix_loc(src, off)
    end
  end

  test "a parse does not leave its source in the line index" do
    src = String.duplicate("def f : run Nat := (suc 0)\n", 400)
    refute line_index_held?()

    assert {:ok, first} = Parser.parse(src)
    refute line_index_held?()

    copy = :binary.copy(src)
    assert {:ok, second} = Parser.parse(copy)
    refute line_index_held?()
    assert Enum.map(first, & &1.loc) == Enum.map(second, & &1.loc)
    assert length(first) == 400
    assert hd(first).loc == {1, 1}
    assert List.last(first).loc == {400, 1}
  end

  test "a nested parse restores the outer line index" do
    outer = String.duplicate("abc\n", 50)
    inner = "def h : run Nat := 0\n"
    assert Print.offset_to_loc(outer, 4) == {2, 1}

    assert {:ok, [d]} = Parser.parse(inner)
    assert d.loc == {1, 1}
    assert line_index_is?(outer)
    assert Print.offset_to_loc(outer, 4) == {2, 1}
    assert Print.offset_to_loc(outer, byte_size(outer)) == prefix_loc(outer, byte_size(outer))
  end

  # The prefix split the index replaced, to check lines and columns.
  defp line_index_held? do
    match?(
      {src, starts} when is_binary(src) and is_tuple(starts),
      Process.get({Muro.Print, :line_starts})
    )
  end

  defp line_index_is?(src) when is_binary(src) do
    case Process.get({Muro.Print, :line_starts}) do
      {cached, starts} when is_tuple(starts) -> :erts_debug.same(cached, src)
      _ -> false
    end
  end

  defp prefix_loc(src, offset) do
    n = min(max(offset, 0), byte_size(src))

    n =
      if n == byte_size(src) and n > 0 and binary_part(src, n - 1, 1) == "\n",
        do: n - 1,
        else: n

    parts = String.split(binary_part(src, 0, n), "\n")
    {length(parts), byte_size(List.last(parts)) + 1}
  end
end
