defmodule Muro.ParserScaleTest do
  use ExUnit.Case, async: true

  test "a keyword glued to an arrow stays that keyword" do
    assert {:ok, [arrow]} = Muro.Parser.parse("def id : run Nat->Nat := lam (x : Nat) -> x\n")
    assert arrow.type == {:pi, :affine, :nat, "_", :nat}
    assert arrow.body == {:lam, :affine, :nat, "x", {:var, "x"}}

    assert {:ok, [spaced]} = Muro.Parser.parse("def id : run Nat -> Nat := lam (x : Nat) -> x\n")
    assert spaced.type == {:pi, :affine, :nat, "_", :nat}
  end

  test "a hyphenated name stays one name" do
    assert {:ok, [d]} = Muro.Parser.parse("def f : run Nat := board-same\n")
    assert d.body == {:var, "board-same"}
  end

  test "a bare f32 is a name and f32 1.0 is a literal" do
    assert {:ok, [name]} = Muro.Parser.parse("def f : run Nat := f32\n")
    assert name.body == {:var, "f32"}

    assert {:ok, [lit]} = Muro.Parser.parse("def f : run F32 := f32 1.0\n")
    assert lit.type == :f32ty
    assert lit.body == {:f32, {:flit, 1_065_353_216}, []}
  end

  test "a hole, a nil, and a nested successor keep their terms" do
    assert {:ok, [hole]} = Muro.Parser.parse("def f : run Nat := ?\n")
    assert hole.body == {:hole, {1, 20}}

    assert {:ok, [empty]} = Muro.Parser.parse("def f : run Nat := []\n")
    assert empty.body == {:var, "nil"}

    assert {:ok, [nested]} = Muro.Parser.parse("def f : run Nat := (suc (suc 0))\n")
    assert nested.body == {:su, {:su, :ze}}
  end

  # queens8 is a right-nested cons a couple of thousand deep. Walking the
  # whole span stack on every node made doubling the depth much more than
  # double the time. The bound is a ratio, so a slow machine still passes.
  test "a right-nested cons parses near linearly in its depth" do
    small = nested(2_000)
    large = nested(4_000)
    assert {:ok, _} = Muro.Parser.parse(small)
    assert {:ok, _} = Muro.Parser.parse(large)

    small_us = median_us(fn -> Muro.Parser.parse(small) end)
    large_us = median_us(fn -> Muro.Parser.parse(large) end)

    assert large_us <= small_us * 2.5
  end

  defp nested(n) do
    parts = Enum.map(1..n, fn i -> ["(cons ", Integer.to_string(rem(i, 8)), " "] end)
    IO.iodata_to_binary(["def xs : run List Nat := ", parts, "nil", List.duplicate(")", n), "\n"])
  end

  defp median_us(fun) do
    for(_ <- 1..7, do: elem(:timer.tc(fun), 0))
    |> Enum.sort()
    |> Enum.at(3)
  end
end
