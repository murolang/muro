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
  # double the work. The work is counted in reductions of the parsing
  # process, not in wall-clock time, so a busy machine does not change it.
  # A fresh process parses once, so compile and load costs stay out.
  # The depths are 8000 and 16000: at 2000 and 4000 the old quadratic
  # span walk is too small a share of the reductions to cross 2.5.
  test "a right-nested cons parses near linearly in its depth" do
    small = nested(8_000)
    large = nested(16_000)
    assert {:ok, _} = Muro.Parser.parse(small)
    assert {:ok, _} = Muro.Parser.parse(large)

    small_r = best_reductions(fn -> Muro.Parser.parse(small) end)
    large_r = best_reductions(fn -> Muro.Parser.parse(large) end)

    assert large_r <= small_r * 2.5,
           "depth 8000: #{small_r} reductions, depth 16000: #{large_r} reductions"
  end

  defp best_reductions(fun) do
    Enum.min(for _ <- 1..5, do: reductions(fun))
  end

  defp reductions(fun) do
    parent = self()

    {pid, ref} =
      spawn_monitor(fn ->
        {:reductions, before} = Process.info(self(), :reductions)
        result = fun.()
        {:reductions, later} = Process.info(self(), :reductions)
        send(parent, {:reductions, self(), later - before, result})
      end)

    receive do
      {:reductions, ^pid, n, {:ok, _}} ->
        receive do
          {:DOWN, ^ref, :process, ^pid, _} -> n
        end

      {:DOWN, ^ref, :process, ^pid, reason} ->
        flunk("the parsing process exited: #{inspect(reason)}")
    end
  end

  defp nested(n) do
    parts = Enum.map(1..n, fn i -> ["(cons ", Integer.to_string(rem(i, 8)), " "] end)
    IO.iodata_to_binary(["def xs : run List Nat := ", parts, "nil", List.duplicate(")", n), "\n"])
  end
end
