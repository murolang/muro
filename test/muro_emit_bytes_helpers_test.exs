defmodule Muro.EmitBytesHelpersTest do
  use ExUnit.Case, async: true

  # `Muro.Emit.emit_module/2` lowers `sliceUntil`, `sliceAfter`,
  # `slice`, and `sliceGet` to module helpers. These are the closures
  # the expression lowering still writes, and the helpers must agree
  # with them on every input.

  @book """
  def til : run Π (s : Slice) → Π (b : U8) → Slice :=
    λ (s : Slice) → λ (b : U8) → sliceUntil s b

  def aft : run Π (s : Slice) → Π (b : U8) → Slice :=
    λ (s : Slice) → λ (b : U8) → sliceAfter s b

  def sub : run Π (s : Slice) → Π (o : U64) → Π (n : U64) → Slice :=
    λ (s : Slice) → λ (o : U64) → λ (n : U64) → slice s o n

  def get : run Π (s : Slice) → Π (i : U64) → Opt U8 :=
    λ (s : Slice) → λ (i : U64) → sliceGet s i
  """

  defp ref_til(s, b) do
    case :binary.match(s, <<b>>) do
      :nomatch -> s
      {pos, _} -> :binary.part(s, 0, pos)
    end
  end

  defp ref_aft(s, b) do
    case :binary.match(s, <<b>>) do
      :nomatch -> <<>>
      {pos, 1} -> :binary.part(s, pos + 1, byte_size(s) - pos - 1)
    end
  end

  defp ref_sub(s, off, len) do
    n = byte_size(s)
    if off < 0 or len < 0 or off > n or len > n - off, do: <<>>, else: :binary.part(s, off, len)
  end

  defp ref_get(s, i),
    do: if(i >= 0 and i < byte_size(s), do: {:some, :binary.at(s, i)}, else: :none)

  setup_all do
    {:ok, book} = Muro.Parser.parse(@book)
    mod = Module.concat(Muro.EmitBytesProbe, "M#{System.unique_integer([:positive])}")
    src = Muro.Emit.emit_module(mod, Muro.Prelude.for_emit(book))
    [{^mod, _}] = Code.compile_string(src)

    on_exit(fn ->
      :code.purge(mod)
      :code.delete(mod)
    end)

    %{mod: mod, src: src}
  end

  test "the module calls helpers, not a search per closure", %{src: src} do
    for h <- ~w(muro_btil muro_baft muro_bsub muro_bget muro_bpos),
        do: assert(src =~ "defp #{h}(")

    refute src =~ ":binary.part"
    refute src =~ ":binary.at"
  end

  test "the helper names are reserved for runs" do
    for h <- ~w(muro_btil muro_baft muro_bsub muro_bget muro_bpos),
        do: assert(MapSet.member?(Muro.Emit.Helpers.runs(), h))
  end

  test "the helpers agree with the closures", %{mod: mod} do
    :rand.seed(:exsss, {7, 11, 13})

    inputs =
      for n <- Enum.to_list(0..40) ++ [63, 64, 65, 200, 4096], _ <- 1..4 do
        for _ <- 1..n//1, into: <<>>, do: <<Enum.random([10, 13, 32, 47, 63, 97, 98, 255, 0])>>
      end

    for s <- inputs do
      for b <- [0, 10, 13, 32, 47, 63, 97, 98, 99, 255] do
        assert mod.til(s, b) == ref_til(s, b)
        assert mod.aft(s, b) == ref_aft(s, b)
      end

      n = byte_size(s)

      for o <- Enum.uniq([0, 1, div(n, 2), n - 1, n, n + 1, n + 9]), o >= 0 do
        assert mod.get(s, o) == ref_get(s, o)

        for l <- Enum.uniq([0, 1, 3, n - o, n - o + 1, n + 5]), l >= 0 do
          assert mod.sub(s, o, l) == ref_sub(s, o, l)
        end
      end
    end
  end
end
