defmodule Muro.RealTrigTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 180_000

  @book "examples/real_trig.muro"

  test "real_trig.muro checks with zero axioms or holes and proves all trig theorems" do
    assert Muro.check_file(@book) == :ok
    assert Muro.Check.axiom_lines() == []

    assert {:ok, parsed} = Muro.Parser.parse(File.read!(@book))
    refute Enum.any?(parsed, &(&1[:kind] == :axiom))
    refute has_hole?(parsed)

    for name <- ~w(
          alt-trap
          cos-term-dec sin-term-dec
          cos-term-le-powHalf sin-term-le-powHalf
          cos-taylor2-bracket sin-taylor3-bracket
          cos-taylor2-rem-scale sin-taylor3-rem-scale
          cos-tail-in-bracket sin-tail-in-bracket
          cos-bracket-ordered sin-bracket-ordered
          cos-bracket-nested sin-bracket-nested
          cos-bracket-width sin-bracket-width
          cos-cauchy sin-cauchy
          cosEvReal sinEvReal
          cos-proj-ok sin-proj-ok
          cos-zero-0 sin-zero-0 cos-zero-1 sin-zero-1
          cos-fifth-above-097 sin-third-above-quarter sin-neg-third-below-zero
          cos-zero-near-one cos-zero-absle-one
        ) do
      defn = Enum.find(parsed, &(&1[:name] == name))
      assert %{mode: :evidence, body: body} = defn, "missing #{name} in #{@book}"
      assert body != nil
    end
  end

  test "cosAt and sinAt enclose :math.cos and :math.sin at CartPole angles and shrink with precision" do
    mod = Module.concat(Muro, "RealTrigRun#{System.unique_integer([:positive])}")
    assert {:ok, src} = Muro.emit_file(@book, mod)
    refute_evidence(src)

    # holdCosF32 and holdSinF32 erase every Cauchy/evidence parameter, delegating to hold(x).
    assert src =~ ~r/def holdCosF32\(x(\d+)\) do\n\s+hold\(x\1\)\n/
    assert src =~ ~r/def holdSinF32\(x(\d+)\) do\n\s+hold\(x\1\)\n/
    assert src =~ ~r/def hold\(x(\d+)\) do\n\s+x\1\n/
    refute src =~ ~r/def holdCosF32\([^)]*,/
    refute src =~ ~r/def holdSinF32\([^)]*,/

    Code.eval_string(src)
    assert apply(mod, :holdCosF32, [:sample]) == :sample
    assert apply(mod, :holdSinF32, [:sample]) == :sample

    # Test angles in [-1, 1] including 0, PoleInv boundary 380/2048,
    # 12 deg threshold 429/2048, negative angles, and +-1/3.
    angles = [
      {{:rq, :posS, 0, 0}, 0.0},
      {{:rq, :posS, 380, 2047}, 380 / 2048},
      {{:rq, :negS, 380, 2047}, -380 / 2048},
      {{:rq, :posS, 429, 2047}, 429 / 2048},
      {{:rq, :negS, 429, 2047}, -429 / 2048},
      {{:rq, :posS, 1, 2}, 1 / 3},
      {{:rq, :negS, 1, 2}, -1 / 3}
    ]

    for {rq_x, x} <- angles do
      true_cos = :math.cos(x)
      true_sin = :math.sin(x)

      cos_widths =
        for k <- 0..3 do
          {lo, hi} = decode_iv(apply(mod, :cosAt, [k, rq_x]))
          assert lo <= true_cos + 1.0e-15, "cos lower bound failed at x=#{x} k=#{k}"
          assert true_cos <= hi + 1.0e-15, "cos upper bound failed at x=#{x} k=#{k}"
          hi - lo
        end

      sin_widths =
        for k <- 0..3 do
          {lo, hi} = decode_iv(apply(mod, :sinAt, [k, rq_x]))
          assert lo <= true_sin + 1.0e-15, "sin lower bound failed at x=#{x} k=#{k}"
          assert true_sin <= hi + 1.0e-15, "sin upper bound failed at x=#{x} k=#{k}"
          hi - lo
        end

      # Brackets narrow monotonically as precision increases.
      assert Enum.zip(cos_widths, tl(cos_widths)) |> Enum.all?(fn {a, b} -> b <= a + 1.0e-15 end)
      assert Enum.zip(sin_widths, tl(sin_widths)) |> Enum.all?(fn {a, b} -> b <= a + 1.0e-15 end)
      assert List.last(cos_widths) < 1.0e-3
      assert List.last(sin_widths) < 1.0e-3
    end
  end

  test "promoting EvReal or cos-cauchy to run is refused" do
    assert {:error, msg1} =
             check("""
             def badReal : run EvReal := cosEvReal 1 4 tt
             """)

    assert msg1 =~ "no promotion"

    assert {:error, msg2} =
             check("""
             def badArg : run Π (r : EvReal) → Nat :=
               λ (r : EvReal) → r
             """)

    assert msg2 =~ "no promotion"
  end

  defp decode_iv({:iv, lo, hi}), do: {decode_rq(lo), decode_rq(hi)}
  defp decode_iv({:pt, v}), do: {decode_rq(v), decode_rq(v)}

  defp decode_rq({:rq, :posS, n, d}), do: n / (d + 1)
  defp decode_rq({:rq, :negS, n, d}), do: -n / (d + 1)

  defp refute_evidence(src) do
    for name <-
          ~w(EvReal cosEvReal sinEvReal cos-cauchy sin-cauchy cos-proj-ok sin-proj-ok alt-trap) do
      refute src =~ name, name
    end
  end

  defp check(src) do
    dir = Path.join(System.tmp_dir!(), "muro-real-trig-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, "case.muro")
    book = Path.expand(@book)
    File.write!(path, "import \"#{book}\"\n\n" <> src)
    Muro.check_file(path)
  end

  defp has_hole?({:hole, _}), do: true
  defp has_hole?(:hole), do: true
  defp has_hole?(t) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.any?(&has_hole?/1)
  defp has_hole?(l) when is_list(l), do: Enum.any?(l, &has_hole?/1)
  defp has_hole?(m) when is_map(m), do: m |> Map.values() |> Enum.any?(&has_hole?/1)
  defp has_hole?(_), do: false
end
