defmodule Muro.RamanujanTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 600_000

  @book "examples/ramanujan.muro"
  @int 262_537_412_640_768_744
  @prefix "262537412640768743.99999999999925"
  @lo_prefix "262537412640768743.9999999999992500720049825225599919528261"
  @hi_prefix "262537412640768743.9999999999992500726254822511329652764644"

  # sha256 of the four stored naturals, each in decimal, each followed by LF:
  # low numerator, low denominator index, high numerator, high denominator index.
  # A stored rq posS n d denotes n / (d + 1).
  @interval_sha256 "5e7d2f47885d171f1d043e04d40ff76f1e1ebd912228369eafb3ce51a4c960a0"

  test "ramanujanAt(120, 16, 160) prints the prefix and stays below the integer" do
    mod = Module.concat(Muro, "RamanujanRun#{System.unique_integer([:positive])}")
    assert {:ok, src} = Muro.emit_file(@book, mod)
    [{^mod, _}] = compile_emitted(src)

    assert mod.ramSqrtPrec() == 120
    assert mod.ramPiPairs() == 16
    assert mod.ramExpSteps() == 160

    v = mod.ramanujanAt(120, 16, 160)
    assert {:iv, {:rq, :posS, lo_n, lo_d}, {:rq, :posS, hi_n, hi_d}} = v

    lo_den = lo_d + 1
    hi_den = hi_d + 1
    lo_text = decimal_prefix(lo_n, lo_den, 40)
    hi_text = decimal_prefix(hi_n, hi_den, 40)

    assert String.starts_with?(lo_text, @prefix)
    assert String.starts_with?(hi_text, @prefix)
    assert lo_text == @lo_prefix
    assert hi_text == @hi_prefix
    # The product of the two endpoint integers is past the host integer
    # limit. The decimal expansions separate, and the high end's integer
    # part is one below the bound.
    assert lo_text < hi_text
    assert div(hi_n, hi_den) == @int - 1
    assert rem(hi_n, hi_den) != 0

    canonical = "#{lo_n}\n#{lo_d}\n#{hi_n}\n#{hi_d}\n"
    hash = :crypto.hash(:sha256, canonical) |> Base.encode16(case: :lower)
    assert hash == @interval_sha256
  end

  # The emitted module keeps imported helpers that this book does not call.
  # Those unused-function warnings are the whole diagnostic list.
  defp compile_emitted(src) do
    {modules, diagnostics} =
      Code.with_diagnostics(fn ->
        Code.compile_string(src)
      end)

    unexpected =
      for %{severity: :warning, message: message} <- diagnostics,
          not String.contains?(to_string(message), "is unused"),
          do: to_string(message)

    assert unexpected == []
    modules
  end

  defp decimal_prefix(num, den, places) do
    int = div(num, den)

    {rev, _} =
      Enum.reduce(1..places, {[], rem(num, den)}, fn _, {digits, rest} ->
        scaled = rest * 10
        {[div(scaled, den) | digits], rem(scaled, den)}
      end)

    frac = rev |> Enum.reverse() |> Enum.map(&Integer.to_string/1) |> Enum.join()
    "#{int}.#{frac}"
  end
end
