defmodule Muro.CheckScaleTest do
  # The reduction count covers the whole VM. This case runs alone, after
  # the async cases, so the count belongs to this check.
  use ExUnit.Case, async: false

  test "checking independent definitions grows in proportion to the book" do
    # Both books have more definitions than schedulers, so both use the
    # same number of groups. Four times as many definitions used to copy
    # the book four times as often and scan a book four times as wide,
    # about sixteen times the reductions. The bound is eight times the
    # smaller count, twice a linear pass.
    small_n = max(System.schedulers_online() * 4, 200)
    large_n = small_n * 4
    small = refls(small_n)
    large = refls(large_n)

    assert Muro.Check.check_sig(small) == :ok
    assert Muro.Check.check_sig(large) == :ok

    small_r = median_reds(small)
    large_r = median_reds(large)

    assert large_r < small_r * 8,
           "reductions #{large_r} for #{large_n} definitions, #{small_r} for #{small_n}"
  end

  defp median_reds(book) do
    1..3
    |> Enum.map(fn _ -> reductions(fn -> :ok = Muro.Check.check_sig(book) end) end)
    |> Enum.sort()
    |> Enum.at(1)
  end

  defp reductions(fun) do
    {before, _} = :erlang.statistics(:reductions)
    fun.()
    {after_, _} = :erlang.statistics(:reductions)
    after_ - before
  end

  defp refls(n) do
    for i <- 1..n do
      %{
        name: "p#{i}",
        mode: :evidence,
        type: {:idt, :nat, :ze, :ze},
        body: :rfl,
        loc: {i, 1}
      }
    end
  end
end
