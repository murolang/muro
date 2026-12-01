defmodule Muro.EmitSchedDeterminismTest do
  # A map past 32 keys iterates in the order of its keys' hashes. The hash
  # of an atom follows the atom table, which depends on the order those
  # atoms were interned, and in a compiler VM that order depends on how
  # the runtime booted (`+S`). `Muro.IR.Share` used to pick the first of
  # several equal-size hoist candidates from such a map, so the same book
  # could emit different C under different scheduler counts.
  #
  # Two fresh VMs intern 40 callee names in opposite orders, then share one
  # term that repeats each of those equal-size calls. The shared image must
  # be the same bytes. The atoms cannot be interned in this process: an
  # atom table cannot be undone.
  use ExUnit.Case, async: false

  @tag timeout: 30_000
  test "Share hoists equal-size calls in an order independent of the atom table" do
    fwd = share_digest(:fwd)
    rev = share_digest(:rev)
    assert fwd == rev
  end

  defp share_digest(order) do
    paths =
      Mix.Project.build_path()
      |> Path.join("lib/*/ebin")
      |> Path.wildcard()
      |> Enum.flat_map(&["-pa", &1])

    {out, status} =
      System.cmd(
        System.find_executable("elixir"),
        paths ++ ["-e", script()],
        env: [{"MURO_DET_ORDER", Atom.to_string(order)}],
        stderr_to_stdout: true
      )

    assert status == 0, "Share under #{order} intern order failed:\n#{out}"

    case Regex.run(~r/MURO_DET_DIGEST=([0-9a-f]{64})/, out) do
      [_, digest] -> digest
      _ -> flunk("no digest under #{order} intern order:\n#{out}")
    end
  end

  defp script do
    """
    range = if System.get_env("MURO_DET_ORDER") == "rev", do: 39..0//-1, else: 0..39

    names =
      for i <- range do
        String.to_atom("muro_hoist_det_" <> String.pad_leading(Integer.to_string(i), 2, "0"))
      end

    names = Enum.sort(names)
    {:ok, _} = Application.ensure_all_started(:muro)

    leaves =
      Enum.map(names, fn n ->
        %{name: n, params: [{"s", :u64, :reuse}], ret: :u64, body: {:var, "s"}}
      end)

    body =
      Enum.reduce(names, {:wrd, :u64, {:lit, :u64, 0}, []}, fn n, acc ->
        c = {:call, n, [{:var, "s"}]}
        {:wrd, :u64, :addi, [{:wrd, :u64, :addi, [c, c]}, acc]}
      end)

    host = %{name: "host", params: [{"s", :u64, :reuse}], ret: :u64, body: body}
    shared = Muro.IR.Share.funs(leaves ++ [host], inline: false)
    out = Enum.find(shared, &(&1.name == "host")).body
    digest = Base.encode16(:crypto.hash(:sha256, :erlang.term_to_binary(out, [:deterministic])), case: :lower)
    IO.write("MURO_DET_DIGEST=" <> digest)
    """
  end
end
