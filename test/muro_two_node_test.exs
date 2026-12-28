# Distribution is probed while this file compiles. ExUnit reads the skip
# tag before the test runs, and a setup return cannot skip it later.
defmodule Muro.TwoNodeDist do
  @moduledoc false

  def skip_reason do
    case probe() do
      :ok -> nil
      {:skip, reason} -> reason
    end
  end

  defp probe do
    with :ok <- epmd() do
      if Node.alive?() do
        :ok
      else
        name = :"muro_two_node_probe_#{System.unique_integer([:positive])}@127.0.0.1"

        case :net_kernel.start([name, :longnames]) do
          {:ok, _} ->
            :net_kernel.stop()
            :ok

          {:error, {:already_started, _}} ->
            :ok

          {:error, reason} ->
            {:skip, "distribution did not start: #{inspect(reason)}"}
        end
      end
    end
  end

  defp epmd do
    case System.cmd("epmd", ["-daemon"], stderr_to_stdout: true) do
      {_, 0} ->
        :ok

      {out, _} ->
        case System.cmd("epmd", ["-names"], stderr_to_stdout: true) do
          {_, 0} -> :ok
          _ -> {:skip, "epmd is not available: #{String.trim(out)}"}
        end
    end
  rescue
    e in ErlangError -> {:skip, "epmd is not available: #{Exception.message(e)}"}
  end
end

defmodule Muro.TwoNodeTest do
  use ExUnit.Case, async: false

  alias Muro.Emit

  @dist_skip Muro.TwoNodeDist.skip_reason()

  @trace [
    {:buyer, :seller, :title, 7},
    {:seller, :buyer, :price, 12},
    {:buyer, :accept},
    {:buyer, :seller, :accept}
  ]

  setup do
    on_exit(fn ->
      for mod <- [
            TwoNodesOtp,
            TwoNodesOtp.Buyer,
            TwoNodesOtp.Seller,
            TwoNodes,
            TwoNodes.Quote,
            TwoNodes.Buy,
            TwoNodes.Sell,
            RemoteMeetOtp,
            RemoteMeetOtp.Ask,
            RemoteMeetOtp.Answer
          ] do
        :code.purge(mod)
        :code.delete(mod)
      end
    end)

    :ok
  end

  test "open, introduce, and go are emitted only for a placed choreography" do
    src = otp!("examples/two-nodes.muro", "two-nodes")
    assert src =~ "def open do"
    assert src =~ "def introduce(pid, peer) when is_pid(pid) and is_pid(peer)"
    assert src =~ "def go(pid) when is_pid(pid)"
    assert src =~ "GenServer.start(TwoNodesOtp, {"
    assert count(src, "def init({skel, :open})") == 1
    assert count(src, "def handle_call({:muro_peer, peer}") == 1

    {:ok, book} = Muro.Load.file("examples/two-nodes.muro")
    book = Muro.Prelude.for_emit(book)
    {:ok, outline} = Emit.Otp.outline(book, "two-nodes")
    assert "def open()" in outline.clauses
    assert "def introduce(pid, peer) when is_pid(pid) and is_pid(peer)" in outline.clauses
    assert "def go(pid) when is_pid(pid)" in outline.clauses

    for path <- ~w(examples/ping.muro examples/located.muro examples/two-phase-commit.muro) do
      other = otp!(path, Path.basename(path, ".muro"))
      refute other =~ "def open do", path
      refute other =~ "def introduce(", path
      refute other =~ "def go(", path
    end

    ping = otp!("examples/ping.muro", "ping")
    refute ping =~ "muro_peer"
    located = otp!("examples/located.muro", "located")
    refute located =~ "GenServer.call"
  end

  test "a placed choreography that also meets does not define the peer handshake twice" do
    dir = tmp!()
    path = Path.join(dir, "remote-meet.muro")

    File.write!(path, """
    choreography quote
      roles buyer, seller
      buyer -> seller : title Nat

    place desk := node a

    session buy := seen buyer with seller in quote

    session sell := seen seller with buyer in quote

    conform ask : buy := put 7 done

    conform answer : sell := get Nat done

    meet trade : ask with answer

    def kept : run Nat := 0
    """)

    src = otp!(path, "remote-meet")
    assert count(src, "def init({skel, :open})") == 1
    assert count(src, "def handle_call({:muro_peer, peer}") == 1
    assert src =~ "def introduce(pid, peer) when is_pid(pid) and is_pid(peer)"
    assert src =~ "def open do"
    Code.compile_string(src)
    assert {:ok, left, right, lref, rref} = apply(RemoteMeetOtp, :trade, [])
    assert_receive {:DOWN, ^lref, :process, ^left, :normal}, 5_000
    assert_receive {:DOWN, ^rref, :process, ^right, :normal}, 5_000
  end

  test "buyer and seller finish on one node and the monitor accepts the trace" do
    compile_pair!()
    {events, breason, sreason} = run_local!()
    assert breason == :normal
    assert sreason == :normal
    assert monitor_events(events) == @trace
    assert apply(Module.concat(TwoNodes, Quote), :check_trace, [@trace, [complete: true]]) == :ok
  end

  @tag :distributed
  @tag skip: @dist_skip
  test "one role on each node finishes and the monitor accepts the trace" do
    compile_pair!()
    {peer, pnode, stop_kernel} = start_peer!()

    try do
      assert pnode in Node.list(:connected) or Node.connect(pnode)
      :ok = :erpc.call(pnode, :code, :add_paths, [:code.get_path()])
      assert {:ok, _} = :erpc.call(pnode, :application, :ensure_all_started, [:elixir])
      assert is_list(:erpc.call(pnode, Code, :compile_string, [otp_src!()]))

      seller_mod = Module.concat(TwoNodesOtp, Seller)
      buyer_mod = Module.concat(TwoNodesOtp, Buyer)
      {:ok, seller} = :erpc.call(pnode, seller_mod, :open, [])
      assert node(seller) == pnode
      {:ok, buyer} = apply(buyer_mod, :open, [])
      assert node(buyer) == node()

      :ok = apply(TwoNodesOtp, :introduce, [buyer, seller])
      :ok = apply(TwoNodesOtp, :introduce, [seller, buyer])
      :erlang.trace(buyer, true, [:send, :receive])
      {:ok, _, sref} = apply(TwoNodesOtp, :go, [seller])
      {:ok, _, bref} = apply(TwoNodesOtp, :go, [buyer])

      {events, breason, sreason} = await_both(buyer, bref, sref)
      assert breason == :normal
      assert sreason == :normal
      assert monitor_events(events) == @trace
      quote_mod = Module.concat(TwoNodes, Quote)

      assert apply(quote_mod, :check_trace, [monitor_events(events), [complete: true]]) ==
               :ok
    after
      :peer.stop(peer)
      if stop_kernel and Node.alive?(), do: :net_kernel.stop()
    end
  end

  defp compile_pair! do
    Code.compile_string(otp_src!())
    {:ok, elixir} = Muro.emit_file("examples/two-nodes.muro", TwoNodes)
    Code.compile_string(elixir)
  end

  defp otp_src! do
    otp!("examples/two-nodes.muro", "two-nodes")
  end

  defp otp!(path, stem) do
    {:ok, book} = Muro.Load.file(path)
    book = Muro.Prelude.for_emit(book)
    assert {:ok, src} = Emit.Otp.render(book, stem)
    src
  end

  defp run_local! do
    seller_mod = Module.concat(TwoNodesOtp, Seller)
    buyer_mod = Module.concat(TwoNodesOtp, Buyer)
    {:ok, seller} = apply(seller_mod, :open, [])
    {:ok, buyer} = apply(buyer_mod, :open, [])
    :ok = apply(TwoNodesOtp, :introduce, [buyer, seller])
    :ok = apply(TwoNodesOtp, :introduce, [seller, buyer])
    :erlang.trace(buyer, true, [:send, :receive])
    {:ok, _, sref} = apply(TwoNodesOtp, :go, [seller])
    {:ok, _, bref} = apply(TwoNodesOtp, :go, [buyer])
    await_both(buyer, bref, sref)
  end

  defp await_both(buyer, bref, sref) do
    await_both(buyer, bref, sref, [], nil, nil)
  end

  defp await_both(_buyer, _bref, _sref, events, breason, sreason)
       when not is_nil(breason) and not is_nil(sreason) do
    {Enum.reverse(events), breason, sreason}
  end

  defp await_both(buyer, bref, sref, events, breason, sreason) do
    receive do
      {:trace, ^buyer, :send, msg, _to} ->
        await_both(buyer, bref, sref, [{:send, msg} | events], breason, sreason)

      {:trace, ^buyer, :receive, msg} ->
        await_both(buyer, bref, sref, [{:receive, msg} | events], breason, sreason)

      {:DOWN, ^bref, :process, _, reason} ->
        await_both(buyer, bref, sref, events, reason, sreason)

      {:DOWN, ^sref, :process, _, reason} ->
        await_both(buyer, bref, sref, events, breason, reason)
    after
      5_000 ->
        flunk("timed out waiting for both roles: #{inspect({breason, sreason, events})}")
    end
  end

  defp monitor_events(events) do
    Enum.flat_map(events, fn
      {:send, {:muro, _, n}} when is_integer(n) -> [{:buyer, :seller, :title, n}]
      {:receive, {:muro, _, n}} when is_integer(n) -> [{:seller, :buyer, :price, n}]
      {:send, {:muro_pick, _, :b0}} -> [{:buyer, :accept}]
      {:send, {:muro, _, :tt}} -> [{:buyer, :seller, :accept}]
      _ -> []
    end)
  end

  defp start_peer! do
    {stop_kernel, cookie} =
      if Node.alive?() do
        {false, :erlang.get_cookie()}
      else
        name = :"muro_desk_#{System.unique_integer([:positive])}@127.0.0.1"
        {:ok, _} = :net_kernel.start([name, :longnames])
        cookie = :muro_two_node
        :erlang.set_cookie(node(), cookie)
        {true, cookie}
      end

    [_, host] = String.split(Atom.to_string(node()), "@", parts: 2)

    {:ok, peer, pnode} =
      :peer.start_link(%{
        name: :"muro_shop_#{System.unique_integer([:positive])}",
        host: String.to_charlist(host),
        longnames: :net_kernel.longnames(),
        args: [~c"-setcookie", Atom.to_charlist(cookie)]
      })

    {peer, pnode, stop_kernel}
  end

  defp count(src, needle) do
    src |> String.split(needle) |> length() |> Kernel.-(1)
  end

  defp tmp! do
    dir = Path.join(System.tmp_dir!(), "muro-two-node-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
