defmodule Muro.BeamFixtures.CallShapesEx do
  use GenServer

  @impl true
  def init(s), do: {:ok, s}

  @impl true
  def handle_call({:echo, msg}, _from, s), do: {:reply, msg, [{:echo, msg} | s]}

  def handle_call({:send_then, other}, _from, s) do
    :erlang.send(other, :hi)
    r = GenServer.call(other, {:echo, :ping})
    :erlang.send(other, :bye)
    {:reply, r, s}
  end

  def handle_call({:nested, a, b, other}, _from, s) do
    case a do
      true ->
        case b do
          true ->
            r = GenServer.call(other, {:echo, :ping})
            {:reply, r, s}

          false ->
            {:reply, :inner, s}
        end

      false ->
        {:reply, :outer, s}
    end
  end

  def handle_call({:pair, other}, _from, s) do
    a = GenServer.call(other, {:echo, :one})
    b = GenServer.call(other, {:echo, :two})
    {:reply, {a, b}, s}
  end

  def handle_call(msg, _from, s), do: {:reply, msg, [{:call, msg} | s]}

  @impl true
  def handle_cast({:ask, other}, _s) do
    r = GenServer.call(other, {:echo, :ping})
    {:noreply, {:asked, r}}
  end

  def handle_cast(msg, s), do: {:noreply, [{:cast, msg} | s]}

  @impl true
  def handle_info({:ask, other}, _s) do
    r = GenServer.call(other, {:echo, :ping})
    {:noreply, {:asked, r}}
  end

  def handle_info(msg, s), do: {:noreply, [{:info, msg} | s]}
end
