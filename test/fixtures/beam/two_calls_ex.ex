defmodule Muro.BeamFixtures.TwoCallsEx do
  use GenServer

  @impl true
  def init(s), do: {:ok, s}

  @impl true
  def handle_call(:one, _from, s), do: {:reply, :one, s}
  def handle_call(:two, _from, s), do: {:reply, :two, s}

  def handle_call(:go, _from, other) do
    GenServer.call(other, :one)
    r = GenServer.call(other, :two)
    {:reply, r, other}
  end

  @impl true
  def handle_cast(_msg, s), do: {:noreply, s}
end
