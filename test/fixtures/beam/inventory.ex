defmodule Muro.BeamFixtures.Inventory do
  use GenServer

  @impl true
  def init(n), do: {:ok, n}

  @impl true
  def handle_call({:available, n}, _from, s), do: {:reply, s >= n, s}

  def handle_call({:reserve, n}, _from, s) when s >= n, do: {:reply, :ok, s - n}
  def handle_call({:reserve, _n}, _from, s), do: {:reply, :empty, s}

  @impl true
  def handle_cast({:reserve, n}, s), do: {:noreply, s - n}
end
