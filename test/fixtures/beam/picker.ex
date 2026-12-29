defmodule Muro.BeamFixtures.Picker do
  use GenServer

  @impl true
  def init(inv), do: {:ok, inv}

  @impl true
  def handle_cast({:buy, n}, inv) do
    case GenServer.call(inv, {:available, n}) do
      true -> GenServer.cast(inv, {:reserve, n})
      false -> :ok
    end

    {:noreply, inv}
  end

  def handle_cast({:buy_ok, n}, inv) do
    _ = GenServer.call(inv, {:reserve, n})
    {:noreply, inv}
  end
end
