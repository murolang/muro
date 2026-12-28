defmodule Muro.BeamFixtures.ReleaseOk do
  use GenServer

  @impl true
  def init(n), do: {:ok, n}

  @impl true
  def handle_call(:get, _from, n), do: {:reply, n, n}

  @impl true
  def handle_cast(:start, n) do
    Process.send_after(self(), :release, 0)
    {:noreply, n}
  end

  @impl true
  def handle_info(:release, n) when n > 1 do
    Process.send_after(self(), :release, 0)
    {:noreply, n - 1}
  end

  def handle_info(:release, n), do: {:noreply, n - 1}
end
