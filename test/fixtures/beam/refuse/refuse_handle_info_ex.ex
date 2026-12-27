defmodule Muro.BeamFixtures.RefuseHandleInfoEx do
  use GenServer

  @impl true
  def init(s), do: {:ok, s}

  @impl true
  def handle_call(:get, _from, s), do: {:reply, s, s}

  @impl true
  def handle_info(_msg, s), do: {:noreply, s}
end
