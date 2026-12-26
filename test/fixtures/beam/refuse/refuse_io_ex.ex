defmodule Muro.BeamFixtures.RefuseIoEx do
  use GenServer

  @impl true
  def init(s), do: {:ok, s}

  @impl true
  def handle_call(:ping, _from, s) do
    IO.puts("ping")
    {:reply, :pong, s}
  end
end
