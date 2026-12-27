defmodule Muro.BeamFixtures.CounterBug do
  use GenServer

  defstruct value: 0, writes: 0

  @impl true
  def init(n) when is_integer(n) and n >= 0 do
    {:ok, %__MODULE__{value: n, writes: 0}}
  end

  @impl true
  def handle_call(:get, _from, %__MODULE__{value: v} = state) do
    {:reply, v, state}
  end

  def handle_call({:put, v}, _from, state) when is_integer(v) do
    {:reply, :ok, %{state | value: v, writes: state.writes + 1}}
  end

  @impl true
  def handle_cast(:touch, state) do
    {:noreply, %{state | writes: state.writes + 1}}
  end
end
