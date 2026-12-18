defmodule Muro.BeamFixtures.CounterOk do
  use GenServer

  defstruct value: 0, history: []

  @impl true
  def init(n) when is_integer(n) and n >= 0 do
    {:ok, %__MODULE__{value: n, history: []}}
  end

  @impl true
  def handle_call({:inc, delta}, _from, state) when is_integer(delta) and delta > 0 do
    next = bump(state, delta)
    {:reply, {:ok, next.value}, next}
  end

  def handle_call(:get, _from, state) do
    {:reply, state.value, state}
  end

  @impl true
  def handle_cast({:inc, delta}, state) when is_integer(delta) and delta > 0 do
    {:noreply, bump(state, delta)}
  end

  defp bump(state, delta) do
    %{state | value: state.value + delta, history: [delta | state.history]}
  end
end
