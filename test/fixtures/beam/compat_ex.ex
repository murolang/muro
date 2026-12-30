defmodule Muro.BeamFixtures.CompatEx do
  use GenServer

  defstruct [:stock, :items]

  @impl true
  def init(n) do
    {:ok, %__MODULE__{stock: n, items: [1, 2, 3]}}
  end

  defp double(x), do: x * 2
  defp pos?(x), do: x > 0
  defp add(x, acc), do: x + acc

  @impl true
  def handle_call(:read_field, _from, s) do
    {:reply, s.stock, s}
  end

  def handle_call({:set_stock, n}, _from, %__MODULE__{} = s) do
    {:reply, :ok, %__MODULE__{s | stock: n}}
  end

  def handle_call({:map_upd, m, v}, _from, s) do
    {:reply, %{m | a: v}, s}
  end

  def handle_call({:bool_ops, a, b}, _from, s) do
    r1 = a and b
    r2 = a or b
    r3 = if a && b, do: :both, else: :not_both
    r4 = !a || b
    {:reply, {r1, r2, r3, r4}, s}
  end

  def handle_call({:cond_bool, x}, _from, s) do
    r =
      cond do
        x == 1 -> :one
        x == 2 -> :two
      end

    {:reply, r, s}
  end

  def handle_call({:cond_truthy, x}, _from, s) do
    r =
      cond do
        x -> :truthy
      end

    {:reply, r, s}
  end

  def handle_call({:guard_check, x, y}, _from, s)
      when (is_integer(x) and x > 0) or (is_integer(y) and div(10, y) > 1) do
    {:reply, :yes, s}
  end

  def handle_call({:guard_check, _, _}, _from, s) do
    {:reply, :no, s}
  end

  def handle_call({:in_items, x}, _from, s) do
    {:reply, x in s.items, s}
  end

  def handle_call(:enum_summary, _from, s) do
    xs = s.items
    mapped = Enum.map(xs, &double/1)
    filtered = Enum.filter(xs, &pos?/1)
    summed = Enum.sum(mapped)
    folded = Enum.reduce(filtered, s.stock, &add/2)
    {:reply, {mapped, filtered, summed, folded}, s}
  end

  def handle_call({:enum_closure, offset}, _from, s) do
    res = Enum.map(s.items, fn x -> x + offset end)
    {:reply, res, s}
  end

  @impl true
  def handle_cast({:push, x}, s) do
    {:noreply, %{s | items: [x | s.items]}}
  end
end
