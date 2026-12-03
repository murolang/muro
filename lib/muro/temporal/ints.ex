defmodule Muro.Temporal.Ints do
  @moduledoc false
  # An integer-indexed successor table, and the two passes the liveness
  # check runs over it: the prune of `Muro.Temporal.prune/2` and a
  # backward reach.
  #
  # Nodes are `0..n-1`. `adj` is a tuple whose `i`-th cell lists the
  # destinations of node `i` in edge order, duplicates kept. The reverse
  # edges are linked lists threaded through three atomics arrays, so a
  # node's predecessors are read without building a map: `head[v]` is
  # the last edge into `v`, `nxt[e]` the previous one, `src[e]` its
  # source. Edge numbers start at 1 and 0 ends a list. Every array is
  # written once while the table is built and only read afterwards, so
  # the table is shared by every verdict that reads it. Each pass makes
  # its own scratch arrays.
  #
  # The prune is the same one as in `Muro.Temporal`: a node is removed
  # when it has no surviving successor, and removing it takes one off
  # the degree of each predecessor edge. What survives is the greatest
  # set in which every node keeps a successor. It does not depend on the
  # order nodes are popped.

  defstruct [:n, :adj, :head, :nxt, :src]

  @doc "The table for `adj`, a tuple of destination lists."
  def build(adj) when is_tuple(adj) do
    n = tuple_size(adj)
    m = count_edges(adj, 0, n, 0)
    head = :atomics.new(max(n, 1), signed: false)
    nxt = :atomics.new(max(m, 1), signed: false)
    src = :atomics.new(max(m, 1), signed: false)
    link(adj, 0, n, 0, head, nxt, src)
    %__MODULE__{n: n, adj: adj, head: head, nxt: nxt, src: src}
  end

  defp count_edges(_adj, i, n, acc) when i == n, do: acc
  defp count_edges(adj, i, n, acc), do: count_edges(adj, i + 1, n, acc + length(elem(adj, i)))

  defp link(_adj, i, n, _e, _head, _nxt, _src) when i == n, do: :ok

  defp link(adj, i, n, e, head, nxt, src) do
    e = link_edges(elem(adj, i), i, e, head, nxt, src)
    link(adj, i + 1, n, e, head, nxt, src)
  end

  defp link_edges([], _u, e, _head, _nxt, _src), do: e

  defp link_edges([v | rest], u, e, head, nxt, src) do
    e = e + 1
    :atomics.put(src, e, u)
    :atomics.put(nxt, e, :atomics.get(head, v + 1))
    :atomics.put(head, v + 1, e)
    link_edges(rest, u, e, head, nxt, src)
  end

  @doc "Node count."
  def size(%__MODULE__{n: n}), do: n

  @doc """
  The nodes of `region` that survive the prune, as an atomics array
  read with `alive?/2`. Edges leave and enter only inside `region`.
  """
  def prune(%__MODULE__{n: n, adj: adj} = ix, region) when is_list(region) do
    alive = :atomics.new(max(n, 1), signed: false)
    degree = :atomics.new(max(n, 1), signed: false)
    Enum.each(region, &:atomics.put(alive, &1 + 1, 1))

    queue =
      Enum.reduce(region, [], fn v, queue ->
        d = inside(elem(adj, v), alive, 0)
        :atomics.put(degree, v + 1, d)
        if d == 0, do: [v | queue], else: queue
      end)

    drop(queue, [], ix, alive, degree)
    alive
  end

  defp inside([], _alive, acc), do: acc

  defp inside([v | rest], alive, acc) do
    inside(rest, alive, acc + :atomics.get(alive, v + 1))
  end

  defp drop([], [], _ix, _alive, _degree), do: :ok
  defp drop([], back, ix, alive, degree), do: drop(:lists.reverse(back), [], ix, alive, degree)

  defp drop([v | rest], back, ix, alive, degree) do
    if :atomics.get(alive, v + 1) == 1 do
      :atomics.put(alive, v + 1, 0)
      back = preds(:atomics.get(ix.head, v + 1), ix, alive, degree, back)
      drop(rest, back, ix, alive, degree)
    else
      drop(rest, back, ix, alive, degree)
    end
  end

  defp preds(0, _ix, _alive, _degree, back), do: back

  defp preds(e, ix, alive, degree, back) do
    u = :atomics.get(ix.src, e)

    back =
      if :atomics.get(alive, u + 1) == 1 do
        left = :atomics.get(degree, u + 1) - 1
        :atomics.put(degree, u + 1, left)
        if left == 0, do: [u | back], else: back
      else
        back
      end

    preds(:atomics.get(ix.nxt, e), ix, alive, degree, back)
  end

  @doc """
  The nodes that reach a node of `targets` along zero or more edges, as
  an atomics array read with `alive?/2`.
  """
  def reaches(%__MODULE__{n: n} = ix, targets) when is_list(targets) do
    mark = :atomics.new(max(n, 1), signed: false)

    front =
      Enum.reduce(targets, [], fn v, front ->
        if :atomics.get(mark, v + 1) == 0 do
          :atomics.put(mark, v + 1, 1)
          [v | front]
        else
          front
        end
      end)

    flood(front, ix, mark)
    mark
  end

  defp flood([], _ix, _mark), do: :ok

  defp flood([v | rest], ix, mark) do
    flood(back_walk(:atomics.get(ix.head, v + 1), ix, mark, rest), ix, mark)
  end

  defp back_walk(0, _ix, _mark, front), do: front

  defp back_walk(e, ix, mark, front) do
    u = :atomics.get(ix.src, e)

    front =
      if :atomics.get(mark, u + 1) == 0 do
        :atomics.put(mark, u + 1, 1)
        [u | front]
      else
        front
      end

    back_walk(:atomics.get(ix.nxt, e), ix, mark, front)
  end

  @doc "Whether node `v` is set in an array `prune/2` or `reaches/2` returned."
  def alive?(array, v), do: :atomics.get(array, v + 1) == 1
end
