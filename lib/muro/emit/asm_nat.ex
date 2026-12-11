defmodule Muro.Emit.AsmNat do
  @moduledoc false

  alias Muro.Emit.{AsmAlloc, AsmScope}

  @doc """
  The Nat-fragment text of `funs`. `names` maps each run to its label.
  """
  def compile(funs, names) when is_list(funs) and is_map(names) do
    try do
      texts =
        funs
        |> Enum.with_index()
        |> Enum.map(fn {fun, i} ->
          try do
            {:ok, text} = AsmAlloc.lower(spec(fun, names, i))
            text
          catch
            kind, reason ->
              case AsmScope.scope_throw(kind, reason) do
                {:ok, thrown} -> throw({:asm_named, fun.name, thrown})
                :no -> :erlang.raise(kind, reason, __STACKTRACE__)
              end
          end
        end)

      {:ok, texts}
    catch
      {:asm_named, name, thrown} ->
        {:error, AsmScope.line(name, AsmScope.reason(thrown))}
    end
  end

  defp spec(fun, names, i) do
    prefix = ".Ln#{i}_"

    {ops, vnext, env} =
      Enum.reduce(Enum.with_index(fun.params), {[], 0, %{}}, fn {{name, _lay, _g}, r},
                                                                {ops, v, env} ->
        {[{:bind, v, {:reg, r}} | ops], v + 1, Map.put(env, name, v)}
      end)

    st = %{ops: ops, v: vnext, env: env, names: names, prefix: prefix, nlab: 0}
    {v, st} = go(fun.body, st)
    ops = Enum.reverse([{:ret, [{v, 0}]} | st.ops])

    %{
      name: Map.fetch!(names, fun.name),
      export: fun.export,
      prefix: prefix <> "M",
      ops: ops,
      mems: [],
      out_bytes: 0,
      known: MapSet.new(Map.values(names))
    }
  end

  defp go({:var, name}, st) do
    case Map.fetch(st.env, name) do
      {:ok, v} -> {v, st}
      :error -> throw({:scope, "unbound variable #{name}"})
    end
  end

  defp go(:ze, st) do
    {v, st} = fresh(st)

    st =
      push(st, {:op, [v], [], 0, fn [rd], [], [] -> ["  ldr r#{rd}, =muro_zero_obj"] end})

    {v, st}
  end

  defp go({:nat, n}, st) when is_integer(n) and n >= 0, do: go(spine(n), st)

  defp go({:su, u}, st) do
    {vu, st} = go(u, st)
    {vd, st} = fresh(st)
    st = push(st, {:call, "muro_suc", [{vu, {:reg, 0}}], [{vd, {:reg, 0}}]})
    {vd, st}
  end

  defp go({:call, name, args}, st) do
    {vs, st} =
      Enum.reduce(args, {[], st}, fn arg, {vs, st} ->
        {v, st} = go(arg, st)
        {vs ++ [v], st}
      end)

    case Map.fetch(st.names, name) do
      :error ->
        throw({:scope, {:call, name}})

      {:ok, fname} ->
        {vd, st} = fresh(st)

        call =
          {:call, fname, Enum.with_index(vs, fn v, i -> {v, {:reg, i}} end), [{vd, {:reg, 0}}]}

        {vd, push(st, call)}
    end
  end

  defp go({:let, name, :nat, _g, val, body}, st) do
    {vv, st} = go(val, st)
    outer = st.env
    {vb, st} = go(body, %{st | env: Map.put(st.env, name, vv)})
    {vb, %{st | env: outer}}
  end

  defp go({:match, scrut, [{:arm, "zero", [], z}, {:arm, "suc", [y], s}]}, st)
       when is_binary(y) do
    {vs, st} = go(scrut, st)
    {vtag, st} = fresh(st)
    {vy, st} = fresh(st)
    {vjoin, st} = fresh(st)
    {lzero, st} = lab(st)
    {ljoin, st} = lab(st)

    st =
      push(st, {:op, [vtag], [vs], 0, fn [rd], [rs], [] -> ["  ldr r#{rd}, [r#{rs}]"] end})

    st = push(st, {:cbr, [vtag], :eq, lzero, fn [r] -> ["  cmp r#{r}, #0"] end})

    st =
      push(st, {:op, [vy], [vs], 0, fn [rd], [rs], [] -> ["  ldr r#{rd}, [r#{rs}, #4]"] end})

    outer = st.env
    {vsuc, st} = go(s, %{st | env: Map.put(outer, y, vy)})
    st = copy(st, vjoin, vsuc)
    st = push(st, {:br, :al, ljoin})
    st = push(st, {:label, lzero})
    {vz, st} = go(z, %{st | env: outer})
    st = copy(st, vjoin, vz)
    st = push(st, {:label, ljoin})
    {vjoin, %{st | env: outer}}
  end

  defp go(other, _st), do: throw({:scope, AsmScope.term(other)})

  defp copy(st, dst, src) do
    push(
      st,
      {:op, [dst], [src], 0,
       fn [rd], [rs], [] -> if(rd == rs, do: [], else: [AsmAlloc.mov_rr(rd, rs)]) end}
    )
  end

  defp push(st, op), do: %{st | ops: [op | st.ops]}

  defp fresh(st), do: {st.v, %{st | v: st.v + 1}}

  defp lab(st), do: {"#{st.prefix}#{st.nlab}", %{st | nlab: st.nlab + 1}}

  defp spine(0), do: :ze
  defp spine(n) when n > 0, do: {:su, spine(n - 1)}
end
