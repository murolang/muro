defmodule Muro.Emit.BufRefuse do
  @moduledoc false

  # A book that mentions `Buf` is refused by every execution backend
  # except C. The scan reads the source book, before elaboration.
  # Assembly uses the same line from `Muro.Emit.AsmScope` once the
  # image is IR, so `--asm-skip-unsupported` can omit that run.

  @tags [:bufty, :withbuf, :buflen, :bufget, :bufset, :bufswap]

  @doc """
  `{:error, message}` names the first run, or else the first data
  declaration, that mentions a buffer. `:ok` is a book with none.
  """
  def prepare(book, kind) when is_list(book) and is_atom(kind) do
    erased_qty = if kind == :bend, do: :kernel, else: :exact

    case offender(book, erased_qty: erased_qty) do
      nil -> :ok
      name -> {:error, line(kind, name)}
    end
  end

  @doc "The refusal line for `kind` and one definition name."
  def line(:bend, name) when is_binary(name), do: "bend: unsupported Buf in #{name}"
  def line(:mbi, name) when is_binary(name), do: "mbi:buf in #{name}"
  def line(:elixir, name) when is_binary(name), do: "elixir: unsupported Buf in #{name}"
  def line(:asm, name) when is_binary(name), do: "asm:scope: run #{name}: Buf"
  def line(:wgsl, name) when is_binary(name), do: "Buf is outside the U32 fragment"

  def line(kind, name) when kind in [:rust, :rattle, :zig, :js] and is_binary(name),
    do: "c:unsupported: run #{name}: Buf"

  def line(kind, name) when is_atom(kind) and is_binary(name),
    do: "#{kind}: unsupported Buf in #{name}"

  @doc "The first definition name that mentions a buffer, or nil."
  def offender(book, opts \\ []) when is_list(book) and is_list(opts) do
    book = prune_quotient_raw(book, opts)
    buf_specs = book |> Muro.IR.spec_defs() |> buf_spec_set()
    Enum.find_value(book, &offender_decl(&1, buf_specs))
  end

  defp prune_quotient_raw(book, opts) do
    if Muro.Emit.QuotientRaw.any_raw?(book) do
      erased_qty = Keyword.get(opts, :erased_qty, :exact)
      Muro.Emit.QuotientRaw.prune(book, erased_qty: erased_qty)
    else
      book
    end
  end

  defp offender_decl(%{mode: :run, name: name} = d, buf_specs) do
    if walk(Map.get(d, :body), buf_specs, MapSet.new()) or
         walk(Map.get(d, :type), buf_specs, MapSet.new()),
       do: name,
       else: nil
  end

  defp offender_decl(%{kind: :data, name: name, ctors: ctors} = d, buf_specs) do
    {param_buf?, bound} = walk_params(Map.get(d, :params, []), buf_specs, MapSet.new())
    {idx_buf?, bound} = walk_params(Map.get(d, :indices, []), buf_specs, bound)

    if param_buf? or idx_buf? or walk(ctors, buf_specs, bound), do: name, else: nil
  end

  defp offender_decl(_, _buf_specs), do: nil

  @doc "True when `term` contains a buffer form."
  def mentions?(term, specs \\ %{})

  def mentions?(term, %MapSet{} = buf_specs),
    do: walk(term, buf_specs, MapSet.new())

  def mentions?(term, specs) when is_map(specs),
    do: walk(term, buf_spec_set(specs), MapSet.new())

  @doc """
  Set of `spec`, `data`, and constructor names in `book` that directly
  or transitively reference a buffer form.
  """
  def buf_names(book) when is_list(book) do
    specs = Muro.IR.spec_defs(book)

    datas =
      for %{kind: :data, name: name} = d <- book, into: %{} do
        {name, d}
      end

    ctors =
      Enum.reduce(datas, %{}, fn {dname, d}, acc ->
        Enum.reduce(Map.get(d, :ctors, []), acc, fn
          %{name: cname}, a when is_binary(cname) ->
            Map.put_new(a, cname, {:data_ctor, dname})

          _, a ->
            a
        end)
      end)

    known = ctors |> Map.merge(specs) |> Map.merge(datas)

    if map_size(known) == 0 do
      MapSet.new()
    else
      {seeds, rev_edges} =
        Enum.reduce(known, {[], %{}}, fn {name, entry}, {seeds, rev} ->
          res =
            case entry do
              %{kind: :data} = d -> scan_data(d, known)
              {:data_ctor, dname} -> {:deps, MapSet.new([dname])}
              body -> scan_spec(body, known, MapSet.new())
            end

          case res do
            :direct ->
              {[name | seeds], rev}

            {:deps, deps} ->
              rev1 =
                Enum.reduce(deps, rev, fn dep, acc ->
                  Map.update(acc, dep, [name], &[name | &1])
                end)

              {seeds, rev1}
          end
        end)

      case seeds do
        [] -> MapSet.new()
        _ -> reach(seeds, MapSet.new(seeds), rev_edges)
      end
    end
  end

  defp scan_data(d, known) do
    {acc, bound} = collect_params(Map.get(d, :params, []), known, MapSet.new(), MapSet.new())
    {acc, bound} = collect_params(Map.get(d, :indices, []), known, bound, acc)

    case collect_spec(Map.get(d, :ctors, []), known, bound, acc) do
      :direct -> :direct
      deps -> {:deps, deps}
    end
  end

  defp collect_params(params, known, bound, acc) when is_list(params) do
    Enum.reduce(params, {acc, bound}, fn
      {_q, x, ty}, {a, b} ->
        {collect_spec(ty, known, b, a), bind_name(b, x)}

      other, {a, b} ->
        {collect_spec(other, known, b, a), b}
    end)
  end

  defp collect_params(_params, _known, bound, acc), do: {acc, bound}

  # Compute the set of top-level spec names that directly or transitively
  # reference a buffer form in linear time over the spec dependency graph,
  # so cyclic and branching product-DAG aliases never blow up.
  defp buf_spec_set(specs) when map_size(specs) == 0, do: MapSet.new()

  defp buf_spec_set(specs) do
    {seeds, rev_edges} =
      Enum.reduce(specs, {[], %{}}, fn {name, body}, {seeds, rev} ->
        case scan_spec(body, specs, MapSet.new()) do
          :direct ->
            {[name | seeds], rev}

          {:deps, deps} ->
            rev1 =
              Enum.reduce(deps, rev, fn dep, acc ->
                Map.update(acc, dep, [name], &[name | &1])
              end)

            {seeds, rev1}
        end
      end)

    case seeds do
      [] -> MapSet.new()
      _ -> reach(seeds, MapSet.new(seeds), rev_edges)
    end
  end

  defp reach([], visited, _rev), do: visited

  defp reach([u | rest], visited, rev) do
    {next_q, next_v} =
      Enum.reduce(Map.get(rev, u, []), {rest, visited}, fn v, {q, vis} ->
        if MapSet.member?(vis, v), do: {q, vis}, else: {[v | q], MapSet.put(vis, v)}
      end)

    reach(next_q, next_v, rev)
  end

  defp scan_spec(term, specs, bound) do
    case collect_spec(term, specs, bound, MapSet.new()) do
      :direct -> :direct
      deps -> {:deps, deps}
    end
  end

  defp collect_spec(_t, _specs, _bound, :direct), do: :direct

  defp collect_spec({tag, _q, dom, x, body}, specs, bound, acc) when tag in [:lam, :pi] do
    acc = collect_spec(dom, specs, bound, acc)
    collect_spec(body, specs, bind_name(bound, x), acc)
  end

  defp collect_spec({:letp, e, a, b, body}, specs, bound, acc) do
    acc = collect_spec(e, specs, bound, acc)
    collect_spec(body, specs, bound |> bind_name(a) |> bind_name(b), acc)
  end

  defp collect_spec({:nu, x, f}, specs, bound, acc) do
    collect_spec(f, specs, bind_name(bound, x), acc)
  end

  defp collect_spec({:mdata, e, x, mot, bs}, specs, bound, acc) do
    acc = collect_spec(e, specs, bound, acc)
    acc = collect_spec(mot, specs, bind_name(bound, x), acc)

    Enum.reduce(bs, acc, fn
      {_c, ns, body}, a -> collect_spec(body, specs, bind_names(bound, ns), a)
      other, a -> collect_spec(other, specs, bound, a)
    end)
  end

  defp collect_spec({:mnat, e, x, mot, z, p, s}, specs, bound, acc) do
    acc = collect_spec(e, specs, bound, acc)
    acc = collect_spec(mot, specs, bind_name(bound, x), acc)
    acc = collect_spec(z, specs, bound, acc)
    collect_spec(s, specs, bind_name(bound, p), acc)
  end

  defp collect_spec({tag, e, x, mot, bs}, specs, bound, acc)
       when tag in [:mopt, :mwbool, :matom] do
    acc = collect_spec(e, specs, bound, acc)
    acc = collect_spec(mot, specs, bind_name(bound, x), acc)

    Enum.reduce(bs, acc, fn
      {_c, ns, body}, a when is_list(ns) -> collect_spec(body, specs, bind_names(bound, ns), a)
      {_c, body}, a -> collect_spec(body, specs, bound, a)
      other, a -> collect_spec(other, specs, bound, a)
    end)
  end

  defp collect_spec({:memp, e, x, mot}, specs, bound, acc) do
    acc = collect_spec(e, specs, bound, acc)
    collect_spec(mot, specs, bind_name(bound, x), acc)
  end

  defp collect_spec({:munit, e, x, mot, u}, specs, bound, acc) do
    acc = collect_spec(e, specs, bound, acc)
    acc = collect_spec(mot, specs, bind_name(bound, x), acc)
    collect_spec(u, specs, bound, acc)
  end

  defp collect_spec({:rwt, e, x, mot, t}, specs, bound, acc) do
    acc = collect_spec(e, specs, bound, acc)
    acc = collect_spec(mot, specs, bind_name(bound, x), acc)
    collect_spec(t, specs, bound, acc)
  end

  defp collect_spec({:pathp, x, ty, a, b}, specs, bound, acc) do
    acc = collect_spec(ty, specs, bind_name(bound, x), acc)
    acc = collect_spec(a, specs, bound, acc)
    collect_spec(b, specs, bound, acc)
  end

  defp collect_spec({:plam, x, t}, specs, bound, acc) do
    collect_spec(t, specs, bind_name(bound, x), acc)
  end

  defp collect_spec({:coe, r, s, i, a, e}, specs, bound, acc) do
    acc = collect_spec(r, specs, bound, acc)
    acc = collect_spec(s, specs, bound, acc)
    acc = collect_spec(a, specs, bind_name(bound, i), acc)
    collect_spec(e, specs, bound, acc)
  end

  defp collect_spec({:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}, specs, bound, acc) do
    acc = collect_spec(r, specs, bound, acc)
    acc = collect_spec(s, specs, bound, acc)
    acc = collect_spec(a, specs, bind_name(bound, j), acc)
    acc = collect_spec(x, specs, bound, acc)
    acc = collect_spec(u0, specs, bind_name(bound, k0), acc)
    acc = collect_spec(u1, specs, bind_name(bound, k1), acc)
    collect_spec(c, specs, bind_name(bound, jc), acc)
  end

  defp collect_spec({tag, name}, specs, bound, acc)
       when tag in [:var, :def] and is_binary(name) do
    if not MapSet.member?(bound, name) and Map.has_key?(specs, name) do
      MapSet.put(acc, name)
    else
      acc
    end
  end

  defp collect_spec(%{} = map, specs, bound, acc) do
    Enum.reduce(Map.values(map), acc, &collect_spec(&1, specs, bound, &2))
  end

  defp collect_spec(list, specs, bound, acc) when is_list(list) do
    Enum.reduce(list, acc, &collect_spec(&1, specs, bound, &2))
  end

  defp collect_spec(t, specs, bound, acc) when is_tuple(t) do
    if tuple_size(t) > 0 and elem(t, 0) in @tags do
      :direct
    else
      collect_spec_tuple(t, 0, tuple_size(t), specs, bound, acc)
    end
  end

  defp collect_spec(_, _specs, _bound, acc), do: acc

  defp collect_spec_tuple(_t, _i, _n, _specs, _bound, :direct), do: :direct
  defp collect_spec_tuple(_t, n, n, _specs, _bound, acc), do: acc

  defp collect_spec_tuple(t, i, n, specs, bound, acc) do
    acc1 = collect_spec(elem(t, i), specs, bound, acc)
    collect_spec_tuple(t, i + 1, n, specs, bound, acc1)
  end

  defp walk_params(params, buf_specs, bound) when is_list(params) do
    Enum.reduce(params, {false, bound}, fn
      {_q, x, ty}, {hit?, b} ->
        {hit? or walk(ty, buf_specs, b), bind_name(b, x)}

      other, {hit?, b} ->
        {hit? or walk(other, buf_specs, b), b}
    end)
  end

  defp walk_params(_params, _buf_specs, bound), do: {false, bound}

  defp bind_name(bound, name) when is_binary(name) and name != "_",
    do: MapSet.put(bound, name)

  defp bind_name(bound, _name), do: bound

  defp bind_names(bound, names) when is_list(names) do
    Enum.reduce(names, bound, &bind_name(&2, &1))
  end

  defp bind_names(bound, _names), do: bound

  defp walk({tag, _q, dom, x, body}, buf_specs, bound) when tag in [:lam, :pi] do
    walk(dom, buf_specs, bound) or walk(body, buf_specs, bind_name(bound, x))
  end

  defp walk({:letp, e, a, b, body}, buf_specs, bound) do
    walk(e, buf_specs, bound) or
      walk(body, buf_specs, bound |> bind_name(a) |> bind_name(b))
  end

  defp walk({:nu, x, f}, buf_specs, bound) do
    walk(f, buf_specs, bind_name(bound, x))
  end

  defp walk({:mdata, e, x, mot, bs}, buf_specs, bound) do
    walk(e, buf_specs, bound) or
      walk(mot, buf_specs, bind_name(bound, x)) or
      Enum.any?(bs, fn
        {_c, ns, body} -> walk(body, buf_specs, bind_names(bound, ns))
        other -> walk(other, buf_specs, bound)
      end)
  end

  defp walk({:mnat, e, x, mot, z, p, s}, buf_specs, bound) do
    walk(e, buf_specs, bound) or
      walk(mot, buf_specs, bind_name(bound, x)) or
      walk(z, buf_specs, bound) or
      walk(s, buf_specs, bind_name(bound, p))
  end

  defp walk({tag, e, x, mot, bs}, buf_specs, bound) when tag in [:mopt, :mwbool, :matom] do
    walk(e, buf_specs, bound) or
      walk(mot, buf_specs, bind_name(bound, x)) or
      Enum.any?(bs, fn
        {_c, ns, body} when is_list(ns) -> walk(body, buf_specs, bind_names(bound, ns))
        {_c, body} -> walk(body, buf_specs, bound)
        other -> walk(other, buf_specs, bound)
      end)
  end

  defp walk({:memp, e, x, mot}, buf_specs, bound) do
    walk(e, buf_specs, bound) or walk(mot, buf_specs, bind_name(bound, x))
  end

  defp walk({:munit, e, x, mot, u}, buf_specs, bound) do
    walk(e, buf_specs, bound) or
      walk(mot, buf_specs, bind_name(bound, x)) or
      walk(u, buf_specs, bound)
  end

  defp walk({:rwt, e, x, mot, t}, buf_specs, bound) do
    walk(e, buf_specs, bound) or
      walk(mot, buf_specs, bind_name(bound, x)) or
      walk(t, buf_specs, bound)
  end

  defp walk({:pathp, x, ty, a, b}, buf_specs, bound) do
    walk(ty, buf_specs, bind_name(bound, x)) or
      walk(a, buf_specs, bound) or
      walk(b, buf_specs, bound)
  end

  defp walk({:plam, x, t}, buf_specs, bound) do
    walk(t, buf_specs, bind_name(bound, x))
  end

  defp walk({:coe, r, s, i, a, e}, buf_specs, bound) do
    walk(r, buf_specs, bound) or
      walk(s, buf_specs, bound) or
      walk(a, buf_specs, bind_name(bound, i)) or
      walk(e, buf_specs, bound)
  end

  defp walk({:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}, buf_specs, bound) do
    walk(r, buf_specs, bound) or
      walk(s, buf_specs, bound) or
      walk(a, buf_specs, bind_name(bound, j)) or
      walk(x, buf_specs, bound) or
      walk(u0, buf_specs, bind_name(bound, k0)) or
      walk(u1, buf_specs, bind_name(bound, k1)) or
      walk(c, buf_specs, bind_name(bound, jc))
  end

  defp walk({tag, name}, buf_specs, bound) when tag in [:var, :def] and is_binary(name) do
    not MapSet.member?(bound, name) and MapSet.member?(buf_specs, name)
  end

  defp walk(%{} = map, buf_specs, bound),
    do: Enum.any?(Map.values(map), &walk(&1, buf_specs, bound))

  defp walk(t, buf_specs, bound) when is_list(t),
    do: Enum.any?(t, &walk(&1, buf_specs, bound))

  defp walk(t, buf_specs, bound) when is_tuple(t) do
    (tuple_size(t) > 0 and elem(t, 0) in @tags) or
      walk_tuple(t, 0, tuple_size(t), buf_specs, bound)
  end

  defp walk(_, _buf_specs, _bound), do: false

  defp walk_tuple(_t, n, n, _buf_specs, _bound), do: false

  defp walk_tuple(t, i, n, buf_specs, bound) do
    walk(elem(t, i), buf_specs, bound) or walk_tuple(t, i + 1, n, buf_specs, bound)
  end
end
