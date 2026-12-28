defmodule MuroVisor.LayoutTest do
  use MuroVisor.ConnCase, async: false

  @moduletag timeout: 180_000

  test "every book that checks has a stable layered layout" do
    root = Path.expand("../../examples", __DIR__)

    loaded =
      root
      |> Path.join("**/*.muro")
      |> Path.wildcard()
      |> Enum.sort()
      |> Enum.flat_map(fn path ->
        case Muro.Load.file(path) do
          {:ok, book} -> [{Path.relative_to(path, root), book}]
          {:error, _} -> []
        end
      end)

    assert loaded != []

    loaded
    |> Enum.sort_by(fn {_name, book} -> -length(book) end)
    |> Task.async_stream(
      fn {name, book} -> assert_layout(Muro.Explore.graph(book), name) end,
      max_concurrency: min(System.schedulers_online(), 4),
      ordered: false,
      timeout: :infinity
    )
    |> Enum.each(fn {:ok, _} -> :ok end)
  end

  test "small graphs keep nodes apart and edges on their own paths" do
    assert_layout(chain(4), "chain")
    assert_layout(cycle(), "cycle")
    assert_layout(self_loop(), "self")
    assert_layout(parallel(), "parallel")
    assert_layout(empty_graph(), "empty")
    assert_layout(single(), "single")
    assert_layout(compound(), "compound")

    wide = MuroVisor.Draw.layout(row(8))
    assert length(Enum.uniq(Enum.map(wide.nodes, & &1.x))) >= 2
    assert wide.width > wide.height

    chain = MuroVisor.Draw.layout(chain(4))
    assert chain.width > chain.height
    assert length(Enum.uniq(Enum.map(chain.nodes, & &1.x))) == 4

    loop = MuroVisor.Draw.layout(self_loop())
    edge = hd(loop.edges)
    assert edge.d =~ " C "
    [{x1, y1}, {x2, y2}] = endpoints(edge.d)
    assert {x1, y1} != {x2, y2}
    assert on_boundary?(x1, y1, hd(loop.nodes))
    assert on_boundary?(x2, y2, hd(loop.nodes))

    paths = MuroVisor.Draw.layout(parallel()).edges |> Enum.map(& &1.d)
    assert length(Enum.uniq(paths)) == 2

    box = MuroVisor.Draw.layout(compound())
    [node] = box.nodes
    [meet] = node.meetings
    assert Enum.any?(meet.transitions, &(&1.d =~ " C "))
    assert Enum.any?(meet.transitions, &(&1.d =~ " L "))
  end

  test "nodes, edges, and configurations are keyboard controls", %{conn: conn} do
    view = open_book(conn, example("meet.muro"))
    html = render(view)
    graph = Muro.Explore.graph(book())
    picture = MuroVisor.Draw.layout(graph)

    assert picture.width > 600
    assert length(Enum.uniq(Enum.map(picture.nodes, & &1.x))) > 1

    node = Enum.find(definition_nodes(html), &(&1.name =~ "pong"))
    assert node
    selected = view |> element("##{node.id}") |> render_keydown(%{"key" => "Enter"})
    assert text_of(selected, "#detail-title") == "pong"

    kept = text_of(selected, "#detail-title")

    ignored = view |> element("##{node.id}") |> render_keydown(%{"key" => "Escape"})
    assert text_of(ignored, "#detail-title") == kept

    clicked = view |> element("##{node.id}") |> render_click()
    assert text_of(clicked, "#detail-title") == "pong"
    assert attr_class(clicked, "##{node.id}") =~ "selected"

    edge = hd(use_edges(html))
    assert edge_path(html, edge.id) != nil
    keyed = view |> element("##{edge.id}") |> render_keydown(%{"key" => " "})
    assert text_of(keyed, "#detail-title") != ""
    assert attr_class(keyed, "##{edge.id} path.edge") =~ "selected"

    page = html_response(get(conn, "/"), 200)
    assert page =~ "overflow-wrap: anywhere"
    refute page =~ "overflow-wrap: normal"
    assert page =~ "overflow-x: hidden"
    assert page =~ "#outline pre"

    child = hd(Enum.find(graph.nodes, &(&1.children != [])).children)
    view |> element("#configuration-#{child.id}") |> render_keydown(%{"key" => "Enter"})
    assert text_of(render(view), "#detail-loc") =~ "meet.muro"

    for edge <- use_edges(render(view)) do
      assert edge_path(render(view), edge.id) =~ ~r/[MLC]/
    end

    assert html =~ "tabindex=\"0\""
    assert html =~ "role=\"button\""
    assert html =~ "id=\"outline-names\""
    assert html =~ "id=\"outline-layouts\""
    assert html =~ "id=\"zoom-fit\""
    assert html =~ "id=\"zoom-150\""
  end

  test "the definitions view keeps labels readable and focus is not a box", %{conn: conn} do
    page = html_response(get(conn, "/?view=all"), 200)

    assert page =~ ~s(id="zoom-fit")
    assert page =~ "checked"
    assert page =~ "#zoom-fit:checked ~ .graph-scroll svg#book-graph"
    assert page =~ "calc(var(--native-width) * 11 / 12)"
    assert page =~ "100cqw - 24px"
    assert page =~ "100cqh - 24px"
    assert page =~ "aspect-ratio: var(--native-width) / var(--native-height)"
    assert page =~ "#zoom-100:checked ~ .graph-scroll svg#book-graph"
    assert page =~ "#zoom-150:checked ~ .graph-scroll svg#book-graph"
    assert page =~ "aspect-ratio: auto"
    assert page =~ ~s(preserveAspectRatio="xMidYMid meet")
    assert page =~ "--native-height:"
    assert page =~ "font: 12px"

    assert page =~
             "svg text { font: 12px ui-sans-serif, sans-serif; fill: #1c1917; stroke: none; }"

    assert page =~ "paint-order: stroke fill"
    refute page =~ "0.75"

    assert page =~ "svg rect.cluster-frame { fill: #fafaf9; stroke: #d6d3d1; stroke-width: 1px; }"

    assert page =~
             "svg .edge-dual { stroke: #1e3a8a; stroke-width: 1.5px; stroke-dasharray: 8 5; }"

    assert page =~ "svg g:focus, svg g:focus-visible { outline: none; }"
    assert page =~ "svg g:focus-visible > path.edge"
    assert page =~ "path.edge.selected + text"
    refute page =~ "svg g:focus { outline: 2px"
  end

  defp assert_layout(graph, label) do
    {once, twice} =
      if length(graph.edges) > 1000 do
        t = Task.async(fn -> MuroVisor.Draw.layout(graph) end)
        {MuroVisor.Draw.layout(graph), Task.await(t, :infinity)}
      else
        {MuroVisor.Draw.layout(graph), MuroVisor.Draw.layout(graph)}
      end

    assert once == twice, "#{label} is not stable"
    assert once.width >= 32
    assert once.height >= 32
    assert_no_overlap(once.nodes, label)

    by_id = Map.new(once.nodes, &{&1.id, &1})

    for edge <- once.edges do
      assert_endpoints(edge.d, Map.fetch!(by_id, edge.from), Map.fetch!(by_id, edge.to), label)
      assert_label(edge, once, label)
    end

    trans_edges =
      for node <- once.nodes, meet <- node.meetings, trans <- meet.transitions do
        kids = Map.new(meet.children, &{&1.id, &1})
        assert_endpoints(trans.d, Map.fetch!(kids, trans.from), Map.fetch!(kids, trans.to), label)
        assert_label(trans, once, label)
        trans
      end

    all_edges = once.edges ++ trans_edges

    assert_within_layers(once, label)

    for node <- once.nodes, meet <- node.meetings do
      assert_within_layers(%{nodes: meet.children, edges: meet.transitions}, label)
    end

    for node <- once.nodes, meet <- node.meetings do
      assert contained?(meet, node), "#{label} meeting spills out of #{node.name}"
      assert_no_overlap(meet.children, label)

      for child <- meet.children do
        assert contained?(child, meet), "#{label} configuration spills out of #{meet.name}"
      end
    end

    assert_segment_invariants(all_edges, layout_boxes(once), label)
    assert_distinct_ports(once.nodes, once.edges, label)
    assert_badges_clear(once, label)

    for node <- once.nodes, meet <- node.meetings do
      assert_distinct_ports(meet.children, meet.transitions, label)
    end
  end

  defp assert_badges_clear(picture, label) do
    badges =
      for edge <- picture.edges, Map.has_key?(edge, :bw) do
        %{x: edge.bx, y: edge.by, w: edge.bw, h: edge.bh, id: edge.id}
      end

    nodes = Enum.map(picture.nodes, &%{x: &1.x, y: &1.y, w: &1.w, h: &1.h, id: &1.id})

    for {a, i} <- Enum.with_index(badges), {b, j} <- Enum.with_index(badges), i < j do
      refute overlap?(inflate(a, 1), b), "#{label} badges #{a.id} and #{b.id} overlap"
    end

    for badge <- badges, node <- nodes do
      refute overlap?(inflate(badge, 1), node),
             "#{label} badge #{badge.id} overlaps #{node.id}"
    end
  end

  defp inflate(box, n),
    do: %{box | x: box.x - n, y: box.y - n, w: box.w + 2 * n, h: box.h + 2 * n}

  defp assert_no_overlap(boxes, label) do
    boxes
    |> Enum.sort_by(& &1.x)
    |> sweep_no_overlap(label)
  end

  defp sweep_no_overlap([], _label), do: :ok

  defp sweep_no_overlap([a | rest], label) do
    a_right = a.x + a.w
    check_overlap_ahead(a, a_right, rest, label)
    sweep_no_overlap(rest, label)
  end

  defp check_overlap_ahead(_a, _a_right, [], _label), do: :ok
  defp check_overlap_ahead(_a, a_right, [b | _rest], _label) when b.x >= a_right, do: :ok

  defp check_overlap_ahead(a, a_right, [b | rest], label) do
    refute overlap?(a, b), "#{label} overlaps #{a.id} and #{b.id}"
    check_overlap_ahead(a, a_right, rest, label)
  end

  defp overlap?(a, b) do
    a.x < b.x + b.w and b.x < a.x + a.w and a.y < b.y + b.h and b.y < a.y + a.h
  end

  defp contained?(inner, outer) do
    inner.x >= outer.x and inner.y >= outer.y and
      inner.x + inner.w <= outer.x + outer.w and
      inner.y + inner.h <= outer.y + outer.h
  end

  defp assert_endpoints(d, from, to, label) do
    [{x1, y1}, {x2, y2}] = endpoints(d)
    assert on_boundary?(x1, y1, from), "#{label} leaves #{from.id} at #{x1},#{y1}"
    assert on_boundary?(x2, y2, to), "#{label} arrives #{to.id} at #{x2},#{y2}"
  end

  defp endpoints(d) when is_binary(d) do
    {:ok, x1, r1} = scan_int(d)
    {:ok, y1, _r2} = scan_int(r1)
    {:ok, y2, p1} = scan_last_int(d, byte_size(d) - 1)
    {:ok, x2, _p2} = scan_last_int(d, p1)
    [{x1, y1}, {x2, y2}]
  end

  defp scan_last_int(bin, pos) when pos >= 0 do
    if :binary.at(bin, pos) in ?0..?9 do
      scan_last_digits(bin, pos - 1, pos)
    else
      scan_last_int(bin, pos - 1)
    end
  end

  defp scan_last_digits(bin, pos, end_pos) when pos >= 0 do
    if :binary.at(bin, pos) in ?0..?9 do
      scan_last_digits(bin, pos - 1, end_pos)
    else
      start_pos = if :binary.at(bin, pos) == ?-, do: pos, else: pos + 1
      n = bin |> binary_part(start_pos, end_pos - start_pos + 1) |> String.to_integer()
      {:ok, n, start_pos - 1}
    end
  end

  defp scan_last_digits(bin, _pos, end_pos) do
    n = bin |> binary_part(0, end_pos + 1) |> String.to_integer()
    {:ok, n, -1}
  end

  defp on_boundary?(x, y, rect) do
    in_x = x >= rect.x and x <= rect.x + rect.w
    in_y = y >= rect.y and y <= rect.y + rect.h
    on_x = x == rect.x or x == rect.x + rect.w
    on_y = y == rect.y or y == rect.y + rect.h
    (on_x and in_y) or (on_y and in_x)
  end

  defp assert_label(%{label: label, lx: lx, ly: ly}, picture, name) do
    box = %{x: lx, y: ly - 12, w: max(String.length(label), 1) * 7, h: 14}
    assert box.x >= 0, name
    assert box.y >= 0, name
    assert box.x + box.w <= picture.width, "#{name} clips #{label}"
    assert box.y + box.h <= picture.height, "#{name} clips #{label}"
  end

  defp assert_within_layers(%{nodes: nodes, edges: edges}, label) when nodes != [] do
    layers = layers_of(nodes)
    layer_tuple = List.to_tuple(layers)

    index =
      Map.new(nodes, fn node ->
        {node.id, layer_index(layers, node)}
      end)

    range_boxes =
      edges
      |> Enum.reduce(MapSet.new(), fn edge, acc ->
        if edge.from != edge.to and Map.has_key?(index, edge.from) and
             Map.has_key?(index, edge.to) do
          lo = min(index[edge.from], index[edge.to])
          hi = max(index[edge.from], index[edge.to])
          MapSet.put(acc, {lo, hi})
        else
          acc
        end
      end)
      |> Map.new(fn {lo, hi} ->
        box =
          lo..hi
          |> Enum.map(&elem(layer_tuple, &1))
          |> union_boxes()
          |> expand_box(160)

        {{lo, hi}, box}
      end)

    for edge <- edges,
        edge.from != edge.to,
        Map.has_key?(index, edge.from),
        Map.has_key?(index, edge.to) do
      lo = min(index[edge.from], index[edge.to])
      hi = max(index[edge.from], index[edge.to])
      box = Map.fetch!(range_boxes, {lo, hi})

      for {{x1, y1}, {x2, y2}} <- segments(edge.d) do
        assert in_box?(x1, y1, box),
               "#{label} #{edge.id} leaves its layers at #{x1},#{y1}"

        assert in_box?(x2, y2, box),
               "#{label} #{edge.id} leaves its layers at #{x2},#{y2}"
      end
    end
  end

  defp assert_within_layers(_picture, _label), do: :ok

  defp layers_of(nodes) do
    nodes
    |> Enum.group_by(& &1.x)
    |> Enum.sort_by(fn {x, _} -> x end)
    |> Enum.map(fn {_x, group} -> box_of(group) end)
  end

  defp layer_index(layers, node) do
    case Enum.find_index(layers, fn box ->
           node.x >= box.x and node.x + node.w <= box.x + box.w and node.y >= box.y and
             node.y + node.h <= box.y + box.h
         end) do
      nil -> flunk("no layer contains #{node.id}")
      index -> index
    end
  end

  defp box_of(nodes) do
    x = Enum.min(Enum.map(nodes, & &1.x))
    y = Enum.min(Enum.map(nodes, & &1.y))
    right = Enum.max(Enum.map(nodes, &(&1.x + &1.w)))
    bottom = Enum.max(Enum.map(nodes, &(&1.y + &1.h)))
    %{x: x, y: y, w: right - x, h: bottom - y}
  end

  defp union_boxes([box]), do: box

  defp union_boxes(boxes) do
    x = Enum.min(Enum.map(boxes, & &1.x))
    y = Enum.min(Enum.map(boxes, & &1.y))
    right = Enum.max(Enum.map(boxes, &(&1.x + &1.w)))
    bottom = Enum.max(Enum.map(boxes, &(&1.y + &1.h)))
    %{x: x, y: y, w: right - x, h: bottom - y}
  end

  defp expand_box(box, margin) do
    %{x: box.x - margin, y: box.y - margin, w: box.w + 2 * margin, h: box.h + 2 * margin}
  end

  defp in_box?(x, y, box) do
    x >= box.x and y >= box.y and x <= box.x + box.w and y <= box.y + box.h
  end

  defp attr_class(html, selector) do
    html
    |> parse()
    |> Floki.attribute(selector, "class")
    |> List.first()
    |> to_string()
  end

  defp layout_boxes(picture) do
    Enum.flat_map(picture.nodes, fn node ->
      kids = Enum.flat_map(node.meetings, & &1.children)
      [node | kids]
    end)
  end

  # Single sorted sweep checks distinct paths, collinear overlap, and
  # channel track spacing without building giant intermediate maps.
  defp assert_segment_invariants(edges, nodes, label) do
    paths = Enum.map(edges, & &1.d)
    assert length(paths) == length(Enum.uniq(paths)), "#{label} reuses a path"

    edges_t = List.to_tuple(edges)
    {h, v} = collect_axis_segments(edges, 0, [], [])

    check_axis_segments(:lists.sort(h), :h, nodes, edges_t, label)
    check_axis_segments(:lists.sort(v), :v, nodes, edges_t, label)
  end

  defp collect_axis_segments([], _i, h, v), do: {h, v}

  defp collect_axis_segments([edge | rest], i, h, v) do
    {h, v} = walk_axis_bin(edge.d, nil, i, h, v)
    collect_axis_segments(rest, i + 1, h, v)
  end

  defp walk_axis_bin(<<>>, _cur, _i, h, v), do: {h, v}

  defp walk_axis_bin(<<?M, rest::binary>>, _cur, i, h, v) do
    with {:ok, x, r1} <- scan_int(rest),
         {:ok, y, r2} <- scan_int(r1) do
      walk_axis_bin(r2, {x, y}, i, h, v)
    else
      _ -> {h, v}
    end
  end

  defp walk_axis_bin(<<?L, rest::binary>>, {px, py}, i, h, v) do
    with {:ok, x, r1} <- scan_int(rest),
         {:ok, y, r2} <- scan_int(r1) do
      {h, v} =
        cond do
          py == y and px != x -> {[{y, min(px, x), max(px, x), i} | h], v}
          px == x and py != y -> {h, [{x, min(py, y), max(py, y), i} | v]}
          true -> {h, v}
        end

      walk_axis_bin(r2, {x, y}, i, h, v)
    else
      _ -> {h, v}
    end
  end

  defp walk_axis_bin(<<?C, rest::binary>>, _cur, i, h, v) do
    with {:ok, _, r1} <- scan_int(rest),
         {:ok, _, r2} <- scan_int(r1),
         {:ok, _, r3} <- scan_int(r2),
         {:ok, _, r4} <- scan_int(r3),
         {:ok, x, r5} <- scan_int(r4),
         {:ok, y, r6} <- scan_int(r5) do
      walk_axis_bin(r6, {x, y}, i, h, v)
    else
      _ -> {h, v}
    end
  end

  defp walk_axis_bin(<<_, rest::binary>>, cur, i, h, v),
    do: walk_axis_bin(rest, cur, i, h, v)

  defp check_axis_segments([], _axis, _nodes, _edges_t, _label), do: :ok

  defp check_axis_segments(sorted, axis, nodes, edges_t, label) do
    scan_axis_lines(sorted, [], axis, nodes, edges_t, label)
  end

  defp scan_axis_lines([], _window, _axis, _nodes, _edges_t, _label), do: :ok

  defp scan_axis_lines([{line, _, _, _} | _] = list, earlier, axis, nodes, edges_t, label) do
    {spans, rest} = take_line(list, line, [])
    check_line_shared(spans, [], label)

    window = Enum.filter(earlier, fn {prev, _} -> line - prev < 6 end)

    for {prev, old} <- window do
      sweep_close(spans, old, [], [], line, prev, axis, nodes, edges_t, label)
    end

    scan_axis_lines(rest, [{line, spans} | window], axis, nodes, edges_t, label)
  end

  defp take_line([{line, lo, hi, i} | rest], line, acc) do
    take_line(rest, line, [{lo, hi, i} | acc])
  end

  defp take_line(rest, _line, acc), do: {Enum.reverse(acc), rest}

  defp check_line_shared([], _active, _label), do: :ok

  defp check_line_shared([{lo, hi, i} | rest], active, label) do
    active = Enum.reject(active, fn {end_, _} -> end_ <= lo end)

    for {_end, other} <- active, other != i do
      flunk("#{label} edges share a line")
    end

    check_line_shared(rest, [{hi, i} | active], label)
  end

  defp sweep_close([], [], _a1, _a2, _line, _prev, _axis, _nodes, _edges_t, _label), do: :ok

  defp sweep_close([{lo1, hi1, i1} | t1], old, a1, a2, line, prev, axis, nodes, edges_t, label)
       when old == [] or lo1 <= elem(hd(old), 0) do
    a2 = Enum.reject(a2, fn {hi2, _} -> hi2 <= lo1 end)

    for {hi2, {lo2, i2}} <- a2, i1 != i2 do
      check_close_hit(lo1, hi1, i1, lo2, hi2, i2, line, prev, axis, nodes, edges_t, label)
    end

    sweep_close(t1, old, [{hi1, {lo1, i1}} | a1], a2, line, prev, axis, nodes, edges_t, label)
  end

  defp sweep_close(cur, [{lo2, hi2, i2} | t2], a1, a2, line, prev, axis, nodes, edges_t, label) do
    a1 = Enum.reject(a1, fn {hi1, _} -> hi1 <= lo2 end)

    for {hi1, {lo1, i1}} <- a1, i1 != i2 do
      check_close_hit(lo1, hi1, i1, lo2, hi2, i2, line, prev, axis, nodes, edges_t, label)
    end

    sweep_close(cur, t2, a1, [{hi2, {lo2, i2}} | a2], line, prev, axis, nodes, edges_t, label)
  end

  defp check_close_hit(lo1, hi1, i1, lo2, hi2, i2, line, prev, axis, nodes, edges_t, label) do
    e1 = elem(edges_t, i1)
    e2 = elem(edges_t, i2)

    if e1.id != e2.id do
      s1 = axis_seg(axis, line, lo1, hi1)
      s2 = axis_seg(axis, prev, lo2, hi2)

      unless same_node_stubs?(s1, s2, nodes) do
        flunk("#{label} #{e1.id} and #{e2.id} run #{line - prev}px apart")
      end
    end
  end

  defp axis_seg(:h, y, lo, hi), do: {{lo, y}, {hi, y}}
  defp axis_seg(:v, x, lo, hi), do: {{x, lo}, {x, hi}}

  defp same_node_stubs?(s1, s2, nodes) do
    case {stub_node(s1, nodes), stub_node(s2, nodes)} do
      {id, id} when not is_nil(id) -> true
      _ -> false
    end
  end

  defp stub_node({{x1, y1}, {x2, y2}}, nodes) do
    case Enum.filter(nodes, &(on_boundary?(x1, y1, &1) or on_boundary?(x2, y2, &1))) do
      [node] -> node.id
      _ -> nil
    end
  end

  defp assert_distinct_ports(nodes, edges, label) do
    by_id = Map.new(nodes, &{&1.id, &1})

    groups =
      for edge <- edges,
          [p1, p2] = endpoints(edge.d),
          {nid, {x, y}} <- [{edge.from, p1}, {edge.to, p2}],
          node = Map.get(by_id, nid),
          side = port_side(x, y, node),
          side != nil do
        {{node.id, side}, {x, y}}
      end
      |> Enum.group_by(&elem(&1, 0), &elem(&1, 1))

    for {{id, side}, pts} <- groups do
      assert length(pts) == length(Enum.uniq(pts)),
             "#{label} repeats a port on #{id} #{side}"
    end
  end

  defp port_side(x, y, node) do
    cond do
      x == node.x and y >= node.y and y <= node.y + node.h -> :left
      x == node.x + node.w and y >= node.y and y <= node.y + node.h -> :right
      y == node.y and x >= node.x and x <= node.x + node.w -> :top
      y == node.y + node.h and x >= node.x and x <= node.x + node.w -> :bottom
      true -> nil
    end
  end

  defp segments(d) when is_binary(d), do: walk_bin(d, nil, [])

  defp walk_bin(<<>>, _cur, acc), do: acc

  defp walk_bin(<<?M, rest::binary>>, _cur, acc) do
    with {:ok, x, r1} <- scan_int(rest),
         {:ok, y, r2} <- scan_int(r1) do
      walk_bin(r2, {x, y}, acc)
    else
      _ -> acc
    end
  end

  defp walk_bin(<<?L, rest::binary>>, {px, py}, acc) do
    with {:ok, x, r1} <- scan_int(rest),
         {:ok, y, r2} <- scan_int(r1) do
      nxt = {x, y}
      acc = if nxt == {px, py}, do: acc, else: [{{px, py}, nxt} | acc]
      walk_bin(r2, nxt, acc)
    else
      _ -> acc
    end
  end

  defp walk_bin(<<?C, rest::binary>>, _cur, acc) do
    with {:ok, _, r1} <- scan_int(rest),
         {:ok, _, r2} <- scan_int(r1),
         {:ok, _, r3} <- scan_int(r2),
         {:ok, _, r4} <- scan_int(r3),
         {:ok, x, r5} <- scan_int(r4),
         {:ok, y, r6} <- scan_int(r5) do
      walk_bin(r6, {x, y}, acc)
    else
      _ -> acc
    end
  end

  defp walk_bin(<<_, rest::binary>>, cur, acc), do: walk_bin(rest, cur, acc)

  defp scan_int(<<c, rest::binary>>) when c in ?0..?9, do: scan_uint(rest, c - ?0, 1)
  defp scan_int(<<?-, c, rest::binary>>) when c in ?0..?9, do: scan_uint(rest, c - ?0, -1)
  defp scan_int(<<_, rest::binary>>), do: scan_int(rest)
  defp scan_int(<<>>), do: :done

  defp scan_uint(<<c, rest::binary>>, acc, sign) when c in ?0..?9 do
    scan_uint(rest, acc * 10 + (c - ?0), sign)
  end

  defp scan_uint(rest, acc, sign), do: {:ok, acc * sign, rest}

  defp edge_path(html, id) do
    html
    |> parse()
    |> Floki.find("##{id} path")
    |> Enum.find_value(fn path ->
      case Floki.attribute(path, "d") do
        [d | _] -> d
        [] -> nil
      end
    end)
  end

  defp node(id, name),
    do: %{id: id, name: name, mode: :run, kind: :def, children: [], transitions: []}

  defp edge(id, from, to), do: %{id: id, from: from, to: to, use: :def}

  defp chain(n) do
    nodes = Enum.map(1..n, &node("n#{&1}", "n#{&1}"))

    edges =
      Enum.map(1..(n - 1), fn i -> edge("e#{i}", "n#{i}", "n#{i + 1}") end)

    %{nodes: nodes, edges: edges}
  end

  defp row(n) do
    %{nodes: Enum.map(1..n, &node("n#{&1}", "n#{&1}")), edges: []}
  end

  defp cycle do
    %{
      nodes: [node("a", "a"), node("b", "b"), node("c", "c")],
      edges: [edge("e1", "a", "b"), edge("e2", "b", "c"), edge("e3", "c", "a")]
    }
  end

  defp self_loop do
    %{nodes: [node("a", "loop")], edges: [edge("e0", "a", "a")]}
  end

  defp parallel do
    %{
      nodes: [node("a", "a"), node("b", "b")],
      edges: [edge("e1", "a", "b"), edge("e2", "a", "b")]
    }
  end

  defp empty_graph, do: %{nodes: [], edges: []}

  defp single, do: %{nodes: [node("a", "only")], edges: []}

  defp compound do
    %{
      nodes: [
        %{
          id: "ping",
          name: "ping",
          mode: :run,
          kind: :session,
          children: [
            %{id: "cfg-ping-wire-0", meeting: "wire"},
            %{id: "cfg-ping-wire-1", meeting: "wire"}
          ],
          transitions: [
            %{
              from: "cfg-ping-wire-0",
              to: "cfg-ping-wire-1",
              label: ["put", "1"],
              meeting: "wire"
            },
            %{
              from: "cfg-ping-wire-1",
              to: "cfg-ping-wire-1",
              label: ["put", "k"],
              meeting: "wire"
            }
          ]
        }
      ],
      edges: []
    }
  end
end
