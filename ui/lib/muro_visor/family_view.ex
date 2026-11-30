defmodule MuroVisor.FamilyView do
  @moduledoc false

  use Phoenix.Component

  @left 24
  @top 48
  @row_gap 20
  @col_gap 128

  attr :book, :any, default: nil
  attr :families, :list, required: true
  attr :name, :string, default: nil
  attr :view, :any, default: nil
  attr :missing, :boolean, default: false
  attr :choreography, :boolean, default: false
  attr :line, :string, default: nil
  attr :events, :any, default: nil
  attr :at, :any, default: nil
  attr :trace_error, :string, default: nil
  attr :trace_path, :string, default: nil
  attr :selected, :string, default: nil

  def panel(assigns) do
    view = assigns.view
    picture = layout_of(view)
    replay = replay_of(assigns.book, view, assigns.events, assigns.at)
    {replay, picture} = present(replay, assigns.selected, picture)
    holds = holds_of(view)

    assigns =
      assigns
      |> assign(:picture, picture)
      |> assign(:replay, replay)
      |> assign(:holds, holds)
      |> assign(:relies, relies_of(view))
      |> assign(:columns, columns_of(picture))
      |> assign(:temporal_summary, temporal_summary(length(holds)))

    ~H"""
    <div class="graph-pane family-pane">
      <nav class="views">
        <.link id="view-meetings" patch="/">Meetings</.link>
        <MuroVisor.Nav.families families={@families} current={@name} trace={@trace_path} />
        <.link id="view-all" patch="/?view=all">All definitions</.link>
        <.link id="view-synth" patch="/?view=synth">Synthesis</.link>
      </nav>
      <p :if={@missing} id="family-missing">no such family</p>
      <div :if={@choreography} id="family-choreography">
        <p id="family-line">{@line}</p>
        <p id="family-choreography-note">
          This version draws the hold graph of a family of a meeting.
          A family of a choreography is this line.
        </p>
      </div>
      <p :if={is_nil(@view) and not @missing and not @choreography and @line} id="family-kind">
        {@line}
      </p>
      <div :if={@view} id="family-sheet">
        <p id="family-line">{@view.line}</p>
        <p :if={@view.redeliver} id="family-redeliver">may redeliver</p>
        <p :if={@view.revert} id="family-revert">may revert</p>
        <p :if={@view.contracts != []} id="family-contracts">
          <span :for={c <- @view.contracts} data-entry={to_string(c.entry)}>
            {c.spell}{if c.skip, do: " skip"}
          </span>
        </p>
        <div :if={@replay} id="family-run">
          <div id="trace-once">
            <div
              :for={step <- @replay.once}
              id={step.dom}
              class={[band_class(step), @selected == step.dom && "selected"]}
              data-phase={step.phase}
              data-closed={to_string(step.closed)}
              data-keys={Enum.join(step.keys, ",")}
              data-lit={step.lit && "true"}
              data-refused={step.refused}
              tabindex="0"
              role="button"
              phx-click="select"
              phx-keydown="select"
              phx-value-id={step.dom}
            >
              {once_text(step)}
              <span :if={is_binary(step.doc)} class="band-doc">{step.doc}</span>
            </div>
          </div>
          <table id="family-grid">
            <thead>
              <tr>
                <th>key</th>
                <th :for={col <- @columns}>
                  {col.name}<span :if={is_binary(col.doc)} class="col-doc">{col.doc}</span>
                </th>
              </tr>
            </thead>
            <tbody>
              <tr :for={row <- @replay.rows} id={"trace-key-#{encode(row.key)}"} data-key={row.key}>
                <th>{row.key}</th>
                <td
                  :for={kind <- row.kinds}
                  id={kind.id}
                  class={[cell_class(kind), @selected == kind.id && "selected"]}
                  data-kind={kind.name}
                  data-status={kind.status}
                  data-waiting={waiting_attr(kind)}
                  data-open={kind.open && "true"}
                  data-lit={kind.lit && "true"}
                  data-refused={kind.refused}
                  tabindex="0"
                  role="button"
                  phx-click="select"
                  phx-keydown="select"
                  phx-value-id={kind.id}
                >
                  {kind.name} {kind.status} {waiting_text(kind)}
                  <span :if={kind.refused}>{kind.refused}</span>
                </td>
              </tr>
            </tbody>
          </table>
          <p :for={line <- @replay.lines} id={"trace-line-#{encode(line.key)}"}>{line.text}</p>
          <p :if={is_integer(@replay.step)} id="trace-refusal" data-step={@replay.step}>
            refused at step {@replay.step}: {inspect(@replay.reason)}
          </p>
          <p :if={@replay.reason != nil and not is_integer(@replay.step)} id="trace-refusal">
            {inspect(@replay.reason)}
          </p>
          <div id="trace-position" data-at={@replay.shown} data-total={@replay.total}>
            <.link
              :if={@replay.shown > 0}
              id="trace-prev"
              patch={run_patch(@name, @trace_path, @replay.shown - 1)}
            >
              prev
            </.link>
            <span :if={@replay.shown == 0} id="trace-prev" data-disabled="true">prev</span>
            <span id="trace-at">after {@replay.shown} of {@replay.total}</span>
            <.link
              :if={@replay.forward}
              id="trace-next"
              patch={run_patch(@name, @trace_path, @replay.shown + 1)}
            >
              next
            </.link>
            <span :if={not @replay.forward} id="trace-next" data-disabled="true">next</span>
          </div>
          <ol id="trace-events">
            <li
              :for={{event, i} <- Enum.with_index(@replay.all)}
              id={"trace-event-#{i}"}
              class={event_class(i, @replay)}
            >
              {event_text(event)}
              <span :if={@replay.step == i}>{inspect(@replay.reason)}</span>
            </li>
          </ol>
        </div>
        <details :if={@replay} id="family-temporals">
          <summary id="family-temporals-summary">{@temporal_summary}</summary>
          <p :for={t <- @holds} id={"temporal-#{encode(t.name)}"}>{t.line}</p>
          <p :for={t <- @relies} id={"temporal-relies-#{encode(t.name)}"}>{t.relies}</p>
        </details>
        <p :for={t <- @holds} :if={is_nil(@replay)} id={"temporal-#{encode(t.name)}"}>{t.line}</p>
        <p :for={t <- @relies} :if={is_nil(@replay)} id={"temporal-relies-#{encode(t.name)}"}>
          {t.relies}
        </p>
        <p id="family-readonly">
          Replay reads the file with Muro.Family.Step. The explorer does not step a dispatcher.
        </p>
        <ul id="family-legend">
          <li data-kind="until"><span class="swatch until"></span> held until</li>
          <li data-kind="while"><span class="swatch while"></span> held while</li>
        </ul>
        <div class="family-graph-scroll">
          <svg
            id="family-graph"
            xmlns="http://www.w3.org/2000/svg"
            width={@picture.width}
            height={@picture.height}
            viewBox={"0 0 #{@picture.width} #{@picture.height}"}
          >
            <defs>
              <marker
                id="family-arrow"
                viewBox="0 0 8 8"
                refX="7"
                refY="4"
                markerWidth="8"
                markerHeight="8"
                orient="auto"
              >
                <path d="M0,0 L8,4 L0,8 Z" fill="context-stroke" />
              </marker>
            </defs>
            <g
              :for={edge <- @picture.edges}
              id={edge.id}
              data-from={edge.from}
              data-to={edge.to}
              data-kind={edge.kind}
              data-every={Map.get(edge, :every) && "true"}
              tabindex="0"
              role="button"
              phx-click="select"
              phx-keydown="select"
              phx-value-id={edge.id}
            >
              <path d={edge.d} fill="none" stroke="#44403c" stroke-opacity="0" stroke-width="12" />
              <path
                class={["edge edge-#{edge.kind}", @selected == edge.id && "selected"]}
                d={edge.d}
                stroke-width="1.75"
                marker-end="url(#family-arrow)"
              />
              <text :if={edge.label} class="edge-label" x={edge.lx} y={edge.ly} text-anchor="middle">
                {edge.label}
              </text>
            </g>
            <g
              :for={node <- @picture.nodes}
              id={node.id}
              class={[@selected == node.id && "selected", node.lit && "lit"]}
              data-ctor={node.ctor}
              data-mark={mark_text(node.mark)}
              data-node={node.node}
              data-lit={node.lit && "true"}
              data-one-way={if(node.one_way, do: "true")}
              data-doc={node.doc}
              tabindex="0"
              role="button"
              phx-click="select"
              phx-keydown="select"
              phx-value-id={node.id}
            >
              <title :if={is_binary(node.doc)}>{node.doc}</title>
              <rect
                class={["node", node.one_way && "one-way"]}
                x={node.x}
                y={node.y}
                width={node.w}
                height={node.h}
                rx={node.rx}
              />
              <text
                class="node-label muro-code"
                x={if(node.node == "once", do: node.x + div(node.w, 2), else: node.x + 8)}
                y={node.y + 22}
                text-anchor={if(node.node == "once", do: "middle", else: "start")}
              >
                {MuroVisor.Code.svg(node.ctor)}
              </text>
              <text :if={node.phrase} class="node-mark" x={node.x + 8} y={node.y + 40}>
                {node.phrase}
              </text>
            </g>
          </svg>
        </div>
        <p :if={@trace_error} id="family-trace-error">{@trace_error}</p>
        <p :if={is_nil(@events) and is_nil(@trace_error)} id="family-trace-missing">
          No trace is loaded. An event list opens with ?trace=.
        </p>
      </div>
    </div>
    """
  end

  @doc "One entry per family, in book order."
  def catalog(book) when is_list(book) do
    for %{kind: :family, name: name} = fam <- book do
      %{
        name: name,
        dom: Muro.Emit.Name.encode(name),
        line: Muro.Family.line(fam),
        choreography: is_nil(fam.key),
        href: "/?family=#{URI.encode_www_form(name)}"
      }
    end
  end

  def catalog(_book), do: []

  @doc """
  Place the hold graph left to right.

  A node is one constructor, then one `for every key` step. An edge
  runs from the named kind to the constructor the rule holds. A
  `for every key` edge is labelled. A cycle cannot walk longer than
  the node list.
  """
  def layout(nodes, edges) when is_list(nodes) and is_list(edges) do
    ranks = rank_map(nodes, edges)
    widths = column_widths(nodes, ranks)

    {placed, _ys} =
      Enum.reduce(nodes, {[], %{}}, fn node, {acc, ys} ->
        rank = Map.get(ranks, node.ctor, 0)
        y = Map.get(ys, rank, @top)
        once? = once_node?(node)
        text = node_phrase(node)
        h = if once? or is_nil(text), do: 36, else: 54

        row = %{
          ctor: node.ctor,
          mark: node.mark,
          one_way: Map.get(node, :one_way) == true,
          node: if(once?, do: "once"),
          loc: Map.get(node, :loc),
          doc: Map.get(node, :doc),
          phrase: text,
          id: node_id(node.ctor),
          x: column_x(rank, widths),
          y: y,
          w: Map.get(widths, rank, 72),
          h: h,
          rx: if(once?, do: div(h, 2), else: 0),
          lit: false
        }

        {acc ++ [row], Map.put(ys, rank, y + h + @row_gap)}
      end)

    by_ctor = Map.new(placed, &{&1.ctor, &1})

    drawn =
      edges
      |> Enum.with_index()
      |> Enum.flat_map(fn {edge, i} ->
        from = Map.get(by_ctor, edge.from)
        to = Map.get(by_ctor, edge.to)

        if from && to do
          id =
            "family-edge-#{Muro.Emit.Name.encode(edge.from)}-#{edge.kind}-#{Muro.Emit.Name.encode(edge.to)}-#{i}"

          label = if Map.get(edge, :every), do: "for every key"
          %{x: lx, y: ly} = label_at(from, to)

          [
            Map.merge(edge, %{
              id: id,
              d: curve(from, to, i),
              class: "edge edge-#{edge.kind}",
              label: label,
              lx: lx,
              ly: ly
            })
          ]
        else
          []
        end
      end)

    right =
      case placed do
        [] -> @left
        _ -> Enum.max(Enum.map(placed, &(&1.x + &1.w)))
      end

    bottom =
      case placed do
        [] -> @top + 36
        _ -> Enum.max(Enum.map(placed, &(&1.y + &1.h))) + 16
      end

    loop = if Enum.any?(edges, &(&1.from == &1.to)), do: 72, else: 28

    %{
      nodes: placed,
      edges: drawn,
      width: right + loop,
      height: max(bottom, @top + 36)
    }
  end

  @doc "Detail for one family node, edge, cell, or once band."
  def detail(book, view, id, events \\ nil, at \\ nil)

  def detail(book, %{nodes: nodes, edges: edges, file: file} = view, id, events, at)
      when is_list(book) and is_binary(id) do
    picture = layout(nodes, edges)
    replay = replay_of(book, view, events, at)
    step = if replay, do: Enum.find(replay.once, &(&1.dom == id))
    cell = if replay, do: find_cell(replay, id)

    cond do
      node = Enum.find(picture.nodes, &(&1.id == id)) ->
        shown(book, file, node.ctor, node.loc)

      edge = Enum.find(picture.edges, &(&1.id == id)) ->
        shown(book, file, "#{edge.from} #{edge.kind} #{edge.to}", edge.loc)

      is_map(step) ->
        shown(book, file, step.kind, node_loc(picture, step.kind), "id #{step.row_id}")

      is_map(cell) ->
        shown(book, file, "#{cell.key} #{cell.name}", node_loc(picture, cell.name), cell.detail)

      true ->
        MuroVisor.Detail.empty()
    end
  end

  def detail(_book, _view, _id, _events, _at), do: MuroVisor.Detail.empty()

  defp layout_of(%{nodes: nodes, edges: edges}), do: layout(nodes, edges)
  defp layout_of(_view), do: nil

  defp columns_of(%{nodes: nodes}) do
    for node <- nodes, node.node != "once" do
      %{name: node.ctor, doc: if(is_binary(node.doc), do: node.doc)}
    end
  end

  defp columns_of(_picture), do: []

  defp holds_of(%{temporals: rows}), do: Enum.filter(rows, &is_binary(&1.line))
  defp holds_of(_view), do: []

  defp relies_of(%{temporals: rows}), do: Enum.filter(rows, &is_binary(&1.relies))
  defp relies_of(_view), do: []

  defp temporal_summary(1), do: "1 temporal holds"
  defp temporal_summary(n) when is_integer(n), do: "#{n} temporals hold"

  defp replay_of(book, %{name: name}, events, at) when is_list(book) and is_list(events) do
    total = length(events)
    shown = limit_at(at, total)

    case Muro.Family.trace_run(book, name, Enum.take(events, shown)) do
      {:ok, pack} ->
        pack_replay(pack, events, shown, total, nil)

      {:error, %{step: step, reason: reason} = err} when is_integer(step) ->
        pack = %{
          rows: Map.get(err, :rows, []),
          once: Map.get(err, :once, []),
          live: Map.get(err, :live, [])
        }

        pack_replay(pack, events, step, total, {step, reason})

      {:error, reason} ->
        %{
          rows: [],
          once: [],
          live: [],
          lines: [],
          step: nil,
          reason: reason,
          shown: 0,
          total: total,
          forward: false,
          all: events
        }
    end
  end

  defp replay_of(_book, _view, _events, _at), do: nil

  defp limit_at(at, total) when is_integer(at) and at >= 0, do: min(at, total)
  defp limit_at(_at, total), do: total

  defp pack_replay(pack, events, shown, total, refusal) do
    {step, reason} =
      case refusal do
        {step, reason} -> {step, reason}
        nil -> {nil, nil}
      end

    %{
      rows: pack.rows,
      once: Enum.map(pack.once, &present_once/1),
      live: pack.live,
      lines: [],
      step: step,
      reason: reason,
      shown: shown,
      total: total,
      forward: is_nil(refusal) and shown < total,
      all: events
    }
  end

  defp present(nil, _selected, picture), do: {nil, quiet(picture)}

  defp present(replay, selected, picture) do
    event = if is_integer(replay.step), do: Enum.at(replay.all, replay.step)
    {rows, once} = mark_refused(replay.rows, replay.once, replay.live, event, replay.reason)
    rows = Enum.map(rows, &decorate_row/1)
    replay = %{replay | rows: rows, once: once}
    sets = drop_selected(light_sets(selected, replay, picture), selected)
    rows = Enum.map(rows, &light_row(&1, sets))
    once = Enum.map(once, &light_band(&1, sets))
    once = Enum.map(once, &put_band_doc(&1, picture))
    replay = %{replay | rows: rows, once: once, lines: sentences(rows)}
    {replay, stamp(picture, sets)}
  end

  defp quiet(nil), do: nil
  defp quiet(picture), do: stamp(picture, empty_sets())

  defp stamp(nil, _sets), do: nil

  defp stamp(picture, sets) do
    nodes =
      Enum.map(picture.nodes, fn node ->
        %{node | lit: MapSet.member?(sets.nodes, node.id)}
      end)

    %{picture | nodes: nodes}
  end

  defp put_band_doc(step, %{nodes: nodes}) do
    doc =
      Enum.find_value(nodes, fn node ->
        if node.node == "once" and node.ctor == step.kind and is_binary(node.doc), do: node.doc
      end)

    if is_binary(doc), do: Map.put(step, :doc, doc), else: step
  end

  defp put_band_doc(step, _), do: step

  defp present_once(row) do
    why = if is_map(Map.get(row, :waiting_on)), do: row.waiting_on, else: %{}

    closed =
      cond do
        Map.has_key?(why, :closed) -> why.closed == true
        row.phase in [:open, :resolved] -> true
        true -> false
      end

    %{
      dom: "trace-once-" <> encode(row.kind),
      kind: row.kind,
      phase: row.phase,
      row_id: row.id,
      closed: closed,
      keys: Map.get(why, :keys, []),
      refused: nil,
      lit: false
    }
  end

  defp decorate_row(row) do
    kinds =
      Enum.map(row.kinds, fn kind ->
        Map.merge(kind, %{
          id: cell_id(row.key, kind.name),
          open: kind.status == :open,
          lit: false,
          refused: Map.get(kind, :refused)
        })
      end)

    %{row | kinds: kinds}
  end

  defp sentences(rows) do
    Enum.map(rows, fn row ->
      parts =
        for kind <- row.kinds, kind.status in [:open, :held] do
          case kind.status do
            :open ->
              "#{kind.name} is open"

            :held ->
              case waiting_kinds(kind) do
                [] -> "#{kind.name} waits"
                names -> "#{kind.name} waits for " <> Enum.join(names, ", ")
              end
          end
        end

      text =
        case parts do
          [] -> "#{row.key}: nothing is open"
          _ -> "#{row.key}: " <> Enum.join(parts, "; ")
        end

      %{key: row.key, text: text}
    end)
  end

  defp mark_refused(rows, once, _live, _event, nil), do: {rows, once}
  defp mark_refused(rows, once, _live, nil, _reason), do: {rows, once}

  defp mark_refused(rows, once, live, event, reason) do
    text = inspect(reason)

    case refusal_place(event, rows, once, live) do
      {:cell, key, kind} -> {mark_cell(rows, key, kind, text), once}
      {:band, kind} -> {rows, mark_bands(once, &(&1.kind == kind), text)}
      :bands -> {rows, mark_bands(once, fn _ -> true end, text)}
      _ -> {rows, once}
    end
  end

  defp mark_cell(rows, key, kind, text) do
    Enum.map(rows, fn row ->
      if row.key == key do
        kinds =
          Enum.map(row.kinds, fn cell ->
            if cell.name == kind, do: Map.put(cell, :refused, text), else: cell
          end)

        %{row | kinds: kinds}
      else
        row
      end
    end)
  end

  defp mark_bands(once, pred, text) do
    Enum.map(once, fn step ->
      if pred.(step), do: %{step | refused: text}, else: step
    end)
  end

  defp refusal_place({:arrive, key, kind, _}, _rows, _once, _live) when is_binary(kind),
    do: {:cell, key, kind}

  defp refusal_place({:close_keys}, _rows, _once, _live), do: :bands

  defp refusal_place({op, id}, rows, once, live)
       when op in [:resolved, :withdraw, :revert, :rerun, :meet] and is_integer(id) do
    cond do
      step = Enum.find(once, &(&1.row_id == id)) ->
        {:band, step.kind}

      row = Enum.find(live, &(Map.get(&1, :id) == id and Map.get(&1, :key) != :once)) ->
        {:cell, row.key, row.kind}

      true ->
        waiting_place(rows, id)
    end
  end

  defp refusal_place(_event, _rows, _once, _live), do: nil

  defp waiting_place(rows, id) do
    Enum.find_value(rows, fn row ->
      Enum.find_value(row.kinds, fn kind ->
        if Enum.any?(kind.waiting || [], &(Map.get(&1, :id) == id)),
          do: {:cell, row.key, kind.name}
      end)
    end)
  end

  defp light_sets(nil, _replay, _picture), do: empty_sets()
  defp light_sets(_selected, _replay, nil), do: empty_sets()

  defp light_sets(selected, replay, picture) do
    cond do
      band = Enum.find(replay.once, &(&1.dom == selected)) ->
        light_band_targets(band, picture)

      cell = find_kind(replay, selected) ->
        light_cell_targets(cell, replay)

      true ->
        empty_sets()
    end
  end

  defp light_band_targets(%{phase: :held, kind: kind, keys: keys}, picture) do
    from = until_from(picture.edges, kind)

    cells =
      if from do
        MapSet.new(for key <- keys, do: cell_id(key, from))
      else
        MapSet.new()
      end

    nodes = if from, do: MapSet.new([node_id(from)]), else: MapSet.new()
    %{cells: cells, nodes: nodes, bands: MapSet.new()}
  end

  defp light_band_targets(_band, _picture), do: empty_sets()

  defp light_cell_targets(%{status: :held, key: key, name: name, waiting: waiting}, replay) do
    kinds = waiting_kinds(%{waiting: waiting})

    %{
      cells: MapSet.new(for kind <- kinds, do: cell_id(key, kind)),
      nodes: MapSet.new(for kind <- kinds, do: node_id(kind)),
      bands: MapSet.new(for step <- replay.once, step.kind in kinds, do: step.dom)
    }
    |> drop_selected(cell_id(key, name))
    |> drop_selected(node_id(name))
  end

  defp light_cell_targets(_cell, _replay), do: empty_sets()

  defp until_from(edges, kind) do
    Enum.find_value(edges, fn edge ->
      if edge.to == kind and Map.get(edge, :every), do: edge.from
    end)
  end

  defp drop_selected(sets, nil), do: sets

  defp drop_selected(sets, selected) do
    %{
      cells: MapSet.delete(sets.cells, selected),
      nodes: MapSet.delete(sets.nodes, selected),
      bands: MapSet.delete(sets.bands, selected)
    }
  end

  defp empty_sets, do: %{cells: MapSet.new(), nodes: MapSet.new(), bands: MapSet.new()}

  defp light_row(row, sets) do
    kinds =
      Enum.map(row.kinds, fn kind ->
        %{kind | lit: MapSet.member?(sets.cells, kind.id)}
      end)

    %{row | kinds: kinds}
  end

  defp light_band(step, sets) do
    %{step | lit: MapSet.member?(sets.bands, step.dom)}
  end

  defp find_cell(replay, id) do
    case find_kind(replay, id) do
      nil -> nil
      %{key: key, name: name} -> %{key: key, name: name, detail: detail_ids(replay, key, name)}
    end
  end

  defp find_kind(replay, id) do
    Enum.find_value(replay.rows, fn row ->
      Enum.find_value(row.kinds, fn kind ->
        if cell_id(row.key, kind.name) == id, do: Map.put(kind, :key, row.key)
      end)
    end)
  end

  defp detail_ids(replay, key, kind_name) do
    live = for %{key: ^key, kind: ^kind_name, id: id} <- replay.live, do: id

    held =
      case Enum.find(replay.rows, &(&1.key == key)) do
        nil ->
          []

        row ->
          case Enum.find(row.kinds, &(&1.name == kind_name)) do
            %{waiting: list} when is_list(list) ->
              for %{id: id} <- list, is_integer(id), do: id

            _ ->
              []
          end
      end

    case Enum.uniq(live ++ held) do
      [] -> ""
      ids -> Enum.map_join(ids, ", ", &"id #{&1}")
    end
  end

  defp shown(book, file, title, loc, kind \\ "") do
    %{
      title: title,
      loc: loc_text(file, loc),
      kind: kind,
      excerpts: if(is_tuple(loc), do: MuroVisor.Code.excerpts(book, file, loc), else: [])
    }
  end

  defp node_loc(picture, name) do
    case Enum.find(picture.nodes, &(&1.ctor == name)) do
      nil -> nil
      node -> node.loc
    end
  end

  defp loc_text(file, {line, col})
       when is_binary(file) and is_integer(line) and is_integer(col) do
    MuroVisor.Detail.show({file, line, col})
  end

  defp loc_text(_file, loc), do: MuroVisor.Detail.show(loc)

  defp node_phrase(node) do
    phrase(Map.get(node, :mark), Map.get(node, :one_way) == true)
  end

  defp phrase(mark, true) do
    case phrase(mark, false) do
      nil -> "never reverted"
      text -> text <> ", never reverted"
    end
  end

  defp phrase(:never, false), do: "never held"
  defp phrase(:earlier, false), do: "held while earlier unresolved"
  defp phrase(:any, false), do: "held while any unresolved"
  defp phrase(_mark, false), do: nil

  defp once_node?(node), do: Map.get(node, :node) == "once" or node.mark == :once

  defp mark_text(nil), do: nil
  defp mark_text(mark), do: to_string(mark)

  defp rank_map(nodes, edges) do
    names = Enum.map(nodes, & &1.ctor)
    cap = max(length(names), 1)

    preds =
      Enum.reduce(edges, %{}, fn
        %{from: from, to: to}, acc when from != to ->
          Map.update(acc, to, [from], &[from | &1])

        _edge, acc ->
          acc
      end)

    Enum.reduce(names, %{}, fn name, ranks ->
      {_rank, ranks} = rank_of(name, preds, ranks, MapSet.new(), cap)
      ranks
    end)
  end

  defp rank_of(name, _preds, ranks, _seen, _cap) when is_map_key(ranks, name) do
    {ranks[name], ranks}
  end

  defp rank_of(name, preds, ranks, seen, cap) do
    if MapSet.member?(seen, name) or MapSet.size(seen) >= cap do
      {0, Map.put(ranks, name, 0)}
    else
      {best, ranks} =
        Enum.reduce(Map.get(preds, name, []), {0, ranks}, fn pred, {best, ranks} ->
          {rank, ranks} = rank_of(pred, preds, ranks, MapSet.put(seen, name), cap)
          {max(best, rank + 1), ranks}
        end)

      best = min(best, cap)
      {best, Map.put(ranks, name, best)}
    end
  end

  defp column_widths(nodes, ranks) do
    nodes
    |> Enum.group_by(&Map.get(ranks, &1.ctor, 0))
    |> Map.new(fn {rank, group} -> {rank, column_width(group)} end)
  end

  defp column_x(rank, _widths) when rank <= 0, do: @left

  defp column_x(rank, widths) do
    Enum.reduce(0..(rank - 1), @left, fn r, x ->
      x + Map.get(widths, r, 72) + @col_gap
    end)
  end

  defp column_width([]), do: 72

  defp column_width(nodes) do
    nodes
    |> Enum.map(fn node ->
      label = text_px(node.ctor) + if(once_node?(node), do: 28, else: 0)

      case node_phrase(node) do
        nil -> label
        text -> max(label, text_px(text))
      end
    end)
    |> Enum.max()
    |> max(72)
  end

  defp text_px(text), do: 7 * String.length(to_string(text)) + 16

  defp curve(%{ctor: ctor} = from, %{ctor: ctor}, n) do
    x = from.x + div(from.w, 2)
    y = from.y
    bulge = 28 + n * 10
    "M #{x - 12} #{y} C #{x - 28} #{y - bulge}, #{x + 28} #{y - bulge}, #{x + 12} #{y}"
  end

  defp curve(from, to, n) do
    x1 = from.x + from.w
    y1 = from.y + div(from.h, 2)
    x2 = to.x
    y2 = to.y + div(to.h, 2)

    if x2 <= x1 do
      mid = min(from.y, to.y) - 28 - n * 10
      "M #{x1} #{y1} C #{x1 + 28} #{mid}, #{x2 - 28} #{mid}, #{x2} #{y2}"
    else
      c = x1 + div(x2 - x1, 2)
      dy = n * 8
      "M #{x1} #{y1} C #{c} #{y1 + dy}, #{c} #{y2 + dy}, #{x2} #{y2}"
    end
  end

  defp label_at(%{ctor: ctor} = from, %{ctor: ctor}) do
    %{x: from.x + div(from.w, 2), y: from.y - 30}
  end

  defp label_at(from, to) do
    x1 = from.x + from.w
    y1 = from.y + div(from.h, 2)
    x2 = to.x
    y2 = to.y + div(to.h, 2)
    %{x: div(x1 + x2, 2), y: div(y1 + y2, 2) - 12}
  end

  defp node_id(name), do: "family-node-" <> encode(name)
  defp cell_id(key, kind), do: "trace-#{encode(key)}-#{encode(kind)}"

  defp encode(name) when is_binary(name), do: Muro.Emit.Name.encode(name)
  defp encode(name) when is_atom(name), do: Muro.Emit.Name.encode(Atom.to_string(name))

  defp run_patch(name, trace_path, at) do
    query =
      [{"family", name}, {"trace", trace_path}, {"at", at}]
      |> Enum.reject(fn {_key, value} -> is_nil(value) end)
      |> Map.new(fn {key, value} -> {key, to_string(value)} end)
      |> URI.encode_query()

    "/?" <> query
  end

  defp event_class(i, replay) do
    cond do
      replay.step == i -> "refused"
      replay.shown > 0 and i == replay.shown - 1 -> "current"
      i < replay.shown -> "applied"
      true -> nil
    end
  end

  defp event_text({:arrive, key, kind, index}), do: "arrive #{key} #{kind} #{index}"
  defp event_text({:resolved, id}), do: "resolved #{id}"
  defp event_text({:withdraw, id}), do: "withdraw #{id}"
  defp event_text({:revert, id}), do: "revert #{id}"
  defp event_text({:rerun, id}), do: "rerun #{id}"
  defp event_text({:meet, id}), do: "meet #{id}"
  defp event_text({:skip, key, index}), do: "skip #{key} #{index}"
  defp event_text({:drop, key}), do: "drop #{key}"
  defp event_text({:skip_below, index}), do: "skip_below #{index}"
  defp event_text({:close_keys}), do: "close_keys"
  defp event_text(other), do: inspect(other)

  defp once_text(step) do
    base = "#{step.kind} #{step.phase} closed: #{step.closed}"

    base =
      cond do
        step.phase == :held and step.keys != [] ->
          base <> " waiting for " <> Enum.join(step.keys, ", ")

        true ->
          base
      end

    if step.refused, do: base <> " " <> step.refused, else: base
  end

  defp cell_class(kind) do
    ["phase-#{kind.status}", kind.open && "is-open", kind.lit && "lit", kind.refused && "refused"]
    |> Enum.filter(&is_binary/1)
    |> Enum.join(" ")
  end

  defp band_class(step) do
    ["phase-#{step.phase}", step.lit && "lit", step.refused && "refused"]
    |> Enum.filter(&is_binary/1)
    |> Enum.join(" ")
  end

  defp waiting_text(%{status: :held, waiting: list}) when is_list(list) do
    kinds = list |> Enum.flat_map(&Map.get(&1, :kinds, [])) |> Enum.uniq()
    errors = for %{error: err} <- list, do: inspect(err)

    parts =
      []
      |> add_waiting(kinds)
      |> Kernel.++(errors)

    Enum.join(parts, " ")
  end

  defp waiting_text(_kind), do: ""

  defp waiting_kinds(%{waiting: list}) when is_list(list) do
    list |> Enum.flat_map(&Map.get(&1, :kinds, [])) |> Enum.uniq()
  end

  defp waiting_kinds(_kind), do: []

  defp add_waiting(parts, []), do: parts
  defp add_waiting(parts, kinds), do: parts ++ ["waiting on " <> Enum.join(kinds, ", ")]

  defp waiting_attr(%{status: :held, waiting: list}) when is_list(list) do
    case list |> Enum.flat_map(&Map.get(&1, :kinds, [])) |> Enum.uniq() do
      [] -> nil
      kinds -> Enum.join(kinds, ",")
    end
  end

  defp waiting_attr(_kind), do: nil
end
