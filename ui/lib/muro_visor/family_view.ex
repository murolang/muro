defmodule MuroVisor.FamilyView do
  @moduledoc false

  use Phoenix.Component

  @left 24
  @top 16
  @gap 28

  attr :book, :any, default: nil
  attr :families, :list, required: true
  attr :name, :string, default: nil
  attr :view, :any, default: nil
  attr :missing, :boolean, default: false
  attr :choreography, :boolean, default: false
  attr :line, :string, default: nil
  attr :events, :any, default: nil
  attr :trace_error, :string, default: nil
  attr :trace_path, :string, default: nil
  attr :selected, :string, default: nil

  def panel(assigns) do
    view = assigns.view
    picture = layout_of(view)
    replay = replay_of(assigns.book, view, assigns.events)

    assigns =
      assigns
      |> assign(:picture, picture)
      |> assign(:replay, replay)
      |> assign(:holds, holds_of(view))
      |> assign(:relies, relies_of(view))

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
        <p :for={t <- @holds} id={"temporal-#{encode(t.name)}"}>{t.line}</p>
        <p :for={t <- @relies} id={"temporal-relies-#{encode(t.name)}"}>{t.relies}</p>
        <p id="family-readonly">
          Replay reads the file with Muro.Family.Step. The explorer does not step a dispatcher.
        </p>
        <ul id="family-legend">
          <li data-kind="until"><span class="swatch until"></span> held until</li>
          <li data-kind="while"><span class="swatch while"></span> held while</li>
        </ul>
        <div class="graph-scroll">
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
              tabindex="0"
              role="button"
              phx-click="select"
              phx-keydown="select"
              phx-value-id={edge.id}
            >
              <path d={edge.d} fill="none" stroke="#44403c" stroke-opacity="0" stroke-width="12" />
              <path
                class={[edge.class, @selected == edge.id && "selected"]}
                d={edge.d}
                stroke-width="1.75"
                marker-end="url(#family-arrow)"
              />
            </g>
            <g
              :for={node <- @picture.nodes}
              id={node.id}
              class={[@selected == node.id && "selected"]}
              data-ctor={node.ctor}
              data-mark={node.mark}
              data-one-way={if(node.one_way, do: "true")}
              tabindex="0"
              role="button"
              phx-click="select"
              phx-keydown="select"
              phx-value-id={node.id}
            >
              <rect
                class={["node", node.one_way && "one-way"]}
                x={node.x}
                y={node.y}
                width={node.w}
                height={node.h}
              />
              <text class="node-label muro-code" x={node.x + 8} y={node.y + 22}>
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
        <div :if={@replay} id="family-trace">
          <p :if={is_integer(@replay.step)} id="trace-refusal" data-step={@replay.step}>
            refused at step {@replay.step}: {inspect(@replay.reason)}
          </p>
          <p :if={@replay.reason != nil and not is_integer(@replay.step)} id="trace-refusal">
            {inspect(@replay.reason)}
          </p>
          <section :for={row <- @replay.rows} id={"trace-key-#{encode(row.key)}"} data-key={row.key}>
            <h3>{row.key}</h3>
            <p
              :for={kind <- row.kinds}
              id={"trace-#{encode(row.key)}-#{encode(kind.name)}"}
              data-kind={kind.name}
              data-status={kind.status}
              data-waiting={waiting_attr(kind)}
            >
              {kind.name} {kind.status} {waiting_text(kind)}
            </p>
          </section>
        </div>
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
  Place constructors in declaration order and draw each hold edge on
  the right, from the held constructor to the kind it names.
  """
  def layout(nodes, edges) when is_list(nodes) and is_list(edges) do
    width = column_width(nodes)

    {placed, bottom} =
      Enum.reduce(nodes, {[], @top}, fn node, {acc, y} ->
        text = node_phrase(node)
        h = if text, do: 54, else: 36

        row = %{
          ctor: node.ctor,
          mark: node.mark,
          one_way: Map.get(node, :one_way) == true,
          loc: Map.get(node, :loc),
          phrase: text,
          id: "family-node-" <> Muro.Emit.Name.encode(node.ctor),
          x: @left,
          y: y,
          w: width,
          h: h
        }

        {acc ++ [row], y + h + @gap}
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

          [
            Map.merge(edge, %{
              id: id,
              d: curve(from, to, i),
              class: "edge edge-#{edge.kind}"
            })
          ]
        else
          []
        end
      end)

    bulge = 64 + length(edges) * 16

    %{
      nodes: placed,
      edges: drawn,
      width: @left + width + bulge + @left,
      height: max(bottom, @top + 36)
    }
  end

  @doc "Detail for one family node or edge. The id is the one `layout/2` draws."
  def detail(book, %{nodes: nodes, edges: edges, file: file}, id)
      when is_list(book) and is_binary(id) do
    picture = layout(nodes, edges)

    cond do
      node = Enum.find(picture.nodes, &(&1.id == id)) ->
        shown(book, file, node.ctor, node.loc)

      edge = Enum.find(picture.edges, &(&1.id == id)) ->
        shown(book, file, "#{edge.from} #{edge.kind} #{edge.to}", edge.loc)

      true ->
        MuroVisor.Detail.empty()
    end
  end

  def detail(_book, _view, _id), do: MuroVisor.Detail.empty()

  defp layout_of(%{nodes: nodes, edges: edges}), do: layout(nodes, edges)
  defp layout_of(_view), do: nil

  defp holds_of(%{temporals: rows}), do: Enum.filter(rows, &is_binary(&1.line))
  defp holds_of(_view), do: []

  defp relies_of(%{temporals: rows}), do: Enum.filter(rows, &is_binary(&1.relies))
  defp relies_of(_view), do: []

  defp replay_of(book, %{name: name}, events) when is_list(book) and is_list(events) do
    case Muro.Family.trace_picture(book, name, events) do
      {:ok, rows} ->
        %{rows: rows, step: nil, reason: nil}

      {:error, %{step: step, reason: reason, rows: rows}} ->
        %{rows: rows, step: step, reason: reason}

      {:error, reason} ->
        %{rows: [], step: nil, reason: reason}
    end
  end

  defp replay_of(_book, _view, _events), do: nil

  defp shown(book, file, title, loc) do
    %{
      title: title,
      loc: loc_text(file, loc),
      kind: "",
      excerpts: if(is_tuple(loc), do: MuroVisor.Code.excerpts(book, file, loc), else: [])
    }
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

  defp column_width([]), do: 72

  defp column_width(nodes) do
    nodes
    |> Enum.map(fn node ->
      label = text_px(node.ctor)

      case node_phrase(node) do
        nil -> label
        text -> max(label, text_px(text))
      end
    end)
    |> Enum.max()
  end

  defp text_px(text), do: 7 * String.length(text) + 16

  defp curve(%{ctor: ctor} = from, %{ctor: ctor}, n) do
    x = from.x + from.w
    y = from.y + div(from.h, 2)
    bulge = 36 + n * 12
    "M #{x} #{y - 8} C #{x + bulge} #{y - 32}, #{x + bulge} #{y + 32}, #{x} #{y + 8}"
  end

  defp curve(from, to, n) do
    x1 = from.x + from.w
    y1 = from.y + div(from.h, 2)
    x2 = to.x + to.w
    y2 = to.y + div(to.h, 2)
    bulge = max(x1, x2) + 48 + n * 16
    "M #{x1} #{y1} C #{bulge} #{y1}, #{bulge} #{y2}, #{x2} #{y2}"
  end

  defp encode(name) when is_binary(name), do: Muro.Emit.Name.encode(name)
  defp encode(name) when is_atom(name), do: Muro.Emit.Name.encode(Atom.to_string(name))

  defp waiting_text(%{status: :held, waiting: list}) when is_list(list) do
    kinds = list |> Enum.flat_map(&Map.get(&1, :kinds, [])) |> Enum.uniq()
    ids = list |> Enum.flat_map(&Map.get(&1, :ids, []))
    errors = for %{error: err} <- list, do: inspect(err)

    parts =
      []
      |> add_waiting(kinds)
      |> Kernel.++(Enum.map(ids, &"id #{&1}"))
      |> Kernel.++(errors)

    Enum.join(parts, " ")
  end

  defp waiting_text(_kind), do: ""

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
