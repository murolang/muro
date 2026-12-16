defmodule MuroVisor.FamilyViewTest do
  use MuroVisor.ConnCase, async: false

  @moduletag timeout: 180_000

  @release Path.expand("../../examples/keyed-release.muro", __DIR__)
  @front Path.expand("../../examples/keyed-release-front.json", __DIR__)
  @publish Path.expand("../../examples/keyed-publish.muro", __DIR__)
  @publish_trace Path.expand("fixtures/keyed-publish-two.json", __DIR__)

  setup_all do
    assert {:ok, _stamp} = MuroVisor.Book.open(@release)
    :ok
  end

  test "a family trace is a JSON array of events, in either shape" do
    assert {:ok, events} = MuroVisor.FamilyTrace.load(@front)

    assert events == [
             {:arrive, "site", "front", 0},
             {:arrive, "site", "schema", 1},
             {:arrive, "site", "worker", 2},
             {:resolved, 0}
           ]

    object =
      Jason.encode!([
        %{"op" => "arrive", "key" => "site", "kind" => "front", "index" => 0},
        %{"op" => "resolved", "id" => 0},
        %{"op" => "withdraw", "id" => 1},
        %{"op" => "revert", "id" => 2},
        %{"op" => "rerun", "id" => 3},
        %{"op" => "meet", "id" => 4},
        %{"op" => "skip", "key" => "site", "index" => 5},
        %{"op" => "drop", "key" => "site"},
        %{"op" => "skip_below", "index" => -1}
      ])

    assert {:ok,
            [
              {:arrive, "site", "front", 0},
              {:resolved, 0},
              {:withdraw, 1},
              {:revert, 2},
              {:rerun, 3},
              {:meet, 4},
              {:skip, "site", 5},
              {:drop, "site"},
              {:skip_below, -1}
            ]} = MuroVisor.FamilyTrace.decode(object)

    assert {:ok, [{:close_keys}]} = MuroVisor.FamilyTrace.decode(~s([["close_keys"]]))
    assert {:ok, [{:close_keys}]} = MuroVisor.FamilyTrace.decode(~s([{"op":"close_keys"}]))

    assert MuroVisor.FamilyTrace.decode("nope") == {:error, "the trace is not JSON"}
    assert MuroVisor.FamilyTrace.decode("{}") == {:error, "the trace is not a JSON array"}
    assert MuroVisor.FamilyTrace.decode("[1]") == {:error, "the trace is not a family event"}

    assert MuroVisor.FamilyTrace.decode(~s([["arrive","site","front",1.5]])) ==
             {:error, "the trace is not a family event"}

    assert MuroVisor.FamilyTrace.decode(~s([["arrive","site","",0]])) ==
             {:error, "the trace is not a family event"}

    assert MuroVisor.FamilyTrace.load(Path.join(System.tmp_dir!(), "no-such-family-trace.json")) ==
             {:error, "no such trace"}
  end

  test "while and until are different strokes, and a self-edge loops" do
    src = """
    data Step : Type where
      front : Step
      worker : Step
    family rollout : slot per key of Step
      front never held
      worker held until front resolved, held while worker unresolved
    """

    assert {:ok, book} = Muro.Parser.parse(src)
    assert {:ok, view} = Muro.Family.view(book, "rollout")
    picture = MuroVisor.FamilyView.layout(view.nodes, view.edges)
    assert Enum.map(picture.nodes, & &1.ctor) == ["front", "worker"]
    assert Enum.find(picture.nodes, &(&1.ctor == "front")).phrase == "never held"
    assert Enum.find(picture.edges, &(&1.kind == :until)).class == "edge edge-until"
    loop = Enum.find(picture.edges, &(&1.kind == :while and &1.from == &1.to))
    assert loop.class == "edge edge-while"
    assert loop.d =~ "C"
  end

  test "a never reverted constructor is a dashed node" do
    src = """
    data Step : Type where
      front : Step
      worker : Step
    family rollout : slot per key of Step may revert
      front never held
      worker held until front resolved, never reverted
    """

    assert {:ok, book} = Muro.Parser.parse(src)
    assert {:ok, view} = Muro.Family.view(book, "rollout")
    picture = MuroVisor.FamilyView.layout(view.nodes, view.edges)
    front = Enum.find(picture.nodes, &(&1.ctor == "front"))
    worker = Enum.find(picture.nodes, &(&1.ctor == "worker"))
    assert front.phrase == "never held"
    assert front.one_way == false
    assert front.h == 54
    assert worker.phrase == "never reverted"
    assert worker.one_way == true
    assert worker.h == 54

    assert File.read!(Path.expand("../lib/muro_visor/layouts.ex", __DIR__)) =~
             "svg rect.node.one-way { stroke-dasharray: 4 3; }"
  end

  test "the meetings page lists rollout, and the hold graph is four rules", %{conn: conn} do
    {:ok, _view, html} = live(conn, "/")
    assert text_of(html, "#family-rollout") =~ "rollout"
    assert text_of(html, "#family-rollout") =~ "family rollout: slot per key of Step"
    names = html |> parse() |> Floki.find("#outline-names") |> hd()
    assert Floki.attribute(names, "open") != []
    assert html =~ "id=\"view-family-rollout\""

    {:ok, view, html} = live(conn, "/?family=rollout")
    assert text_of(html, "#family-line") == "family rollout: slot per key of Step"
    assert html =~ "id=\"family-readonly\""
    refute html =~ "id=\"family-revert\""
    refute html =~ "id=\"family-redeliver\""
    refute html =~ "phx-click=\"arrive\""
    assert text_of(html, "#family-trace-missing") =~ "?trace="

    ctors =
      html
      |> parse()
      |> Floki.find("#family-graph g[data-ctor]")
      |> Enum.map(&attr(&1, "data-ctor"))

    assert ctors == ["front", "schema", "worker", "cleanup"]
    assert attr_at(html, ~s(#family-node-front), "data-mark") == "never"
    assert attr_at(html, ~s(#family-node-worker), "data-mark") == "named"
    assert html =~ "never held"

    edges =
      html
      |> parse()
      |> Floki.find("#family-graph g[data-from]")
      |> Enum.map(&{attr(&1, "data-from"), attr(&1, "data-kind"), attr(&1, "data-to")})

    assert edges == [
             {"front", "until", "worker"},
             {"schema", "until", "worker"},
             {"worker", "until", "cleanup"}
           ]

    assert node_x(html, "front") == node_x(html, "schema")
    assert node_x(html, "front") < node_x(html, "worker")
    assert node_x(html, "worker") < node_x(html, "cleanup")
    assert html =~ "class=\"family-graph-scroll\""
    refute html =~ "class=\"graph-scroll\""
    assert html =~ ".family-graph-scroll { overflow: visible; height: auto;"
    assert graph_height(html) < 400

    names = html |> parse() |> Floki.find("#outline-names") |> hd()
    assert Floki.attribute(names, "open") == []
    refute html =~ "id=\"family-run\""
    refute html =~ "id=\"family-temporals\""

    assert html =~ "edge edge-until"
    refute html =~ "edge edge-while"
    assert html =~ "id=\"family-legend\""

    for name <- ~w(front-before-worker schema-before-worker worker-before-cleanup) do
      id = "#temporal-" <> Muro.Emit.Name.encode(name)
      assert text_of(html, id) =~ "holds by the hold rule (Muro.Family.Unified.until-open)"
    end

    before = File.read!(@release)
    html = view |> element("#family-node-worker") |> render_click()
    assert text_of(html, "#detail-title") == "worker"
    assert text_of(html, "#detail-loc") =~ ":30:"
    assert text_of(html, "#detail-source") =~ "worker held until"
    assert File.read!(@release) == before

    front = html |> parse() |> Floki.find(~s(g[data-from="front"][data-to="worker"])) |> hd()
    html = view |> element("#" <> attr(front, "id")) |> render_click()
    assert text_of(html, "#detail-title") == "front until worker"
    assert text_of(html, "#detail-source") =~ "front resolved"
  end

  test "a trace that resolves front only leaves worker held on schema", %{conn: conn} do
    {:ok, view, html} =
      live(conn, "/?family=rollout&trace=#{URI.encode_www_form(@front)}")

    assert attr_at(html, "#trace-site-front", "data-status") == "resolved"
    assert attr_at(html, "#trace-site-schema", "data-status") == "open"
    assert attr_at(html, "#trace-site-worker", "data-status") == "held"
    assert attr_at(html, "#trace-site-worker", "data-waiting") == "schema"
    assert attr_at(html, "#trace-site-cleanup", "data-status") == "absent"
    assert text_of(html, "#trace-site-worker") =~ "waiting on schema"
    refute text_of(html, "#trace-site-worker") =~ "id "
    assert attr_at(html, "#trace-key-site", "data-key") == "site"
    assert attr_at(html, "#trace-site-schema", "data-open") == "true"
    refute attr_at(html, "#trace-site-worker", "data-open")
    assert text_of(html, "#trace-line-site") == "site: schema is open; worker waits for schema"
    assert text_of(html, "#family-temporals-summary") == "3 temporals hold"

    assert text_of(html, "#temporal-" <> Muro.Emit.Name.encode("front-before-worker")) =~
             "holds by the hold rule (Muro.Family.Unified.until-open)"

    refute html =~ "id=\"trace-refusal\""

    order =
      html
      |> parse()
      |> Floki.find("#family-run, #family-temporals, #family-graph")
      |> Enum.map(&attr(&1, "id"))

    assert order == ["family-run", "family-temporals", "family-graph"]

    html = view |> element("#trace-site-worker") |> render_click()
    assert text_of(html, "#detail-refusal-kind") == "id 2"
    assert attr_at(html, "#trace-site-schema", "data-lit") == "true"
    assert attr_at(html, "#family-node-schema", "data-lit") == "true"
    refute attr_at(html, "#trace-site-worker", "data-lit")
    refute attr_at(html, "#family-node-front", "data-lit")
  end

  test "an unknown family and an unreadable trace are named", %{conn: conn} do
    {:ok, _view, html} = live(conn, "/?family=nope")
    assert text_of(html, "#family-missing") == "no such family"
    refute html =~ "id=\"family-graph\""

    missing = Path.join(System.tmp_dir!(), "no-such-family-trace.json")

    {:ok, _view, html} =
      live(conn, "/?family=rollout&trace=#{URI.encode_www_form(missing)}")

    assert text_of(html, "#family-trace-error") == "no such trace"
  end

  test "a malformed trace and a refused step stay on the page", %{conn: conn} do
    bad = write_json("{}")

    {:ok, _view, html} =
      live(conn, "/?family=rollout&trace=#{URI.encode_www_form(bad)}")

    assert text_of(html, "#family-trace-error") == "the trace is not a JSON array"

    text = write_json("nope")

    {:ok, _view, html} =
      live(conn, "/?family=rollout&trace=#{URI.encode_www_form(text)}")

    assert text_of(html, "#family-trace-error") == "the trace is not JSON"

    refused =
      write_json("""
      [["arrive", "site", "worker", 0], ["resolved", 0]]
      """)

    {:ok, _view, html} =
      live(conn, "/?family=rollout&trace=#{URI.encode_www_form(refused)}")

    assert attr_at(html, "#trace-refusal", "data-step") == "1"
    assert text_of(html, "#trace-refusal") =~ "refused at step 1"
    assert text_of(html, "#trace-refusal") =~ "{:held, 0}"
    assert attr_at(html, "#trace-site-worker", "data-status") == "held"
    assert text_of(html, "#trace-site-worker") =~ "waiting on front, schema"
    refute text_of(html, "#trace-site-worker") =~ "id "
    assert attr_at(html, "#trace-site-worker", "data-refused") =~ "{:held, 0}"
    assert attr_at(html, "#trace-position", "data-at") == "1"
    assert attr_at(html, "#trace-next", "data-disabled") == "true"
    assert attr_at(html, "#trace-event-1", "class") == "refused"
  end

  test "a synthesis report is not read as a family trace, and the reverse", %{conn: conn} do
    {:ok, _view, html} = live(conn, "/?view=synth&trace=#{URI.encode_www_form(@front)}")
    assert text_of(html, "#synth-trace-error") == "the trace is not a JSON object"
    refute html =~ "id=\"family-graph\""

    report = Path.expand("fixtures/synth_rounds.json", __DIR__)

    {:ok, _view, html} =
      live(conn, "/?family=rollout&trace=#{URI.encode_www_form(report)}")

    assert text_of(html, "#family-trace-error") == "the trace is not a JSON array"
    assert html =~ "id=\"family-graph\""
  end

  test "a constructor doc is the node tooltip and does not widen it" do
    src = """
    data Step : Type where
      drained : Step doc "no run is still open"
      cleanup : Step
    family rollout : slot per key of Step
      drained never held
      cleanup never held
    """

    book = parse!(src)
    assert {:ok, view} = Muro.Family.view(book, "rollout")
    picture = MuroVisor.FamilyView.layout(view.nodes, view.edges)
    drained = Enum.find(picture.nodes, &(&1.ctor == "drained"))
    cleanup = Enum.find(picture.nodes, &(&1.ctor == "cleanup"))
    assert drained.doc == "no run is still open"
    assert cleanup.doc == nil
    assert drained.w == cleanup.w

    html =
      render_component(&MuroVisor.FamilyView.panel/1, %{
        families: MuroVisor.FamilyView.catalog(book),
        view: view
      })

    assert attr_at(html, "#family-node-drained", "data-doc") == "no run is still open"
    assert html =~ "<title>no run is still open</title>"
    assert attr_at(html, "#family-node-cleanup", "data-doc") == nil
  end

  test "a column heading shows the doc, and a heading without one is the name" do
    src = ~S"""
    data Step : Type where
      drained : Step doc "a < b"
      cleanup : Step
    family rollout : slot per key of Step
      drained never held
      cleanup never held
      publish once doc "say <hi>", held until drained resolved for every key
    """

    book = parse!(src)
    assert {:ok, view} = Muro.Family.view(book, "rollout")

    html =
      render_component(&MuroVisor.FamilyView.panel/1, %{
        book: book,
        families: MuroVisor.FamilyView.catalog(book),
        view: view,
        events: []
      })

    headers = html |> parse() |> Floki.find("#family-grid thead th")
    cleanup = Enum.find(headers, &(Floki.text(&1) =~ "cleanup"))
    assert String.trim(Floki.text(cleanup)) == "cleanup"
    assert Floki.find(cleanup, ".col-doc") == []
    assert html =~ "a &lt; b"
    assert html =~ "say &lt;hi&gt;"
    refute html =~ "say <hi>"

    docs = html |> parse() |> Floki.find(".col-doc, .band-doc") |> Enum.map(&Floki.text/1)
    assert docs == ["say <hi>", "a < b"]
  end

  test "a once band keeps a hyphenated name and an apostrophe, with the doc" do
    src = ~S"""
    data Step : Type where
      drained : Step
    family rollout : slot per key of Step
      drained never held
      roll-out once doc "the hyphen", held until drained resolved for every key
      o'clock once doc "the mark", held until drained resolved for every key
    """

    book = parse!(src)
    assert {:ok, view} = Muro.Family.view(book, "rollout")

    html =
      render_component(&MuroVisor.FamilyView.panel/1, %{
        book: book,
        families: MuroVisor.FamilyView.catalog(book),
        view: view,
        events: []
      })

    for {name, doc} <- [{"roll-out", "the hyphen"}, {"o'clock", "the mark"}] do
      id = "#trace-once-" <> Muro.Emit.Name.encode(name)
      assert text_of(html, id) =~ name <> " held closed: false"
      assert text_of(html, id <> " .band-doc") == doc
    end

    refute text_of(html, "#trace-once") =~ "roll_out"
    refute text_of(html, "#trace-once") =~ "muro__"
  end

  test "a family of a choreography is the checker line" do
    book = parse!("family rollout : plan per key\n")
    families = MuroVisor.FamilyView.catalog(book)

    html =
      render_component(&MuroVisor.FamilyView.panel/1, %{
        book: book,
        families: families,
        name: "rollout",
        view: nil,
        missing: false,
        choreography: true,
        line: hd(families).line,
        events: [
          {:arrive, "site", "front", 0}
        ],
        trace_error: nil,
        trace_path: nil,
        selected: nil
      })

    assert text_of(html, "#family-line") == "family rollout: plan per key"
    assert text_of(html, "#family-choreography-note") =~ "family of a meeting"
    refute html =~ "id=\"family-graph\""
    refute html =~ "id=\"family-trace\""
  end

  describe "keyed-publish" do
    setup do
      {:ok, previous} = MuroVisor.Book.current()

      on_exit(fn ->
        MuroVisor.Book.remember(previous.book, previous.path, previous.lines)
      end)

      assert {:ok, _stamp} = MuroVisor.Book.open(@publish)
      :ok
    end

    test "publish is a stadium, and the edges run prerequisite to dependent", %{conn: conn} do
      {:ok, _view, html} = live(conn, "/?family=rollout")

      ctors =
        html
        |> parse()
        |> Floki.find("#family-graph g[data-ctor]")
        |> Enum.map(&attr(&1, "data-ctor"))

      assert ctors == ["drained", "cleanup", "publish"]
      assert attr_at(html, "#family-node-publish", "data-node") == "once"
      assert attr_at(html, "#family-node-publish", "data-mark") == "once"
      assert node_rx(html, "publish") > 0
      assert node_rx(html, "drained") == 0
      assert node_x(html, "drained") < node_x(html, "publish")
      assert node_x(html, "publish") < node_x(html, "cleanup")

      edges =
        html
        |> parse()
        |> Floki.find("#family-graph g[data-from]")
        |> Enum.map(&{attr(&1, "data-from"), attr(&1, "data-kind"), attr(&1, "data-to")})

      assert edges == [
               {"publish", "until", "cleanup"},
               {"drained", "until", "publish"}
             ]

      assert attr_at(html, ~s(g[data-from="drained"][data-to="publish"]), "data-every") == "true"
      assert text_of(html, ~s(g[data-from="drained"][data-to="publish"])) =~ "for every key"
      refute attr_at(html, ~s(g[data-from="publish"][data-to="cleanup"]), "data-every")
      refute html =~ "id=\"family-run\""

      {:ok, book} = Muro.Parser.parse(File.read!(@publish))
      assert {:ok, view} = Muro.Family.view(book, "rollout")
      assert {:ok, text} = Muro.Emit.FamilyOutline.mermaid(book)

      mermaid =
        Regex.scan(~r/(\S+) -- \w+ --> (\S+)/, text)
        |> Enum.map(fn [_, from, to] -> {from, to} end)

      assert Enum.map(view.edges, &{&1.from, &1.to}) == mermaid
      assert mermaid == [{"publish", "cleanup"}, {"drained", "publish"}]
    end

    test "a two-key trace shows the phases, the once band, and what can happen next", %{
      conn: conn
    } do
      path = URI.encode_www_form(@publish_trace)
      {:ok, view, html} = live(conn, "/?family=rollout&trace=#{path}&at=3")

      assert text_of(html, "#trace-once-publish") =~ "publish held closed: false"

      assert text_of(html, "#trace-once-publish .band-doc") ==
               "announce the release once every key has drained"

      drained_heading =
        html
        |> parse()
        |> Floki.find("#family-grid thead th")
        |> Enum.find(&(Floki.text(&1) =~ "drained"))

      assert Floki.find(drained_heading, ".col-doc") |> Floki.text() ==
               "no run started before the release is still open"

      assert text_of(html, "#trace-once-publish") =~ "waiting for site-a, site-b"
      assert attr_at(html, "#trace-once-publish", "data-phase") == "held"
      assert attr_at(html, "#trace-once-publish", "data-closed") == "false"
      assert attr_at(html, "#trace-once-publish", "data-keys") == "site-a,site-b"

      a = Muro.Emit.Name.encode("site-a")
      b = Muro.Emit.Name.encode("site-b")
      assert attr_at(html, "#trace-#{a}-drained", "data-status") == "open"
      assert attr_at(html, "#trace-#{a}-drained", "data-open") == "true"
      assert attr_at(html, "#trace-#{a}-cleanup", "data-status") == "held"
      assert text_of(html, "#trace-#{a}-cleanup") =~ "waiting on publish"
      refute text_of(html, "#trace-#{a}-cleanup") =~ "id "
      assert attr_at(html, "#trace-#{b}-drained", "data-open") == "true"

      assert text_of(html, "#trace-line-#{a}") ==
               "site-a: drained is open; cleanup waits for publish"

      assert text_of(html, "#trace-line-#{b}") == "site-b: drained is open"
      assert text_of(html, "#family-temporals-summary") == "1 temporal holds"
      assert attr_at(html, "#trace-position", "data-at") == "3"

      order =
        html
        |> parse()
        |> Floki.find("#family-run, #family-temporals, #family-graph")
        |> Enum.map(&attr(&1, "id"))

      assert order == ["family-run", "family-temporals", "family-graph"]
      assert graph_height(html) < 400

      html = view |> element("#trace-once-publish") |> render_click()
      assert attr_at(html, "#trace-#{a}-drained", "data-lit") == "true"
      assert attr_at(html, "#trace-#{b}-drained", "data-lit") == "true"
      assert attr_at(html, "#family-node-drained", "data-lit") == "true"
      refute attr_at(html, "#trace-once-publish", "data-lit")
      assert text_of(html, "#detail-refusal-kind") == "id 0"

      html = view |> element("#trace-#{a}-cleanup") |> render_click()
      assert attr_at(html, "#trace-once-publish", "data-lit") == "true"
      assert attr_at(html, "#family-node-publish", "data-lit") == "true"
      refute attr_at(html, "#trace-#{a}-cleanup", "data-lit")

      {:ok, _view, html} = live(conn, "/?family=rollout&trace=#{path}&at=5")
      assert attr_at(html, "#trace-once-publish", "data-phase") == "held"
      assert attr_at(html, "#trace-once-publish", "data-closed") == "false"
      assert attr_at(html, "#trace-once-publish", "data-keys") == ""

      {:ok, _view, html} = live(conn, "/?family=rollout&trace=#{path}&at=6")
      assert attr_at(html, "#trace-once-publish", "data-phase") == "open"
      assert attr_at(html, "#trace-once-publish", "data-closed") == "true"
      assert text_of(html, "#trace-once-publish") =~ "publish open closed: true"

      {:ok, _view, html} = live(conn, "/?family=rollout&trace=#{path}&at=7")
      assert attr_at(html, "#trace-once-publish", "data-phase") == "resolved"
      assert attr_at(html, "#trace-#{a}-cleanup", "data-open") == "true"
    end
  end

  defp node_x(html, name) do
    html
    |> parse()
    |> Floki.find("#family-node-#{name} rect")
    |> hd()
    |> attr("x")
    |> String.to_integer()
  end

  defp node_rx(html, name) do
    html
    |> parse()
    |> Floki.find("#family-node-#{name} rect")
    |> hd()
    |> attr("rx")
    |> String.to_integer()
  end

  defp graph_height(html) do
    html
    |> parse()
    |> Floki.find("#family-graph")
    |> hd()
    |> attr("height")
    |> String.to_integer()
  end

  defp attr_at(html, selector, name) do
    html |> parse() |> Floki.find(selector) |> hd() |> attr(name)
  end

  defp attr(node, name) do
    node |> Floki.attribute(name) |> List.first()
  end

  defp write_json(body) do
    path = Path.join(System.tmp_dir!(), "muro-family-#{System.unique_integer([:positive])}.json")
    File.write!(path, body)
    on_exit(fn -> File.rm(path) end)
    path
  end

  defp parse!(src) do
    assert {:ok, book} = Muro.Parser.parse(src)
    book
  end
end
