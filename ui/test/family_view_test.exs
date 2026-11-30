defmodule MuroVisor.FamilyViewTest do
  use MuroVisor.ConnCase, async: false

  @moduletag timeout: 180_000

  @release Path.expand("../../examples/keyed-release.muro", __DIR__)
  @front Path.expand("../../examples/keyed-release-front.json", __DIR__)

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

  test "the meetings page lists rollout, and the hold graph is four rules", %{conn: conn} do
    {:ok, _view, html} = live(conn, "/")
    assert text_of(html, "#family-rollout") =~ "rollout"
    assert text_of(html, "#family-rollout") =~ "family rollout: slot per key of Step"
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
             {"worker", "until", "front"},
             {"worker", "until", "schema"},
             {"cleanup", "until", "worker"}
           ]

    assert html =~ "edge edge-until"
    refute html =~ "edge edge-while"
    assert html =~ "id=\"family-legend\""

    for name <- ~w(front-before-worker schema-before-worker worker-before-cleanup) do
      id = "#temporal-" <> Muro.Emit.Name.encode(name)
      assert text_of(html, id) =~ "holds in 8906 reachable states, 26423 transitions"
    end

    before = File.read!(@release)
    html = view |> element("#family-node-worker") |> render_click()
    assert text_of(html, "#detail-title") == "worker"
    assert text_of(html, "#detail-loc") =~ ":30:"
    assert text_of(html, "#detail-source") =~ "worker held until"
    assert File.read!(@release) == before

    front = html |> parse() |> Floki.find(~s(g[data-from="worker"][data-to="front"])) |> hd()
    html = view |> element("#" <> attr(front, "id")) |> render_click()
    assert text_of(html, "#detail-title") == "worker until front"
    assert text_of(html, "#detail-source") =~ "front resolved"
  end

  test "a trace that resolves front only leaves worker held on schema", %{conn: conn} do
    {:ok, _view, html} =
      live(conn, "/?family=rollout&trace=#{URI.encode_www_form(@front)}")

    assert attr_at(html, "#trace-site-front", "data-status") == "resolved"
    assert attr_at(html, "#trace-site-schema", "data-status") == "open"
    assert attr_at(html, "#trace-site-worker", "data-status") == "held"
    assert attr_at(html, "#trace-site-worker", "data-waiting") == "schema"
    assert attr_at(html, "#trace-site-cleanup", "data-status") == "absent"
    assert text_of(html, "#trace-site-worker") =~ "waiting on schema"
    assert attr_at(html, "#trace-key-site", "data-key") == "site"
    refute html =~ "id=\"trace-refusal\""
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
